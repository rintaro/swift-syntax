//===----------------------------------------------------------------------===//
//
// This source file is part of the Swift.org open source project
//
// Copyright (c) 2026 Apple Inc. and the Swift project authors
// Licensed under Apache License v2.0 with Runtime Library Exception
//
// See https://swift.org/LICENSE.txt for license information
// See https://swift.org/CONTRIBUTORS.txt for the list of Swift project authors
//
//===----------------------------------------------------------------------===//

// Runs the walk and the oracle over the completion positions ('#^NAME^#') of
// a set of test files, and groups the failures, split into positions where the
// tree shows the parser's recovery near the position and positions where it
// doesn't.

import Foundation
@_spi(Experimental) @_spi(Testing) import SwiftCompletion
import SwiftParser
@_spi(RawSyntax) import SwiftSyntax

/// A completion position in a test file.
struct Marker {
  let name: String
  let offset: Int
  /// The check prefixes of the '?check=' query, if any.
  var checks: [String] = []
}

/// Remove the '#^NAME^#' markers (with an optional '?query') from `text`, and
/// return the source without them and the offsets of the markers in it.
func removeMarkers(_ text: String) -> (String, [Marker]) {
  let bytes = Array(text.utf8)
  var output: [UInt8] = []
  var markers: [Marker] = []
  var index = 0
  while index < bytes.count {
    if bytes[index] == UInt8(ascii: "#"), index + 1 < bytes.count, bytes[index + 1] == UInt8(ascii: "^") {
      var end = index + 2
      while end + 1 < bytes.count, bytes[end] != UInt8(ascii: "\n"),
        !(bytes[end] == UInt8(ascii: "^") && bytes[end + 1] == UInt8(ascii: "#"))
      {
        end += 1
      }
      if end + 1 < bytes.count, bytes[end] == UInt8(ascii: "^"), bytes[end + 1] == UInt8(ascii: "#") {
        let inner = String(decoding: bytes[(index + 2)..<end], as: UTF8.self)
        let parts = inner.split(separator: "?", maxSplits: 1)
        let name = parts.first.map(String.init) ?? ""
        let checks =
          parts.count > 1
          ? parts[1].split(separator: ";").compactMap { item -> String? in
            item.hasPrefix("check=") ? String(item.dropFirst("check=".count)) : nil
          } : []
        markers.append(Marker(name: name, offset: output.count, checks: checks))
        index = end + 2
        continue
      }
    }
    output.append(bytes[index])
    index += 1
  }
  return (String(decoding: output, as: UTF8.self), markers)
}

/// Whether the tree shows the parser's recovery around the position: missing
/// tokens between the tokens around it, or unexpected nodes on the tokens
/// around it or on the nodes ending at the previous token.
private func isRecoveryAffected(_ boundary: Boundary) -> Bool {
  var token = boundary.previous?.nextToken(viewMode: .all) ?? boundary.next.root.firstToken(viewMode: .all)
  while let current = token, current.id != boundary.next.id {
    if current.presence == .missing {
      return true
    }
    token = current.nextToken(viewMode: .all)
  }
  func isInUnexpected(_ node: Syntax?) -> Bool {
    var current = node
    while let node = current {
      if node.kind == .unexpectedNodes {
        return true
      }
      current = node.parent
    }
    return false
  }
  if isInUnexpected(Syntax(boundary.next)) {
    return true
  }
  guard let previous = boundary.previous else {
    return false
  }
  if isInUnexpected(Syntax(previous)) {
    return true
  }
  // Unexpected children of the nodes that end at the previous token.
  var node = previous.parent
  while let current = node, current.lastToken(viewMode: .sourceAccurate)?.id == previous.id {
    if current.children(viewMode: .sourceAccurate).contains(where: { $0.kind == .unexpectedNodes }) {
      return true
    }
    node = current.parent
  }
  return false
}

/// Whether `offset` is inside a comment, where completion offers nothing.
func isInComment(_ tree: SourceFileSyntax, offset: Int) -> Bool {
  guard let token = tree.token(at: AbsolutePosition(utf8Offset: offset)) else {
    return false
  }
  func check(_ trivia: SwiftSyntax.Trivia, start: Int) -> Bool {
    var position = start
    for piece in trivia.pieces {
      let end = position + piece.sourceLength.utf8Length
      if piece.isComment, position < offset, offset < end + (piece.isLineComment ? 1 : 0) {
        return true
      }
      position = end
    }
    return false
  }
  return check(token.leadingTrivia, start: token.position.utf8Offset)
    || check(token.trailingTrivia, start: token.endPositionBeforeTrailingTrivia.utf8Offset)
}

private extension TriviaPiece {
  var isLineComment: Bool {
    switch self {
    case .lineComment, .docLineComment: return true
    default: return false
    }
  }
}

private struct FailureGroup {
  var recovery = 0
  var clean = 0
  var examples: [String] = []
}

func runCorpus(files: [String]) throws {
  let walker = ExpectationWalker()
  let generators = witnessGenerators()

  var positions = 0
  var noBoundary = 0
  var inComment = 0
  var noExpectations = 0
  var recoveryPositions = 0
  var checked = (recovery: 0, clean: 0)
  var accepted = (recovery: 0, clean: 0)
  var groups: [String: FailureGroup] = [:]

  for path in files {
    let (source, markers) = removeMarkers(try String(contentsOfFile: path, encoding: .utf8))
    guard !markers.isEmpty else {
      continue
    }
    let tree = Parser.parse(source: source)
    let file = (path as NSString).lastPathComponent
    for marker in markers {
      positions += 1
      // Only the top-level item containing the position, to keep reparsing
      // cheap.
      var snippet = source
      var offset = marker.offset
      if let item = tree.statements.first(where: {
        $0.position.utf8Offset <= marker.offset && marker.offset <= $0.endPosition.utf8Offset
      }) {
        snippet = item.description
        offset = marker.offset - item.position.utf8Offset
      }
      let parsed = Parser.parseIncrementally(source: snippet, parseTransition: nil)
      let snippetTree = parsed.tree
      if isInComment(snippetTree, offset: offset) {
        inComment += 1
        continue
      }
      guard
        let boundary = Boundary(parsed: parsed, offset: AbsolutePosition(utf8Offset: offset))
      else {
        noBoundary += 1
        continue
      }
      let expectations = walker.expectations(at: boundary)
      if expectations.isEmpty {
        noExpectations += 1
        if ProcessInfo.processInfo.environment["CORPUS_EMPTY"] != nil { print("empty: \(file):\(marker.name)") }
        continue
      }
      let isRecovery = isRecoveryAffected(boundary)
      if isRecovery {
        recoveryPositions += 1
      }
      for expectation in expectations {
        for starter in expectation.starters {
          let (verdict, _) = check(starter, of: expectation, generators: generators, source: snippet, offset: offset)
          let kind: String
          switch verdict {
          case .accepted:
            if isRecovery { accepted.recovery += 1 } else { accepted.clean += 1 }
            if isRecovery { checked.recovery += 1 } else { checked.clean += 1 }
            continue
          case .skipped:
            continue
          case .misplaced: kind = "misplaced"
          case .unexpected: kind = "unexpected"
          case .notAToken: kind = "not a token"
          case .takenAs: kind = "taken as another kind"
          }
          if isRecovery { checked.recovery += 1 } else { checked.clean += 1 }
          let replacing = expectation.replacedRange == nil ? "" : ", replacing"
          let key =
            "\(kind): \(starter) in \(expectation.nodeKind.syntaxNodeType) (\(expectation.kind.rawValue)\(replacing))"
          var group = groups[key, default: FailureGroup()]
          if isRecovery { group.recovery += 1 } else { group.clean += 1 }
          if group.examples.count < (ProcessInfo.processInfo.environment["CORPUS_ALL"] != nil ? 1000 : 3) {
            group.examples.append("\(file):\(marker.name)")
          }
          groups[key] = group
        }
      }
    }
  }

  func percent(_ part: Int, _ whole: Int) -> String {
    whole == 0 ? "-" : String(format: "%.1f%%", Double(part) * 100 / Double(whole))
  }
  print("positions: \(positions)")
  print("  in a comment: \(inComment)")
  print("  no boundary (in the middle of a token): \(noBoundary)")
  print("  no expectations: \(noExpectations)")
  print("  recovery near the position: \(recoveryPositions)")
  print(
    "starters checked: clean \(checked.clean), accepted \(percent(accepted.clean, checked.clean)); "
      + "recovery \(checked.recovery), accepted \(percent(accepted.recovery, checked.recovery))"
  )
  print("")
  print("Failure groups (recovery / clean):")
  for (key, group) in groups.sorted(by: {
    ($0.value.recovery + $0.value.clean, $1.key) > ($1.value.recovery + $1.value.clean, $0.key)
  })
  .prefix(ProcessInfo.processInfo.environment["CORPUS_ALL"] != nil ? Int.max : 80) {
    print("  \(group.recovery) / \(group.clean)  \(key)  e.g. \(group.examples.joined(separator: ", "))")
  }
}
