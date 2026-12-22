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

// Measures recall: whether the walk offers every starter that can be written
// at a position. For each starter in the grammar, write short sentences
// starting with it at the position, and count the starter as valid if the
// parser takes one with the starter's token present, not in unexpected nodes,
// and without more missing or unexpected tokens in the tree than before.
// Valid starters that the walk doesn't offer are its misses.

import Foundation
import SwiftParser
@_spi(RawSyntax) import SwiftSyntax
import CompletionRules
import SyntaxSupport

/// A starter without the slot of an identifier: the walk's identifier starters
/// are per slot, but written text is just an identifier.
private func probeName(_ starter: Starter) -> String {
  if case .identifier = starter {
    return "identifier"
  }
  return starter.description
}

/// The number of missing tokens and tokens in unexpected nodes in a tree.
private func errorCount(_ tree: SourceFileSyntax) -> Int {
  var count = 0
  for token in tree.tokens(viewMode: .all) {
    if token.presence == .missing {
      count += 1
    } else if token.parent?.kind == .unexpectedNodes {
      count += 1
    }
  }
  return count
}

private func isWordByte(_ c: UInt8) -> Bool {
  (c >= UInt8(ascii: "a") && c <= UInt8(ascii: "z")) || (c >= UInt8(ascii: "A") && c <= UInt8(ascii: "Z"))
    || (c >= UInt8(ascii: "0") && c <= UInt8(ascii: "9")) || c == UInt8(ascii: "_") || c == UInt8(ascii: "$")
}

/// Whether the parser took `token` as the starter: a keyword as a keyword, not
/// as an identifier, and an identifier as an identifier.
private func isTaken(_ token: TokenSyntax, as starter: Starter) -> Bool {
  switch (starter, token.tokenKind) {
  case (.keyword, .keyword), (.identifier, .identifier):
    return true
  case (.keyword, _), (.identifier, _), (.token, .keyword), (.token, .identifier):
    return false
  case (.token(let name), let kind):
    // A token without a fixed spelling as that kind, e.g. a float literal not
    // as the integer literal of 'x.1.0', and punctuation as itself, not as an
    // operator, e.g. '&' of an in-out expression not in 'x&y'.
    if name.first?.isLetter ?? false {
      return "\(kind)".hasPrefix(name)
    }
    switch kind {
    case .binaryOperator, .prefixOperator, .postfixOperator: return false
    default: return token.text == name
    }
  }
}

/// Whether `text` written at `offset` parses with its first token present, taken
/// as `starter` and not in unexpected nodes, without more errors than
/// `baseline`.
private func isAccepted(
  _ text: String,
  as starter: Starter,
  source: [UInt8],
  offset: Int,
  baseline: Int
) -> Bool {
  var text = text
  if offset > 0, let first = text.utf8.first {
    let previous = source[offset - 1]
    let isSpace = previous == UInt8(ascii: " ") || previous == UInt8(ascii: "\n") || previous == UInt8(ascii: "\t")
    if !isSpace && isWordByte(first) && isWordByte(previous) {
      text = " " + text
    }
  }
  var bytes = source
  bytes.insert(contentsOf: Array(text.utf8), at: offset)
  let tree = Parser.parse(source: String(decoding: bytes, as: UTF8.self))
  let position = AbsolutePosition(utf8Offset: offset + (text.hasPrefix(" ") ? 1 : 0))
  guard let token = tree.token(at: position), token.positionAfterSkippingLeadingTrivia == position,
    token.presence == .present, isTaken(token, as: starter),
    // A diagnostic on the token, e.g. a trailing closure separated from its
    // callee by a blank line.
    token.tokenDiagnostic == nil
  else {
    return false
  }
  var node = token.parent
  while let current = node {
    if current.kind == .unexpectedNodes {
      return false
    }
    node = current.parent
  }
  // What's before the written text has to be complete with it: no missing
  // token right before it, e.g. the member name of 'foo.' when '"a"' is
  // written after it, and the token before it not in unexpected nodes.
  if let previous = token.previousToken(viewMode: .sourceAccurate) {
    if previous.ancestorOrSelf(mapping: { $0.kind == .unexpectedNodes ? $0 : nil }) != nil {
      return false
    }
    var missing = previous.nextToken(viewMode: .all)
    while let current = missing, current.id != token.id {
      if current.presence == .missing {
        return false
      }
      missing = current.nextToken(viewMode: .all)
    }
  }
  return errorCount(tree) <= baseline
}

private struct MissGroup {
  var count = 0
  var examples: [String] = []
}

func runRecall(files: [String]) throws {
  let grammar = Grammar()
  let walker = ExpectationWalker(grammar: grammar)
  let generator = WitnessGenerator(grammar: grammar)

  // All starters of the grammar, by probe name, with candidate sentences: the
  // shortest witnesses beginning nodes of any kind, and the representative.
  var starters: [String: Starter] = [:]
  for kind in grammar.nodes.keys {
    for starter in grammar.first(of: kind, in: .matchingPattern) {
      starters[probeName(starter)] = starters[probeName(starter)] ?? starter
    }
  }
  var candidates: [String: [String]] = [:]
  for (name, starter) in starters {
    var sentences = Set<String>()
    for kind in grammar.nodes.keys {
      if grammar.first(of: kind, in: .matchingPattern).contains(where: { probeName($0) == name }),
        let witness = grammar.first(of: kind, in: .matchingPattern).first(where: { probeName($0) == name })
          .flatMap({ generator.witness(for: $0, kind: kind) })
      {
        sentences.insert(joinTokens(witness))
      }
    }
    if let representative = representative(of: starter) {
      sentences.insert(representative)
    }
    candidates[name] = Array(sentences).sorted { ($0.count, $0) < ($1.count, $1) }.prefix(4).map { $0 }
  }

  var positions = 0
  var valid = 0
  var offeredValid = 0
  var offered = 0
  var groups: [String: MissGroup] = [:]
  for path in files {
    let (source, markers) = removeMarkers(try String(contentsOfFile: path, encoding: .utf8))
    let tree = Parser.parse(source: source)
    let file = (path as NSString).lastPathComponent
    for marker in markers {
      var snippet = source
      var offset = marker.offset
      if let item = tree.statements.first(where: {
        $0.position.utf8Offset <= marker.offset && marker.offset <= $0.endPosition.utf8Offset
      }) {
        snippet = item.description
        offset = marker.offset - item.position.utf8Offset
      }
      let snippetTree = Parser.parse(source: snippet)
      if isInComment(snippetTree, offset: offset) {
        continue
      }
      let bytes = Array(snippet.utf8)
      guard let boundary = Boundary(tree: snippetTree, offset: AbsolutePosition(utf8Offset: offset), source: bytes)
      else {
        continue
      }
      positions += 1
      let offeredNames = Set(walker.expectations(at: boundary).flatMap { $0.starters.map(probeName) })
      offered += offeredNames.count
      let baseline = errorCount(snippetTree)
      let container = (boundary.previous ?? boundary.next).parent.map { "\($0.kind)" } ?? "-"
      for (name, sentences) in candidates {
        let starter = starters[name]!
        guard
          sentences.contains(where: {
            isAccepted($0, as: starter, source: bytes, offset: offset, baseline: baseline)
          })
        else {
          continue
        }
        valid += 1
        if offeredNames.contains(name) {
          offeredValid += 1
          continue
        }
        let key = "\(name) after \(container)"
        var group = groups[key, default: MissGroup()]
        group.count += 1
        if group.examples.count < 3 {
          group.examples.append("\(file):\(marker.name)")
        }
        groups[key] = group
      }
    }
  }
  func percent(_ part: Int, _ whole: Int) -> String {
    whole == 0 ? "-" : String(format: "%.1f%%", Double(part) * 100 / Double(whole))
  }
  print("positions: \(positions)")
  print("valid starters: \(valid), offered: \(offeredValid) (recall \(percent(offeredValid, valid)))")
  print("offered starters: \(offered)")
  print("")
  print("Missed (valid but not offered), by starter and the parent of the token before the position:")
  let limit = ProcessInfo.processInfo.environment["CORPUS_ALL"] != nil ? Int.max : 80
  for (key, group) in groups.sorted(by: { ($0.value.count, $1.key) > ($1.value.count, $0.key) }).prefix(limit) {
    print("  \(group.count)  \(key)  e.g. \(group.examples.joined(separator: ", "))")
  }
}
