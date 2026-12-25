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
@_spi(Experimental) @_spi(Testing) import SwiftCompletion
import SwiftParser
@_spi(RawSyntax) import SwiftSyntax

/// A starter without the slot of an identifier: the walk's identifier starters
/// are per slot, but written text is just an identifier.
private func probeName(_ starter: CompletionStarter) -> String {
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

/// Whether `text` written at `offset` parses with its first token present, taken
/// as `starter` and not in unexpected nodes, without more errors than
/// `baseline`. The text is an insertion into the tree of `source`, which the
/// parser reparses incrementally, reusing the nodes the insertion doesn't
/// affect.
private func isAccepted(
  _ text: String,
  as starter: CompletionStarter,
  source: [UInt8],
  parsed: IncrementalParseResult,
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
  let insertion = AbsolutePosition(utf8Offset: offset)
  let edit = SourceEdit(range: insertion..<insertion, replacement: text)
  let transition = IncrementalParseTransition(
    previousIncrementalParseResult: parsed,
    edits: try! ConcurrentEdits(concurrent: [edit])
  )
  let tree = Parser.parseIncrementally(
    source: String(decoding: bytes, as: UTF8.self),
    parseTransition: transition
  ).tree
  let position = AbsolutePosition(utf8Offset: offset + (text.hasPrefix(" ") ? 1 : 0))
  guard let token = tree.token(at: position), token.positionAfterSkippingLeadingTrivia == position,
    token.presence == .present, isTaken(token, as: starter),
    // A diagnostic on the token, e.g. a trailing closure separated from its
    // callee by a blank line.
    token.tokenDiagnostic == nil,
    !isRejectedDeclaration(token)
  else {
    return false
  }
  // Not in unexpected nodes, nor only as an argument name of a compound
  // name, e.g. 'default' of 'foo(default:)', which completion doesn't offer.
  var node = token.parent
  while let current = node {
    if current.kind == .unexpectedNodes || current.kind == .declNameArguments {
      return false
    }
    node = current.parent
  }
  // What's before the written text has to be complete with it: no missing
  // token right before it, e.g. the member name of 'foo.' when '"a"' is
  // written after it, and the token before it not in unexpected nodes. A
  // token without text is missing too, e.g. the name of 'func <x>', which
  // the parser recovers as an empty operator.
  if let previous = token.previousToken(viewMode: .sourceAccurate) {
    if previous.ancestorOrSelf(mapping: { $0.kind == .unexpectedNodes ? $0 : nil }) != nil || previous.text.isEmpty {
      return false
    }
    var missing = previous.nextToken(viewMode: .all)
    while let current = missing, current.id != token.id {
      if current.presence == .missing || current.text.isEmpty {
        return false
      }
      missing = current.nextToken(viewMode: .all)
    }
    // The written text doesn't change what a complete construct before it
    // is, e.g. '"a"' after 'MyStruct<U>' makes '<' and '>' comparison
    // operators, and ' x' after 'copy' makes it a keyword. A compound name
    // becoming a call, 'f(x:' followed by a value, a tuple type becoming the
    // parameters of a function type, '()' followed by '->', and a '&' alone
    // becoming an inout argument, '&' followed by a name, are extensions.
    let original = parsed.tree.token(at: insertion).flatMap {
      $0.endPositionBeforeTrailingTrivia <= insertion ? $0 : $0.previousToken(viewMode: .sourceAccurate)
    }
    let extensions: Set<[SyntaxKind]> = [
      [.declNameArgument, .labeledExpr], [.tupleType, .functionType], [.binaryOperatorExpr, .inOutExpr],
    ]
    if let original, let originalParent = original.parent, let newParent = previous.parent,
      originalParent.kind != .unexpectedNodes, !originalParent.hasMissingTokens(),
      originalParent.kind != newParent.kind, !extensions.contains([originalParent.kind, newParent.kind])
    {
      return false
    }
  }
  return errorCount(tree) <= baseline
}

/// Whether the compiler rejects the declaration that `token` introduces or
/// modifies, where swift-syntax takes any declaration: in a statement list,
/// the declarations that only a type has; in a local scope and in a type, the
/// ones that only the file has; and in a local scope, access levels. And a
/// statement starting with 'init' as an expression, which has to be
/// 'self.init'.
private func isRejectedDeclaration(_ token: TokenSyntax) -> Bool {
  if token.tokenKind == .keyword(.`init`), token.parent?.is(DeclReferenceExprSyntax.self) == true,
    let item = token.ancestorOrSelf(mapping: { $0.as(CodeBlockItemSyntax.self) }),
    item.firstToken(viewMode: .sourceAccurate)?.id == token.id
  {
    return true
  }
  // The declaration whose introducer or modifier the token is.
  let modifier = token.parent?.as(DeclModifierSyntax.self)
  guard let decl = (modifier?.parent?.parent ?? token.parent)?.as(DeclSyntax.self),
    let holder = decl.parent, holder.is(CodeBlockItemSyntax.self) || holder.is(MemberBlockItemSyntax.self)
  else {
    return false
  }
  let typeOnlyKinds: Set<SyntaxKind> = [.deinitializerDecl, .initializerDecl, .subscriptDecl, .associatedTypeDecl]
  let fileOnlyKinds: Set<SyntaxKind> = [.importDecl, .extensionDecl, .precedenceGroupDecl, .operatorDecl]
  let modifierName = modifier?.name.text
  if holder.is(MemberBlockItemSyntax.self) {
    return fileOnlyKinds.contains(decl.kind) || modifierName == "infix"
  }
  if typeOnlyKinds.contains(decl.kind) || ["static", "convenience", "required"].contains(modifierName) {
    return true
  }
  // The owner of the statement list, through '#if' clauses.
  var current = holder.parent
  while let node = current {
    switch node.kind {
    case .codeBlock, .closureExpr, .accessorBlock, .switchCase:
      let localModifiers: Set<String> = ["private", "fileprivate", "internal", "package", "public", "open", "infix"]
      return fileOnlyKinds.contains(decl.kind) || modifierName.map(localModifiers.contains) ?? false
    case .sourceFile:
      return false
    default:
      current = node.parent
    }
  }
  return false
}

private struct MissGroup {
  var count = 0
  var examples: [String] = []
}

extension Syntax {
  /// Whether a token in the node is missing, i.e. the node is incomplete.
  fileprivate func hasMissingTokens() -> Bool {
    return self.tokens(viewMode: .all).contains { $0.presence == .missing }
  }
}

/// A position to measure: the top-level statement around a marker, parsed.
private struct RecallPosition {
  var label: String
  var source: [UInt8]
  var parsed: IncrementalParseResult
  var boundary: Boundary
  var offset: Int
}

/// What the probes found at a position: the number of starters the walk
/// offers, and the valid starters with whether the walk offers them.
private struct RecallResult {
  var offered = 0
  var valid: [(name: String, isOffered: Bool)] = []
  var container = "-"
}

func runRecall(files: [String]) throws {
  let candidates = WitnessGenerator().recallCandidates()
  let walker = ExpectationWalker()

  var positions: [RecallPosition] = []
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
      let parsed = Parser.parseIncrementally(source: snippet, parseTransition: nil)
      if isInComment(parsed.tree, offset: offset) {
        continue
      }
      guard let boundary = Boundary(parsed: parsed, offset: AbsolutePosition(utf8Offset: offset)) else {
        continue
      }
      positions.append(
        RecallPosition(
          label: "\(file):\(marker.name)",
          source: Array(snippet.utf8),
          parsed: parsed,
          boundary: boundary,
          offset: offset
        )
      )
    }
  }

  // Every candidate at every position is a reparse; the positions are
  // independent, so probe them concurrently.
  var results = [RecallResult](repeating: RecallResult(), count: positions.count)
  results.withUnsafeMutableBufferPointer { results in
    DispatchQueue.concurrentPerform(iterations: positions.count) { index in
      let position = positions[index]
      let boundary = position.boundary
      // Only what's inserted at the position, which is what the probes write.
      let offeredNames = Set(
        walker.expectations(at: boundary).filter { $0.replacedRange == nil }.flatMap { $0.starters.map(probeName) }
      )
      let baseline = errorCount(position.parsed.tree)
      var result = RecallResult()
      result.offered = offeredNames.count
      result.container = (boundary.previous ?? boundary.next).parent.map { "\($0.kind)" } ?? "-"
      for (name, starter, sentences) in candidates
      where sentences.contains(where: {
        isAccepted(
          $0,
          as: starter,
          source: position.source,
          parsed: position.parsed,
          offset: position.offset,
          baseline: baseline
        )
      }) {
        result.valid.append((name, offeredNames.contains(name)))
      }
      results[index] = result
    }
  }

  var valid = 0
  var offeredValid = 0
  var offered = 0
  var groups: [String: MissGroup] = [:]
  for (position, result) in zip(positions, results) {
    offered += result.offered
    for (name, isOffered) in result.valid {
      valid += 1
      if isOffered {
        offeredValid += 1
        continue
      }
      let key = "\(name) after \(result.container)"
      var group = groups[key, default: MissGroup()]
      group.count += 1
      if group.examples.count < 3 {
        group.examples.append(position.label)
      }
      groups[key] = group
    }
  }
  func percent(_ part: Int, _ whole: Int) -> String {
    whole == 0 ? "-" : String(format: "%.1f%%", Double(part) * 100 / Double(whole))
  }
  print("positions: \(positions.count)")
  print("valid starters: \(valid), offered: \(offeredValid) (recall \(percent(offeredValid, valid)))")
  print("offered starters: \(offered)")
  print("")
  print("Missed (valid but not offered), by starter and the parent of the token before the position:")
  let limit = ProcessInfo.processInfo.environment["CORPUS_ALL"] != nil ? Int.max : 80
  for (key, group) in groups.sorted(by: { ($0.value.count, $1.key) > ($1.value.count, $0.key) }).prefix(limit) {
    print("  \(group.count)  \(key)  e.g. \(group.examples.joined(separator: ", "))")
  }
}
