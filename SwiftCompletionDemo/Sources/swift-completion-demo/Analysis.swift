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

// The analysis at the cursor: the boundary, the completion plan and the
// expectations it comes from, in terms of the editor's text, i.e. ranges as
// UTF-16 `NSRange`s.

import Foundation
@_spi(Experimental) import SwiftCompletion
import SwiftParser
@_spi(RawSyntax) import SwiftSyntax

/// A line of the inspector, with the ranges to highlight while it's hovered.
struct InspectorRow: Identifiable {
  let id = UUID()
  let title: String
  var detail: String = ""
  /// The anchor node, where the compiler puts the hole.
  var anchor: NSRange? = nil
  /// The text before the cursor that the result replaces.
  var replaced: NSRange? = nil
}

struct Analysis {
  /// The cursor, as a UTF-8 offset.
  var offset: Int
  var boundary: [InspectorRow] = []
  var keywords: [InspectorRow] = []
  var tokens: [InspectorRow] = []
  var contributions: [InspectorRow] = []
  var expectations: [InspectorRow] = []
  /// Why there's nothing to show, e.g. the cursor in the middle of a token.
  var note: String? = nil
}

/// Conversions between UTF-8 offsets of the syntax tree and UTF-16 ranges of
/// the text view.
struct TextOffsets {
  let text: String

  func utf8Offset(utf16 offset: Int) -> Int {
    let utf16 = text.utf16
    let index = utf16.index(utf16.startIndex, offsetBy: min(offset, utf16.count))
    return text.utf8.distance(from: text.utf8.startIndex, to: index)
  }

  func utf16Offset(utf8 offset: Int) -> Int {
    let utf8 = text.utf8
    let index = utf8.index(utf8.startIndex, offsetBy: min(offset, utf8.count))
    return text.utf16.distance(from: text.utf16.startIndex, to: index)
  }

  func range(_ start: AbsolutePosition, _ end: AbsolutePosition) -> NSRange {
    let lower = utf16Offset(utf8: start.utf8Offset)
    return NSRange(location: lower, length: utf16Offset(utf8: end.utf8Offset) - lower)
  }

  func range(_ range: Range<AbsolutePosition>?) -> NSRange? {
    range.map { self.range($0.lowerBound, $0.upperBound) }
  }

  /// The range of a node's text, without its trivia.
  func range(of node: Syntax) -> NSRange {
    range(node.positionAfterSkippingLeadingTrivia, node.endPositionBeforeTrailingTrivia)
  }
}

/// A short form of a node: its kind and the start of its text.
func describe(_ node: Syntax) -> String {
  let kind = "\(node.kind.syntaxNodeType)".replacingOccurrences(of: "Syntax", with: "")
  var text = node.trimmedDescription.replacingOccurrences(of: "\n", with: "⏎")
  if text.count > 24 {
    text = String(text.prefix(24)) + "…"
  }
  return text.isEmpty ? kind : "\(kind) '\(text)'"
}

func describe(_ anchor: CompletionAnchor) -> String {
  switch anchor {
  case .fill(let node): return "fill \(describe(node))"
  case .replace(let node): return "replace \(describe(node))"
  case .insertBefore(let node): return "insert before \(describe(node))"
  case .insertAfter(let node): return "insert after \(describe(node))"
  case .wrap(let node): return "wrap \(describe(node))"
  }
}

func describe(_ kind: Contribution.Kind) -> String {
  switch kind {
  case .lookup(let role): return "lookup: \(role)"
  case .members(let base): return "members of \(describe(base))"
  case .implicitMembers: return "implicit members"
  case .keyPathMembers: return "key path members"
  case .memberTypes(let base): return "member types of \(describe(base))"
  case .operators(let base): return "operators after \(describe(base))"
  case .callArguments(let call): return "arguments of \(describe(call))"
  case .callPattern(let callee): return "call patterns of \(describe(callee))"
  case .subscriptPattern(let base): return "subscript patterns of \(describe(base))"
  case .overrides(let decl): return "overrides in \(describe(decl))"
  case .words(let words): return "words: \(words.sorted().joined(separator: ", "))"
  }
}

func describe(_ token: TokenSyntax?) -> String {
  guard let token else {
    return "none"
  }
  let text = token.text.isEmpty ? "" : " '\(token.text)'"
  return "\(token.tokenKind)".components(separatedBy: "(").first! + text
}

/// Analyze `text` with the cursor at the UTF-16 offset.
func analyze(text: String, cursor: Int) -> Analysis {
  let offsets = TextOffsets(text: text)
  let offset = offsets.utf8Offset(utf16: cursor)
  var analysis = Analysis(offset: offset)
  let parsed = Parser.parseIncrementally(source: text, parseTransition: nil)
  let tree = parsed.tree
  guard let boundary = Boundary(parsed: parsed, offset: AbsolutePosition(utf8Offset: offset)) else {
    analysis.note = "The cursor is in the middle of a token."
    return analysis
  }

  // The boundary.
  analysis.boundary = [
    InspectorRow(
      title: "previous",
      detail: describe(boundary.previous),
      anchor: boundary.previous.map { offsets.range(of: Syntax($0)) }
    ),
    InspectorRow(title: "next", detail: describe(boundary.next), anchor: offsets.range(of: Syntax(boundary.next))),
    InspectorRow(
      title: "trivia before",
      detail: [
        boundary.hasTriviaBefore ? "yes" : "no",
        boundary.hasNewlineBefore ? "newline" : nil,
        boundary.hasBlankLineBefore ? "blank line" : nil,
        boundary.erasableTriviaStart != nil ? "erasable" : nil,
      ].compactMap { $0 }.joined(separator: ", "),
      replaced: boundary.erasableTriviaStart.map { offsets.range($0, boundary.position) }
    ),
  ]

  // The plan.
  let walker = ExpectationWalker()
  let expectations = walker.expectations(at: boundary)
  let plan = walker.plan(for: expectations)
  func starterRows(_ starters: Set<PlannedStarter>) -> [InspectorRow] {
    starters.sorted {
      ($0.replacedRange == nil ? 0 : 1, "\($0.starter)") < ($1.replacedRange == nil ? 0 : 1, "\($1.starter)")
    }
    .map { planned in
      InspectorRow(
        title: "\(planned.starter)",
        detail: planned.replacedRange == nil ? "" : "replaces '\(text.utf8Slice(planned.replacedRange!))'",
        replaced: offsets.range(planned.replacedRange)
      )
    }
  }
  analysis.keywords = starterRows(plan.keywords)
  analysis.tokens = starterRows(plan.tokens)
  analysis.contributions = plan.contributions.map { contribution in
    let isInVariant = contribution.anchor.node.root.id != Syntax(tree).id
    var detail = describe(contribution.anchor) + (isInVariant ? " in the variant" : "")
    if let replaced = contribution.replacedRange {
      detail += ", replaces '\(text.utf8Slice(replaced))'"
    }
    return InspectorRow(
      title: describe(contribution.kind),
      detail: detail,
      anchor: isInVariant ? NSRange(location: cursor, length: 0) : offsets.range(of: contribution.anchor.node),
      replaced: offsets.range(contribution.replacedRange)
    )
  }

  // The expectations.
  analysis.expectations = expectations.map { expectation in
    var title = "\(expectation.kind.rawValue): \(expectation.source)"
    if let replaced = expectation.replacedRange {
      title += " (replacing '\(text.utf8Slice(replaced))')"
    }
    return InspectorRow(
      title: title,
      detail: expectation.starters.map(\.description).sorted().joined(separator: " "),
      anchor: expectation.anchor.node.root.id != Syntax(tree).id
        ? NSRange(location: cursor, length: 0) : offsets.range(of: expectation.anchor.node),
      replaced: offsets.range(expectation.replacedRange)
    )
  }
  if expectations.isEmpty {
    analysis.note = "No expectations at the cursor."
  }
  return analysis
}

extension String {
  /// The text in a range of UTF-8 offsets, with whitespace made visible.
  func utf8Slice(_ range: Range<AbsolutePosition>) -> String {
    let bytes = Array(utf8)[range.lowerBound.utf8Offset..<range.upperBound.utf8Offset]
    return String(decoding: bytes, as: UTF8.self).replacingOccurrences(of: " ", with: "·")
      .replacingOccurrences(of: "\t", with: "→")
  }
}
