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

import SwiftParser
@_spi(RawSyntax) import SwiftSyntax
import XCTest
import _SwiftSyntaxTestSupport

@_spi(Experimental) @testable import SwiftCompletion

/// The walk and the plan at the position marked `1️⃣`.
private func walk(_ markedSource: String) throws -> (expectations: [Expectation], plan: CompletionPlan) {
  let (markers, source) = extractMarkers(markedSource)
  let tree = Parser.parse(source: source)
  let boundary = try XCTUnwrap(Boundary(tree: tree, offset: AbsolutePosition(utf8Offset: markers["1️⃣"]!)))
  let walker = ExpectationWalker()
  let expectations = walker.expectations(at: boundary)
  return (expectations, walker.plan(for: expectations))
}

/// The length of the text a result replaces before the position, or `nil` if
/// it's inserted at the position.
private func replacedLength(_ range: Range<AbsolutePosition>?) -> Int? {
  range.map { $0.upperBound.utf8Offset - $0.lowerBound.utf8Offset }
}

/// The keywords and tokens of a plan, by description, with the lengths of the
/// text they replace.
private func starters(_ planned: Set<PlannedStarter>) -> [String: Set<Int?>] {
  planned.reduce(into: [:]) { $0["\($1.starter)", default: []].insert(replacedLength($1.replacedRange)) }
}

final class ReplacementTests: XCTestCase {
  /// A postfix '!' or '?' after whitespace on the same line replaces the
  /// whitespace.
  func testPostfixAfterWhitespaceErasesIt() throws {
    let tokens = starters(try walk("func f() {\n  let x = foo  1️⃣\n}").plan.tokens)
    XCTAssertEqual(tokens["!"], [2])
    XCTAssertEqual(tokens["postfixOperator"], [2])
    // '?' also continues the sequence as a ternary, after the whitespace.
    XCTAssertEqual(tokens["?"], [nil, 2])
  }

  /// Whitespace isn't erased across a newline or a comment.
  func testNoErasingAcrossNewlinesOrComments() throws {
    for source in ["func f() {\n  let x = foo\n  1️⃣\n}", "func f() {\n  let x = foo /* c */ 1️⃣\n}"] {
      XCTAssertNil(starters(try walk(source).plan.tokens)["!"], source)
    }
  }

  /// After '#', the directives spelled with it replace it.
  func testDirectivesAfterPound() throws {
    let keywords = starters(try walk("func f() {\n  #1️⃣\n}").plan.keywords)
    XCTAssertEqual(keywords["#if"], [1])
    XCTAssertEqual(keywords["#sourceLocation"], [1])
  }

  /// A word before the position is complete, like '(fo)': the position
  /// continues it, and nothing replaces it, e.g. '#i' is a macro expansion,
  /// not the start of '#if'.
  func testWordBeforeThePositionIsComplete() throws {
    for source in ["func f() {\n  fo1️⃣\n}", "func f() {\n  #i1️⃣\n}", "let y = x.ba1️⃣"] {
      let plan = try walk(source).plan
      XCTAssertTrue(
        plan.contributions.contains {
          if case .members = $0.kind { return $0.replacedRange == nil }
          return false
        },
        source
      )
      XCTAssertFalse(plan.contributions.contains { $0.replacedRange != nil }, source)
      XCTAssertFalse(plan.keywords.contains { $0.replacedRange != nil }, source)
    }
  }

  /// The condition of '#if' ends with its line: nothing extends it on the
  /// next one.
  func testConditionalCompilationConditionEndsWithItsLine() throws {
    let expectations = try walk("#if true\n1️⃣\n#endif").expectations
    XCTAssertFalse(expectations.contains { $0.nodeKind == .postfixIfConfigExpr })
  }
}
