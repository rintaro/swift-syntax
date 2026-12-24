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
import SwiftSyntax
import XCTest
import _SwiftSyntaxTestSupport

@_spi(Experimental) @testable import SwiftCompletion

/// The starters offered at the position marked `1️⃣` in `markedSource`, by
/// their description, and the roles of the identifier starters.
private func contributions(_ markedSource: String) -> (starters: Set<String>, roles: Set<String>) {
  let (markers, source) = extractMarkers(markedSource)
  let tree = Parser.parse(source: source)
  let position = AbsolutePosition(utf8Offset: markers["1️⃣"]!)
  guard let boundary = Boundary(tree: tree, offset: position) else {
    XCTFail("no boundary")
    return ([], [])
  }
  let walker = ExpectationWalker()
  var starters = Set<String>()
  var roles = Set<String>()
  for expectation in walker.expectations(at: boundary) {
    for starter in expectation.starters {
      starters.insert(starter.description)
      if let role = walker.role(of: starter, in: expectation) {
        roles.insert(role.description)
      }
    }
  }
  return (starters, roles)
}

final class ExpectationWalkerTests: XCTestCase {
  func testMemberAccessOffersMemberNames() {
    let result = contributions("x.1️⃣")
    XCTAssertTrue(result.roles.contains("member reference"))
    XCTAssertFalse(result.starters.contains("binaryOperator"))
    XCTAssertFalse(result.starters.contains("func"))
  }

  func testImplicitMemberAccessOffersContextualMembers() {
    let result = contributions("let x: E = .1️⃣")
    XCTAssertTrue(result.roles.contains("implicit member reference"))
    XCTAssertFalse(result.starters.contains("integerLiteral"))
  }

  /// After a statement and a blank line: not the '(' of a compound name,
  /// which a call offers, nor generic arguments, a postfix '#if' or a ';'.
  /// Generic arguments are offered on the same line only.
  func testAfterStatementAndBlankLine() throws {
    func expectations(_ markedSource: String) throws -> [Expectation] {
      let (markers, source) = extractMarkers(markedSource)
      let boundary = try XCTUnwrap(
        Boundary(tree: Parser.parse(source: source), offset: AbsolutePosition(utf8Offset: markers["1️⃣"]!))
      )
      return ExpectationWalker().expectations(at: boundary)
    }
    let afterBlankLine = try expectations("func f() {\n  foo\n\n  1️⃣\n}")
    XCTAssertFalse(
      afterBlankLine.contains { [.genericSpecializationExpr, .postfixIfConfigExpr].contains($0.nodeKind) }
    )
    XCTAssertFalse(afterBlankLine.contains { $0.nodeKind == .declReferenceExpr })
    XCTAssertFalse(
      afterBlankLine.contains { $0.nodeKind == .codeBlockItem && $0.starters.contains { $0.description == ";" } }
    )
    XCTAssertTrue(try expectations("func f() {\n  foo1️⃣\n}").contains { $0.nodeKind == .genericSpecializationExpr })
    XCTAssertFalse(
      try expectations("func f() {\n  foo\n  1️⃣\n}").contains { $0.nodeKind == .genericSpecializationExpr }
    )
  }

  /// An optional binding is introduced by 'let' or 'var', not by the
  /// underscored specifiers, and '_borrowing' binds only in a matching
  /// pattern.
  func testBindingSpecifiers() {
    let condition = contributions("func f() {\n  if 1️⃣\n}").starters
    XCTAssertTrue(condition.isSuperset(of: ["let", "var"]))
    XCTAssertTrue(condition.isDisjoint(with: ["_mutating", "_borrowing", "_consuming"]), "\(condition)")
    let pattern = contributions("func f() {\n  let 1️⃣\n}").starters
    XCTAssertTrue(pattern.isDisjoint(with: ["_borrowing", "borrowing"]), "\(pattern)")
    let matching = contributions("switch x {\ncase 1️⃣\n}").starters
    XCTAssertTrue(matching.contains("_borrowing"))
  }

  /// The member name of '.|' followed by a name, which the parser reads as
  /// the member name, has the restrictions of a member access without a
  /// base too: no integer literal.
  func testImplicitMemberNameBeforeNextToken() {
    let result = contributions("let x: E = .1️⃣foo")
    XCTAssertTrue(result.roles.contains("implicit member reference"))
    XCTAssertFalse(result.starters.contains("integerLiteral"))
  }

  func testStatementStartOffersDeclarationsAndExpressions() {
    let result = contributions(
      """
      func f() {
        1️⃣
      }
      """
    )
    XCTAssertTrue(result.starters.isSuperset(of: ["func", "let", "if", "return", "#if"]))
    XCTAssertTrue(result.roles.contains("value reference"))
    XCTAssertFalse(result.starters.contains("case"))
    XCTAssertFalse(result.starters.contains("#else"))
  }

  func testTrailingClosureLabelsFollowTheCallOnTheNextLine() {
    let result = contributions(
      """
      func f() {
        foo.bar() { 1 }
        1️⃣
      }
      """
    )
    XCTAssertTrue(result.roles.contains("trailing closure label"))
  }

  func testNoTrailingClosureAfterABlankLine() {
    let result = contributions(
      """
      func f() {
        foo.bar() { 1 }

        1️⃣
      }
      """
    )
    XCTAssertFalse(result.roles.contains("trailing closure label"))
  }

  func testPatternExpressionsOnlyInMatchingPatterns() {
    XCTAssertTrue(contributions("switch v {\ncase .foo(1️⃣\n}").starters.contains("let"))
    XCTAssertFalse(contributions("foo(1️⃣").starters.contains("let"))
  }

  func testAttributeName() {
    let result = contributions(
      """
      struct S {
        @1️⃣
        func f() {}
      }
      """
    )
    XCTAssertTrue(result.roles.contains("attribute name"))
    XCTAssertFalse(result.starters.contains("inout"))
  }

  func testArgumentLabels() {
    XCTAssertTrue(contributions("foo(1️⃣)").roles.contains("argument label"))
  }
}
