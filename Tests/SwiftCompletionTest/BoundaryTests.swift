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

@_spi(Experimental) import SwiftCompletion
import SwiftParser
import SwiftSyntax
import XCTest
import _SwiftSyntaxTestSupport

private func boundary(_ markedSource: String) -> Boundary? {
  let (markers, source) = extractMarkers(markedSource)
  return Boundary(tree: Parser.parse(source: source), offset: AbsolutePosition(utf8Offset: markers["1️⃣"]!))
}

final class BoundaryTests: XCTestCase {
  /// The missing tokens at the position are the tokens between the present
  /// tokens around it.
  func testMissingTokens() throws {
    let missingExpression = try XCTUnwrap(boundary("let x = 1️⃣"))
    XCTAssertEqual(missingExpression.missingTokens.map(\.tokenKind), [.identifier("<#expression#>")])
    XCTAssertTrue(missingExpression.missingTokens.allSatisfy { $0.presence == .missing })

    let missingParen = try XCTUnwrap(boundary("foo(bar()1️⃣"))
    XCTAssertEqual(missingParen.missingTokens.map(\.tokenKind), [.rightParen])

    let none = try XCTUnwrap(boundary("foo(1️⃣)"))
    XCTAssertEqual(none.missingTokens.count, 0)

    let startOfFile = try XCTUnwrap(boundary("1️⃣foo"))
    XCTAssertNil(startOfFile.previous)
    XCTAssertEqual(startOfFile.missingTokens.count, 0)
  }

  /// The trivia before the position is the part of the trivia between the
  /// tokens around it that comes before it.
  func testTriviaBeforeThePosition() throws {
    let touching = try XCTUnwrap(boundary("foo1️⃣ \n\nbar"))
    XCTAssertFalse(touching.hasTriviaBefore)

    let inSpaces = try XCTUnwrap(boundary("foo  1️⃣  \n\nbar"))
    XCTAssertTrue(inSpaces.hasTriviaBefore)
    XCTAssertFalse(inSpaces.hasNewlineBefore)

    let afterNewline = try XCTUnwrap(boundary("foo\n1️⃣\nbar"))
    XCTAssertTrue(afterNewline.hasNewlineBefore)
    XCTAssertFalse(afterNewline.hasBlankLineBefore)

    let afterBlankLine = try XCTUnwrap(boundary("foo\n\n  1️⃣bar"))
    XCTAssertTrue(afterBlankLine.hasBlankLineBefore)
  }

  /// '\r\n' is one newline.
  func testCarriageReturnLineFeed() throws {
    let one = try XCTUnwrap(boundary("foo\r\n1️⃣bar"))
    XCTAssertTrue(one.hasNewlineBefore)
    XCTAssertFalse(one.hasBlankLineBefore)

    let two = try XCTUnwrap(boundary("foo\r\n\r\n1️⃣bar"))
    XCTAssertTrue(two.hasBlankLineBefore)
  }

  /// A comment before the position doesn't count as a newline, the newline
  /// after it does.
  func testComments() throws {
    let afterComment = try XCTUnwrap(boundary("foo // c\n1️⃣bar"))
    XCTAssertTrue(afterComment.hasNewlineBefore)
    XCTAssertFalse(afterComment.hasBlankLineBefore)
  }

  /// The trailing trivia of a token has a newline in a multiline string
  /// literal, after the opening quote.
  func testNewlineInTrailingTrivia() throws {
    let afterQuote = try XCTUnwrap(boundary("let s = \"\"\"\n1️⃣abc\n\"\"\""))
    XCTAssertTrue(afterQuote.hasNewlineBefore)
    XCTAssertFalse(afterQuote.hasBlankLineBefore)
  }

  /// A position in the middle of a token has no boundary.
  func testInsideAToken() {
    XCTAssertNil(boundary("fo1️⃣o"))
  }
}
