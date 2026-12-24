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

@_spi(RawSyntax) import SwiftSyntax
import XCTest

@_spi(Experimental) @testable import SwiftCompletion

final class AnnotationTests: XCTestCase {
  /// The annotations agree with the grammar: what they exclude, select or
  /// attach to exists, and every identifier slot has a role.
  func testAnnotationsMatchTheGrammar() {
    let problems = CompletionGrammar.shared.validate()
    XCTAssertEqual(problems, [], problems.joined(separator: "\n"))
  }

  /// A closure signature doesn't start with an effect: in '{ async in }',
  /// 'async' names a parameter.
  func testClosureSignatureStarters() throws {
    let grammar = CompletionGrammar.shared
    let signature = try XCTUnwrap(
      grammar.layout(of: .closureExpr)?.first { $0.property == ClosureExprSyntax.layout[.signature] }
    )
    let starters = grammar.starters(of: signature, owner: .closureExpr, in: .general, at: .anywhere)
    XCTAssertTrue(starters.contains(.token(.leftParen)))
    XCTAssertFalse(starters.contains(.keyword(.async)))
    XCTAssertFalse(starters.contains(.keyword(.throws)))
  }
}
