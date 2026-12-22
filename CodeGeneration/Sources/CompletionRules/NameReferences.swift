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

// Annotations for name references. `DeclReferenceExprSyntax` is used for every
// name reference, and its `baseName` has the token choices of all of them:
// identifier, `self`, `Self`, `init`, `deinit`, `subscript`, `$0`, an operator
// and an integer literal. Which ones the parser accepts depends on the slot
// holding the reference:
//
// - As an expression: not `deinit` and `subscript`, which start declarations,
//   nor an integer literal, which is a literal expression. An operator only
//   as a whole argument or tuple element: `foo(+)`, `(+)`. The parser takes
//   an operator as a reference only if ',' or ')' follows it.
// - As a member name: not `$0`, nor an operator, which the lexer reads
//   together with the '.' as a postfix operator ('Int.+'). An integer literal
//   only with a base: `x.1` is a tuple element, `.1` is an invalid floating
//   point literal.

import SyntaxSupport

private let baseName = SlotName(.declReferenceExpr, "baseName")
private let memberName = SlotName(.memberAccessExpr, "declName")

public let nameReferenceAnnotations: [Annotation] = [
  .restrictedStarters(
    baseName,
    heldBy: nil,
    .excluding([.keyword("deinit"), .keyword("subscript"), .token("binaryOperator"), .token("integerLiteral")])
  ),
  .restrictedStarters(
    baseName,
    heldBy: memberName,
    .excluding([.token("binaryOperator"), .token("dollarIdentifier")])
  ),
  .restrictedStarters(
    baseName,
    heldBy: memberName,
    .excluding([.token("integerLiteral")]),
    when: .memberAccessWithoutBase
  ),
  .restrictedStarters(
    baseName,
    heldBy: SlotName(.keyPathPropertyComponent, "declName"),
    .excluding([.token("binaryOperator"), .token("dollarIdentifier")])
  ),
  // ',' if the closing parenthesis follows, ')' if it's missing.
  .additionalStarters(SlotName(.labeledExpr, "expression"), [.token("binaryOperator"): [["+", ","], ["+", ")"]]]),
]
