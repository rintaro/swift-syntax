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
//   as a whole argument or tuple element: `foo(+)`, `(+)`.
// - As a member name: not `$0`, nor an operator, which the lexer reads
//   together with the '.' as a postfix operator ('Int.+'). An integer literal
//   only with a base: `x.1` is a tuple element, `.1` is an invalid floating
//   point literal.

import SyntaxSupport

/// The base name choices that aren't valid as an expression.
let baseNameExcludedInExpressions: Set<Starter> = [
  .keyword("deinit"), .keyword("subscript"), .token("binaryOperator"), .token("integerLiteral"),
]

/// The base name choices that aren't valid in a slot holding a
/// `DeclReferenceExprSyntax`, as 'Kind.child'. Other slots exclude
/// `baseNameExcludedInExpressions`.
let baseNameExcludedBySlot: [String: Set<Starter>] = [
  "MemberAccessExprSyntax.declName": [.token("binaryOperator"), .token("dollarIdentifier")],
  "KeyPathPropertyComponentSyntax.declName": [.token("binaryOperator"), .token("dollarIdentifier")],
]

/// The base name choice that isn't valid in a member name without a base.
let baseNameExcludedWithoutBase: Set<Starter> = [.token("integerLiteral")]

/// Starters that a slot of an expression accepts in addition to the starters
/// of expressions, as 'Kind.child': an operator reference as a whole argument
/// or tuple element.
let expressionSlotAdditions: [String: Set<Starter>] = [
  "LabeledExprSyntax.expression": [.token("binaryOperator")]
]
