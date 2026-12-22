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

// Annotations for expressions and types, checked with swift-parser-cli:
//
// - `rethrows` is only an effect of a function declaration. In a function
//   type, an arrow expression and a closure signature, the effect is `throws`.
// - A closure signature starts with attributes, a capture list, parameters or
//   `async`: `{ throws in }`, `{ -> Int in }` and `{ in }` aren't parsed as
//   signatures.
// - The parser reads `foo(` as a call unless argument labels follow, as in
//   `foo(x:)`, so the witness of a compound name has a label.
// - A suppressed type is spelled with `~`, a prefix operator token.
// - A side of a same-type requirement is a type, or as an expression, an
//   integer literal for a value generic, possibly negated: `N == 3`,
//   `N == -3`, but not `T == "a"`.
// - Generic arguments follow a name: `foo<Int>`, `self<Int>`, `a.b<Int>`,
//   but not `foo()<Int>`, `super<Int>` or `.foo<Int>`.
// - A tuple type followed by effects or '->' is the parameters of a function
//   type: '(Int) async -> Int'.
// - So is a generic argument: `Vector<3, Int>`, `Foo<-1>`, not `Foo<"a">`.
// - An attribute name is a type, but not one starting with `@`, `inout`,
//   `repeat` or a prefix operator.

import SyntaxSupport

public let expressionAnnotations: [Annotation] = [
  .restrictedStarters(SlotName(.throwsClause, "throwsSpecifier"), heldBy: nil, .excluding([.keyword("rethrows")])),
  .restrictedStarters(
    SlotName(.throwsClause, "throwsSpecifier"),
    heldBy: SlotName(.functionEffectSpecifiers, "throwsClause"),
    .excluding([])
  ),
  .restrictedStarters(
    SlotName(.closureExpr, "signature"),
    heldBy: nil,
    .excluding([.keyword("throws"), .token("->"), .keyword("in")])
  ),
  .wraps(.genericSpecializationExpr, only: [.declReferenceExpr, .memberAccessExpr], unless: .memberAccessWithoutBase),
  .readAs(.tupleType, as: .functionType, after: "rightParen"),
  .witness(.declNameArguments, .token("("), ["(", "x", ":", ")"]),
  .witness(.suppressedType, .token("prefixOperator"), ["~", "x"]),
  // The choice "expr" of 'leftType' and 'rightType'.
  .restrictedStarters(
    SlotName(.sameTypeRequirement, "expr"),
    heldBy: nil,
    .only([.token("integerLiteral"), .token("prefixOperator")])
  ),
  // The choice "expr" of the argument.
  .restrictedStarters(
    SlotName(.genericArgument, "expr"),
    heldBy: nil,
    .only([.token("integerLiteral"), .token("prefixOperator")])
  ),
  .restrictedStarters(
    SlotName(.attribute, "attributeName"),
    heldBy: nil,
    .excluding([.token("@"), .keyword("inout"), .keyword("repeat"), .token("prefixOperator")])
  ),
]
