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
// - A closure signature starts with attributes, a capture list or
//   parameters: `{ throws in }`, `{ -> Int in }` and `{ in }` aren't parsed as
//   signatures, and in `{ async in }`, `async` is the name of a parameter.
// - A side of a same-type requirement is a type, or as an expression, an
//   integer literal for a value generic, possibly negated: `N == 3`,
//   `N == -3`, but not `T == "a"`. So is a generic argument: `Vector<3, Int>`,
//   `Foo<-1>`, not `Foo<"a">`.
// - Generic arguments follow a name: `foo<Int>`, `self<Int>`, `a.b<Int>`,
//   but not `foo()<Int>`, `super<Int>` or `.foo<Int>`.
// - A tuple type followed by effects or '->' is the parameters of a function
//   type: '(Int) async -> Int'.
// - An attribute name is a type, but not one starting with `@`, `inout`,
//   `repeat` or a prefix operator.

@_spi(Compiler) @_spi(ExperimentalLanguageFeatures) @_spi(RawSyntax) import SwiftSyntax

let expressionAnnotations: [Annotation] = [
  // In an expression, the parser doesn't start a type with a specifier, e.g.
  // 'sending x' is two identifiers, except after 'as' and 'is', where it
  // parses a type. Nor with a name, 'Foo', 'Self' or 'Swift::Foo', which is a
  // name reference expression.
  .restrictedStarters(
    RestrictedSlot(TypeExprSyntax.layout[.type]),
    heldBy: nil,
    .excluding([
      .keyword(.sending), .keyword(.borrowing), .keyword(.consuming), .keyword(.isolated), .keyword(.nonisolated),
      .keyword(._const), .keyword(.__owned), .keyword(.__shared), .identifier(IdentifierTypeSyntax.layout[.name]),
      .keyword(.Self), .identifier(ModuleSelectorSyntax.layout[.moduleName]),
    ]),
    unless: .typeOperand
  ),
  .policy([
    // Completion doesn't offer what only makes sense in a type or a parameter
    // pack, 'any', 'some', 'each' and 'repeat', nor 'inout' as an expression.
    .restrictedStarters(
      RestrictedSlot(TypeExprSyntax.layout[.type]),
      heldBy: nil,
      .excluding([.keyword(.inout), .keyword(.any), .keyword(.some), .keyword(.each), .keyword(.repeat)]),
      unless: .typeOperand
    ),
    // The expressions of a parameter pack, 'each x' and 'repeat x', which only
    // make sense in a generic context with packs.
    .kinds([.packElementExpr, .packExpansionExpr], .contextOnly),
  ]),
  // '_move' and '_borrow' are identifiers without the experimental features
  // that spell 'consume' and 'borrow' with them.
  .restrictedStarters(
    RestrictedSlot(ConsumeExprSyntax.layout[.consumeKeyword]),
    heldBy: nil,
    .excluding([.keyword(._move)])
  ),
  .restrictedStarters(
    RestrictedSlot(BorrowExprSyntax.layout[.borrowKeyword]),
    heldBy: nil,
    .excluding([.keyword(._borrow)])
  ),
  // 'borrow' is behind an experimental feature in the compiler.
  .policy([
    .restrictedStarters(
      RestrictedSlot(BorrowExprSyntax.layout[.borrowKeyword]),
      heldBy: nil,
      .excluding([.keyword(.borrow)])
    )
  ]),
  // 'rethrows' is only an effect of a function declaration: a function type,
  // an arrow expression, a closure signature and an accessor have 'throws'.
  .restrictedStarters(
    RestrictedSlot(ThrowsClauseSyntax.layout[.throwsSpecifier]),
    heldBy: nil,
    .excluding([.keyword(.`rethrows`)])
  ),
  // The effects of a function declaration, where 'rethrows' is valid.
  .restrictedStarters(
    RestrictedSlot(ThrowsClauseSyntax.layout[.throwsSpecifier]),
    heldBy: FunctionEffectSpecifiersSyntax.layout[.throwsClause],
    .excluding([])
  ),
  // A closure signature starts with attributes, captures or parameters:
  // '{ throws in }', '{ -> Int in }' and '{ in }' aren't signatures, and in
  // '{ async in }', 'async' names a parameter. Effects follow a parameter
  // clause, '{ () async in }'.
  .restrictedStarters(
    RestrictedSlot(ClosureExprSyntax.layout[.signature]),
    heldBy: nil,
    .excluding([.keyword(.`async`), .keyword(.`throws`), .token(.arrow), .keyword(.`in`)])
  ),
  // The parser attaches no trailing closure to a literal or a key path: '1 {}'
  // is two statements. A macro expansion takes its own trailing closure.
  .wrappedStarters(
    .functionCallExpr,
    .excluding([.token(.leftBrace)]),
    wrapping: [
      .booleanLiteralExpr, .floatLiteralExpr, .integerLiteralExpr, .nilLiteralExpr, .regexLiteralExpr,
      .stringLiteralExpr, .keyPathExpr, .macroExpansionExpr,
    ]
  ),
  // A call formed by a trailing closure without an argument list takes no
  // other unlabeled closure: 'foo {1} {2}' is two statements, while
  // 'foo() {1} {2}' calls the call.
  .wrappedStarters(.functionCallExpr, .excluding([.token(.leftBrace)]), when: .bareTrailingClosureCall),
  // An expression isn't continued as a function type, '(A) async throws -> B',
  // which the parser takes for a type in an expression, but which completion
  // doesn't offer after a value.
  .policy([.wrappedStarters(.sequenceExpr, .excluding([.token(.arrow), .keyword(.async), .keyword(.throws)]))]),
  // An expression that is a statement, e.g. 'if true {}', isn't extended.
  .wrappedStarters(nil, .only([]), when: .expressionStatement),
  // Generic arguments follow a name: 'foo<Int>', 'self<Int>', 'a.b<Int>', but
  // not 'foo()<Int>', 'super<Int>' or '.foo<Int>'.
  .wraps(.genericSpecializationExpr, only: [.declReferenceExpr, .memberAccessExpr], unless: .memberAccessWithoutBase),
  // A tuple type followed by effects or '->' is the parameters of a function
  // type: '(Int) async -> Int'.
  .readAs(.tupleType, as: .functionType, after: FunctionTypeSyntax.layout[.rightParen]),
  // A side of a same-type requirement is a type, or an integer literal for a
  // value generic, possibly negated: 'N == 3', 'N == -3', not 'T == "a"'.
  .restrictedStarters(
    RestrictedSlot(SameTypeRequirementSyntax.layout[.leftType], choice: .base(.expr)),
    heldBy: nil,
    .only([.token(.integerLiteral), .token(.prefixOperator)])
  ),
  .restrictedStarters(
    RestrictedSlot(SameTypeRequirementSyntax.layout[.rightType], choice: .base(.expr)),
    heldBy: nil,
    .only([.token(.integerLiteral), .token(.prefixOperator)])
  ),
  // So is a generic argument: 'Vector<3, Int>', 'Foo<-1>', not 'Foo<"a">'.
  .restrictedStarters(
    RestrictedSlot(GenericArgumentSyntax.layout[.argument], choice: .base(.expr)),
    heldBy: nil,
    .only([.token(.integerLiteral), .token(.prefixOperator)])
  ),
  // An attribute name is a type, but not one starting with '@', 'inout',
  // 'repeat', a prefix operator, '(' or '['. The parser takes a type
  // specifier, 'some', 'any' and 'each' after '@' as the name of an attribute,
  // e.g. '@sending'.
  .restrictedStarters(
    RestrictedSlot(AttributeSyntax.layout[.attributeName]),
    heldBy: nil,
    .excluding([
      .token(.atSign), .keyword(.`inout`), .keyword(.`repeat`), .token(.prefixOperator), .token(.leftParen),
      .token(.leftSquare), .keyword(.sending), .keyword(.borrowing), .keyword(.consuming), .keyword(.isolated),
      .keyword(.nonisolated), .keyword(._const), .keyword(.__owned), .keyword(.__shared), .keyword(.some),
      .keyword(.any), .keyword(.each),
    ])
  ),
]
