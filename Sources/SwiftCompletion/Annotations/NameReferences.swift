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

@_spi(Compiler) @_spi(ExperimentalLanguageFeatures) @_spi(RawSyntax) import SwiftSyntax

private let baseName = RestrictedSlot(DeclReferenceExprSyntax.layout[.baseName])
private let memberName = MemberAccessExprSyntax.layout[.declName]

let nameReferenceAnnotations: [Annotation] = [
  // The argument names of a compound name, 'foo(x:y:)', start with the same
  // '(' as the arguments of a call, which offer the labels of the callee.
  .restrictedStarters(
    RestrictedSlot(DeclReferenceExprSyntax.layout[.argumentNames]),
    heldBy: nil,
    .excluding([.token(.leftParen)])
  ),
  // As an expression, a name isn't 'deinit' or 'subscript', which start
  // declarations, nor an integer literal, which is a literal expression. An
  // operator only as a whole argument (see below).
  .restrictedStarters(
    baseName,
    heldBy: nil,
    .excluding([.keyword(.`deinit`), .keyword(.`subscript`), .token(.binaryOperator), .token(.integerLiteral)])
  ),
  // Nor 'init', which the type checker requires to be 'self.init'.
  .policy([.restrictedStarters(baseName, heldBy: nil, .excluding([.keyword(.`init`)]))]),
  // A member name isn't '$0' ('x.$0' is an error), nor an operator, which the
  // lexer reads together with the '.' as a postfix operator ('Int.+'). After
  // '.', 'deinit' and 'subscript' are identifiers, member names spelled like
  // the keywords, which the identifier covers.
  .restrictedStarters(
    baseName,
    heldBy: memberName,
    .excluding([
      .token(.binaryOperator), .token(.dollarIdentifier), .keyword(.`deinit`), .keyword(.`subscript`),
    ])
  ),
  // An integer literal is a member name only with a base: 'x.1' is a tuple
  // element, '.1' an invalid floating point literal.
  .restrictedStarters(
    baseName,
    heldBy: memberName,
    .excluding([.token(.integerLiteral)]),
    when: .memberAccessWithoutBase
  ),
  // A key path component is like a member name, but an integer literal needs
  // no base: '\.1'.
  .restrictedStarters(
    baseName,
    heldBy: KeyPathPropertyComponentSyntax.layout[.declName],
    .excluding([
      .token(.binaryOperator), .token(.dollarIdentifier), .keyword(.`deinit`), .keyword(.`subscript`),
    ])
  ),
  // An operator is a reference as a whole argument or tuple element: 'foo(+)',
  // '(+)', not 'let f = +' or '[+, -]'.
  .additionalStarters(LabeledExprSyntax.layout[.expression], [.token(.binaryOperator)]),
]
