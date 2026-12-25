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

// Annotations for statements, checked with swift-parser-cli:
//
// - `return` has no expression before a token that starts a declaration:
//   `return init` is a return statement followed by an initializer, and
//   `return inout x` one followed by a variable declaration, while
//   `let f = init` is valid. The expressions starting with other declaration
//   keywords, e.g. `let`, aren't expressions there already.
// - `case` doesn't start a statement: `EnumCaseDeclSyntax` is a declaration,
//   but only a member. In the body of a switch case, `case` starts the next
//   case, which the walk offers from the switch case list.

@_spi(Compiler) @_spi(ExperimentalLanguageFeatures) @_spi(RawSyntax) import SwiftSyntax

let statementAnnotations: [Annotation] = [
  // 'return' has no expression before a token that starts a declaration:
  // 'return init' is a return followed by an initializer, though
  // 'let f = init' is valid.
  .restrictedStarters(
    RestrictedSlot(ReturnStmtSyntax.layout[.expression]),
    heldBy: nil,
    .excluding([.keyword(.`init`), .keyword(.`inout`)])
  ),
  // 'case' doesn't start a statement: an enum case is a member. In the body of
  // a switch case, 'case' starts the next case, from the case list.
  .restrictedStarters(RestrictedSlot(CodeBlockItemSyntax.layout[.item]), heldBy: nil, .excluding([.keyword(.`case`)])),
  // The declarations that only a type has, which the compiler rejects in a
  // statement list, of the file too.
  .policy([
    .restrictedStarters(
      RestrictedSlot(CodeBlockItemSyntax.layout[.item]),
      heldBy: nil,
      .excluding([
        .keyword(.deinit), .keyword(.`init`), .keyword(.convenience), .keyword(.required), .keyword(.subscript),
        .keyword(.associatedtype), .keyword(.static),
      ])
    )
  ]),
  // The statements of a coroutine accessor's body, which can 'yield', and
  // of a local scope, rather than of the file.
  .contextSlots(
    .coroutineAccessorStatements,
    [(CodeBlockSyntax.layout[.statements], .coroutineAccessorBody)],
    boundaries: [.closureExpr, .codeBlock, .memberBlock, .accessorBlock, .sourceFile]
  ),
  .contextSlots(
    .localStatements,
    [
      (CodeBlockSyntax.layout[.statements], nil),
      (ClosureExprSyntax.layout[.statements], nil),
      (AccessorBlockSyntax.layout[.accessors], nil),
      (SwitchCaseSyntax.layout[.statements], nil),
    ],
    boundaries: [.closureExpr, .codeBlock, .memberBlock, .accessorBlock, .sourceFile]
  ),
  .policy([
    // The declarations and modifiers that the compiler takes only at the file
    // scope: imports, extensions, operators, precedence groups, macros, file
    // defaults and access levels. 'infix' declares an operator; 'prefix' and
    // 'postfix' are also modifiers of a function.
    .restrictedStarters(
      RestrictedSlot(CodeBlockItemSyntax.layout[.item]),
      heldBy: nil,
      .excluding([
        .keyword(.import), .keyword(.extension), .keyword(.precedencegroup), .keyword(.macro), .keyword(.default),
        .keyword(.private), .keyword(.fileprivate), .keyword(.internal), .keyword(.package), .keyword(.public),
        .keyword(.open), .keyword(.infix),
      ]),
      in: [.localStatements, .coroutineAccessorStatements]
    ),
    // 'return' only in a function or closure: at the file scope, the type
    // checker rejects it.
    .restrictedStarters(
      RestrictedSlot(CodeBlockItemSyntax.layout[.item]),
      heldBy: nil,
      .excluding([.keyword(.return)]),
      in: [.general]
    ),
    // 'yield' only in the body of a coroutine accessor, which the compiler
    // requires.
    .restrictedStarters(
      RestrictedSlot(CodeBlockItemSyntax.layout[.item]),
      heldBy: nil,
      .excluding([.keyword(.yield)]),
      in: [.general, .localStatements]
    ),
  ]),
  // Right after 'if', 'guard' or 'while', '{' is the body: a closure doesn't
  // start the first condition. After a ',', it's a closure.
  .restrictedStarters(
    RestrictedSlot(ConditionElementSyntax.layout[.condition]),
    heldBy: nil,
    .excluding([.token(.leftBrace)]),
    when: .firstConditionElement
  ),
  // A label goes on a loop, 'if', 'guard', 'switch' or 'do'.
  .restrictedStarters(
    RestrictedSlot(LabeledStmtSyntax.layout[.statement]),
    heldBy: nil,
    .only([
      .keyword(.for), .keyword(.while), .keyword(.repeat), .keyword(.if), .keyword(.guard), .keyword(.switch),
      .keyword(.do),
    ])
  ),
]
