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
