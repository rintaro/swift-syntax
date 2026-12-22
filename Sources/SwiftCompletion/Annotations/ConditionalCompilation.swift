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

// Annotations for conditional compilation blocks, which the grammar describes
// more loosely than the parser accepts them:
//
// - Each clause of `IfConfigClauseSyntax` can have any of `#if`, `#elseif`
//   and `#else`, but only the first clause has `#if`, and only the others
//   have `#elseif` and `#else`.
// - `PostfixIfConfigExprSyntax.base` is optional, but the parser only
//   produces a postfix `#if` after an expression, so it never starts one.
// - The directives start a line.
// - `IfConfigClauseSyntax.elements` doesn't say which choice a clause holds,
//   and the condition is optional for `#else`. Whether `#if` after an
//   expression is a postfix `#if` is decided by its first clause: a postfix
//   member access makes it one, and anything else a separate declaration or
//   statement.
// - A clause with `#else` has no condition.
// - A clause holds what the block's context holds: statements in a code
//   block, members in a member block, cases in a switch, attributes in an
//   attribute list, and a postfix expression in a postfix `#if`.

@_spi(Compiler) @_spi(ExperimentalLanguageFeatures) @_spi(RawSyntax) import SwiftSyntax

let conditionalCompilationAnnotations: [Annotation] = [
  .elementStarters(.ifConfigClauseList, first: [.token(.poundIf)], later: [.token(.poundElseif), .token(.poundElse)]),
  .kinds([.postfixIfConfigExpr], .wrapperOnly),
  .restrictedStarters(RestrictedSlot(IfConfigClauseSyntax.layout[.condition]), heldBy: nil, .only([]), when: .elseClause),
  .choiceByEnclosing(
    IfConfigClauseSyntax.layout[.elements],
    enclosing: .ifConfigDecl,
    [
      .codeBlockItem: .kind(.codeBlockItemList), .memberBlockItem: .kind(.memberBlockItemList),
      .switchCaseList: .kind(.switchCaseList), .attributeList: .kind(.attributeList), .postfixIfConfigExpr: .base(.expr),
    ]
  ),
  .layout(.lineStart([.token(.poundIf), .token(.poundElseif), .token(.poundElse), .token(.poundEndif)])),
]
