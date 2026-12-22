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
//   statement. Witnesses spell out the form.
// - A clause with `#else` has no condition.
// - A clause holds what the block's context holds: statements in a code
//   block, members in a member block, cases in a switch, attributes in an
//   attribute list, and a postfix expression in a postfix `#if`.

import SyntaxSupport

public let conditionalCompilationAnnotations: [Annotation] = [
  .elementStarters(.ifConfigClauseList, first: [.token("#if")], later: [.token("#elseif"), .token("#else")]),
  .kinds([.postfixIfConfigExpr], .wrapperOnly),
  .restrictedStarters(SlotName(.ifConfigClause, "condition"), heldBy: nil, .only([]), when: .elseClause),
  .choiceByEnclosing(
    SlotName(.ifConfigClause, "elements"),
    enclosing: .ifConfigDecl,
    [
      .codeBlockItem: "statements", .memberBlockItem: "decls", .switchCaseList: "switchCases",
      .attributeList: "attributes", .postfixIfConfigExpr: "postfixExpression",
    ]
  ),
  .layout(.lineStart([.token("#if"), .token("#elseif"), .token("#else"), .token("#endif")])),
  .witness(.ifConfigDecl, .token("#if"), ["#if", "x", "\n", "#endif"]),
  .witness(.ifConfigClause, .token("#if"), ["#if", "x", "\n"]),
  .witness(.ifConfigClause, .token("#elseif"), ["#elseif", "x", "\n"]),
  .witness(.ifConfigClause, .token("#else"), ["#else", "\n"]),
  // The first clause holds a postfix member access.
  .witness(.postfixIfConfigExpr, .token("#if"), ["#if", "x", "\n", ".x", "\n", "#endif"]),
]
