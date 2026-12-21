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

import SyntaxSupport

/// Restrictions on the starters of the elements of a collection, depending on
/// whether the element is the first one.
struct ElementStarters {
  let first: Set<Starter>
  let later: Set<Starter>
}

let elementStarterRestrictions: [SyntaxNodeKind: ElementStarters] = [
  .ifConfigClauseList: ElementStarters(
    first: [.token("#if")],
    later: [.token("#elseif"), .token("#else")]
  )
]

/// Wrappers that only wrap a node, even if the grammar has the wrapped node as
/// an optional child, so they don't start a node of their base kind.
let wrapperOnlyKinds: Set<SyntaxNodeKind> = [.postfixIfConfigExpr]

/// Starters that are written only at the start of a line.
let lineStartStarters: Set<Starter> = [
  .token("#if"), .token("#elseif"), .token("#else"), .token("#endif"),
]

/// Witnesses for conditional compilation, by the node kind a starter begins,
/// with `"\n"` where the parser needs a line break: after a condition, and
/// before a directive.
func conditionalCompilationWitness(for starter: Starter, kind: SyntaxNodeKind) -> [String]? {
  switch (kind, starter) {
  case (.ifConfigDecl, .token("#if")):
    return ["#if", "x", "\n", "#endif"]
  case (.ifConfigClause, .token("#if")), (.ifConfigClause, .token("#elseif")):
    return ["\(starter)", "x", "\n"]
  case (.ifConfigClause, .token("#else")):
    return ["#else", "\n"]
  case (.postfixIfConfigExpr, .token("#if")):
    // The first clause holds a postfix member access.
    return ["#if", "x", "\n", ".x", "\n", "#endif"]
  default:
    return nil
  }
}
