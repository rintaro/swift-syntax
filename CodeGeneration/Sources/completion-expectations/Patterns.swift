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

// Annotations for patterns. The grammar has one pattern kind, but the parser
// parses two forms:
//
// - A matching pattern, in 'case', 'if case', 'catch', 'for case' and the
//   pattern of 'if let', can be an expression ('.some(x)', '"a"'), an 'is'
//   pattern, and holds pattern expressions ('let x' in '.foo(let x)').
// - A binding pattern, in a variable declaration and 'for' without 'case',
//   is a name, '_', a tuple of binding patterns, or 'let'/'var' followed by
//   one.
//
// Outside matching patterns, pattern expressions aren't expressions either:
// 'foo(let x)' is an error.

import SyntaxSupport

/// The node kinds that only appear in a matching pattern.
let matchingOnlyKinds: Set<SyntaxNodeKind> = [.expressionPattern, .isTypePattern, .patternExpr]

/// The pattern slots that hold a matching pattern, as 'Kind.child'.
/// 'ForStmtSyntax.pattern' is one only with 'case'.
let matchingPatternSlots: Set<String> = [
  "SwitchCaseItemSyntax.pattern", "MatchingPatternConditionSyntax.pattern", "CatchItemSyntax.pattern",
  "OptionalBindingConditionSyntax.pattern",
]

/// Nodes that start a context of their own, so an enclosing pattern doesn't
/// apply inside them, e.g. a closure in a pattern.
let contextBoundaryKinds: Set<SyntaxNodeKind> = [
  .closureExpr, .codeBlock, .memberBlock, .accessorBlock, .sourceFile,
]
