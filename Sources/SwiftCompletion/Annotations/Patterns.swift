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
//
// A name in a binding pattern is an identifier: `let self = x` is an error,
// while `if let self` and `case let self` are valid.

@_spi(Compiler) @_spi(ExperimentalLanguageFeatures) @_spi(RawSyntax) import SwiftSyntax

let patternAnnotations: [Annotation] = [
  // Expression patterns ('.some(x)', '"a"'), 'is' patterns and pattern
  // expressions ('let x' in '.foo(let x)') only appear in matching patterns:
  // 'let "a" = y', 'for "a" in xs' and 'foo(let x)' are errors.
  .kinds([.expressionPattern, .isTypePattern, .patternExpr], .onlyIn(.matchingPattern)),
  // The patterns of 'case', 'if case', 'catch', 'if let' and 'for case' are
  // matching patterns; the parser parses the pattern of 'if let' as one too.
  // A closure or a block in a pattern starts a context of its own.
  .contextSlots(
    .matchingPattern,
    [
      (SwitchCaseItemSyntax.layout[.pattern], nil),
      (MatchingPatternConditionSyntax.layout[.pattern], nil),
      (CatchItemSyntax.layout[.pattern], nil),
      (OptionalBindingConditionSyntax.layout[.pattern], nil),
      (ForStmtSyntax.layout[.pattern], .forWithCase),
    ],
    boundaries: [.closureExpr, .codeBlock, .memberBlock, .accessorBlock, .sourceFile]
  ),
  // A name in a binding pattern isn't a keyword: 'let self = x' and
  // 'for self in xs' are errors, while 'if let self' and 'case let self' are
  // valid.
  .restrictedStarters(
    RestrictedSlot(IdentifierPatternSyntax.layout[.identifier]),
    heldBy: nil,
    .excluding([.keyword(.`self`), .keyword(.`init`)]),
    in: .general
  ),
  // Nor ever 'deinit' or 'subscript', which start declarations.
  .restrictedStarters(
    RestrictedSlot(IdentifierPatternSyntax.layout[.identifier]),
    heldBy: nil,
    .excluding([.keyword(.`deinit`), .keyword(.`subscript`)])
  ),
  // Right after 'case', 'catch', 'let' in a pattern or 'if let', '@' starts a
  // declaration: an attribute doesn't start the pattern.
  .restrictedStarters(
    RestrictedSlot(SwitchCaseItemSyntax.layout[.pattern]),
    heldBy: nil,
    .excluding([.token(.atSign)])
  ),
  .restrictedStarters(
    RestrictedSlot(MatchingPatternConditionSyntax.layout[.pattern]),
    heldBy: nil,
    .excluding([.token(.atSign)])
  ),
  .restrictedStarters(
    RestrictedSlot(ValueBindingPatternSyntax.layout[.pattern]),
    heldBy: nil,
    .excluding([.token(.atSign)])
  ),
  // After 'catch', '{' is the body, as after 'if'.
  .restrictedStarters(
    RestrictedSlot(CatchItemSyntax.layout[.pattern]),
    heldBy: nil,
    .excluding([.token(.atSign), .token(.leftBrace)])
  ),
  .restrictedStarters(
    RestrictedSlot(OptionalBindingConditionSyntax.layout[.pattern]),
    heldBy: nil,
    .excluding([.token(.atSign)])
  ),
]
