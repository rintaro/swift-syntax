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

// Witnesses, for validating the expectations against the parser
// (swift-completion-cli): short sentences that start with a starter and
// complete the construct it begins, e.g. 'x: {}' for the label of an
// additional trailing closure. They aren't completion rules, so they are here
// rather than with the annotations, and they are SPI.

@_spi(Compiler) @_spi(ExperimentalLanguageFeatures) @_spi(RawSyntax) import SwiftSyntax

/// A spelling of a single token for `starter`.
@_spi(Testing)
public func tokenSpelling(of starter: CompletionStarter) -> String? {
  switch starter {
  case .keyword:
    return starter.description
  case .identifier:
    return "x"
  case .token(let kind):
    switch kind {
    case .binaryOperator: return "+"
    case .prefixOperator: return "-"
    case .postfixOperator: return nil
    case .integerLiteral: return "1"
    case .regexLiteralPattern: return "a"
    case .floatLiteral: return "1.0"
    case .dollarIdentifier: return "$0"
    case .pound, .rawStringPoundDelimiter, .regexPoundDelimiter: return "#"
    case .singleQuote, .endOfFile: return nil
    default: return starter.description
    }
  }
}

/// A spelling of `starter` that lexes as the intended token when written at a
/// position, for starters without a witness.
@_spi(Testing)
public func representative(of starter: CompletionStarter) -> String? {
  switch starter {
  case .keyword:
    return starter.description
  case .identifier:
    return "x"
  case .token(let kind):
    switch kind {
    case .binaryOperator: return "+ x"
    case .prefixOperator: return "-x"
    case .postfixOperator: return nil
    case .integerLiteral: return "1"
    case .floatLiteral: return "1.0"
    case .dollarIdentifier: return "$0"
    case .stringQuote: return "\"a\""
    case .multilineStringQuote: return "\"\"\"\na\n\"\"\""
    case .regexSlash: return "/a/"
    case .pound: return "#m"
    case .rawStringPoundDelimiter: return "#\"a\"#"
    case .regexPoundDelimiter: return "#/a/#"
    case .singleQuote, .endOfFile: return nil
    default: return starter.description
    }
  }
}

/// Join tokens into source text, without a space where a space would change
/// how the tokens bind, e.g. after '.'.
@_spi(Testing)
public func joinTokens(_ tokens: [String]) -> String {
  // A prefix operator and '&' bind to the operand only without a space.
  let noSpaceAfter: Set<String> = [".", "(", "[", "\\", "#", "@", "$", "-", "~", "&", "<"]
  let noSpaceBefore: Set<String> = [".", ")", "]", ",", ":", ">"]
  // A regex literal: no space inside its slashes.
  if tokens.count == 3, tokens[0] == "/", tokens[2] == "/" {
    return tokens.joined()
  }
  var result = ""
  for (index, token) in tokens.enumerated() {
    if index > 0, !noSpaceAfter.contains(tokens[index - 1]), !noSpaceBefore.contains(token) {
      result += " "
    }
    result += token
  }
  return result
}

/// Witnesses that the grammar's shortest sentences don't give, by the node a
/// starter begins, with "\n" where the parser needs a line break.
private let annotatedWitnesses: [GrammarNodeKind: [CompletionStarter: [String]]] = [
  .kind(.ifConfigDecl): [.token(.poundIf): ["#if", "x", "\n", "#endif"]],
  .kind(.ifConfigClause): [
    .token(.poundIf): ["#if", "x", "\n"],
    .token(.poundElseif): ["#elseif", "x", "\n"],
    .token(.poundElse): ["#else", "\n"],
  ],
  // The first clause of a postfix '#if' holds a postfix member access.
  .kind(.postfixIfConfigExpr): [.token(.poundIf): ["#if", "x", "\n", ".x", "\n", "#endif"]],
  // An editor placeholder is an identifier token spelled '<#x#>'.
  .kind(.editorPlaceholderDecl): [.identifier(EditorPlaceholderDeclSyntax.layout[.placeholder]): ["<#x#>"]],
  .kind(.editorPlaceholderExpr): [.identifier(EditorPlaceholderExprSyntax.layout[.placeholder]): ["<#x#>"]],
  // The parser reads 'foo(' as a call unless argument labels follow.
  .kind(.declNameArguments): [.token(.leftParen): ["(", "x", ":", ")"]],
  // A suppressed type is spelled with '~', a prefix operator token.
  .kind(.suppressedType): [.token(.prefixOperator): ["~", "x"]],
]

/// Witnesses of the starters that a slot accepts in addition to those of its
/// kind, with alternatives where the witness depends on the text after the
/// position.
private let additionalStarterWitnesses: [AnySyntaxProperty: [CompletionStarter: [[String]]]] = [
  // ',' if the closing parenthesis follows, ')' if it's missing.
  LabeledExprSyntax.layout[.expression]: [.token(.binaryOperator): [["+", ","], ["+", ")"]]]
]

private let matchingDelimiters: [String: String] = ["(": ")", "[": "]", "<": ">", "{": "}"]

@_spi(Testing)
public final class WitnessGenerator {
  /// The number of witness variants: the most alternatives of a witness.
  public static let variantCount =
    additionalStarterWitnesses.values.flatMap(\.values).map(\.count).max() ?? 1

  let grammar: CompletionGrammar
  /// Witnesses are generated with all kinds: the oracle checks a witness in
  /// the context of the position.
  private let context: CompletionContext = .matchingPattern
  /// Which of the alternative witnesses to use.
  public let variant: Int
  /// The shortest sentence of each node kind.
  private var shortest: [GrammarNodeKind: [String]] = [:]

  private struct WitnessKey: Hashable {
    let starter: CompletionStarter
    let kind: GrammarNodeKind
  }
  /// Computed witnesses, `nil` values included.
  private var witnesses: [WitnessKey: [String]?] = [:]
  /// Witnesses being computed, to cut cycles through left-recursive nodes.
  private var inProgress: Set<WitnessKey> = []

  public init(grammar: CompletionGrammar = .shared, variant: Int = 0) {
    self.grammar = grammar
    self.variant = variant
    computeShortest()
  }

  // MARK: Shortest sentences

  private func computeShortest() {
    let bases: [GrammarBase] = [.decl, .expr, .pattern, .stmt, .type, .syntax, .syntaxCollection]
    var changed = true
    while changed {
      changed = false
      for kind in grammar.kinds {
        guard let sentence = shortestSentence(of: kind) else {
          continue
        }
        if shortest[.kind(kind)] == nil || sentence.count < shortest[.kind(kind)]!.count {
          shortest[.kind(kind)] = sentence
          changed = true
        }
      }
      for base in bases {
        let candidates = grammar.concreteKinds(of: base, in: context).compactMap { shortest[.kind($0)] }
          .filter { !$0.isEmpty }
        if let best = candidates.min(by: { $0.count < $1.count }),
          shortest[.base(base)] == nil || best.count < shortest[.base(base)]!.count
        {
          shortest[.base(base)] = best
          changed = true
        }
      }
    }
  }

  private func shortestSentence(of kind: SyntaxKind) -> [String]? {
    if let elements = grammar.elements(of: kind) {
      return elements.compactMap { shortest[$0] }.min(by: { $0.count < $1.count })
    }
    guard let layout = grammar.layout(of: kind) else {
      return nil
    }
    var result: [String] = []
    for slot in layout where !slot.isUnexpected && !slot.isOptional && !slot.isExperimental {
      guard let sentence = shortestSentence(of: slot.kind) else {
        return nil
      }
      result += sentence
    }
    return result
  }

  private func shortestSentence(of kind: GrammarChildKind) -> [String]? {
    switch kind {
    case .node(let nodeKind):
      return shortest[nodeKind]
    case .choices(let choices):
      return choices.compactMap { shortestSentence(of: $0) }.min(by: { $0.count < $1.count })
    case .collection(let collection, let defaultsToEmpty):
      return defaultsToEmpty ? [] : shortest[.kind(collection)]
    case .token(let choices):
      return choices.lazy.compactMap { choice -> String? in
        switch choice {
        case .keyword(let keyword): return String(syntaxText: keyword.defaultText)
        case .token(.identifier): return "x"
        case .token(let token): return tokenSpelling(of: .token(token))
        }
      }.first.map { [$0] }
    case .unexpected:
      return []
    }
  }

  // MARK: Witnesses

  /// A sentence starting with `starter` that completes what it begins in
  /// `expectation`.
  public func witness(for starter: CompletionStarter, of expectation: Expectation) -> [String]? {
    switch expectation.witnessSource {
    case .children(let slots, let owner):
      return witness(for: starter, slots: slots, owner: owner)
    case .kind(let kind):
      return witness(for: starter, kind: kind)
    case .sequenceContinuation:
      // An operator, followed by an operand.
      let operators = grammar.rules.sequenceContinuationKinds.filter {
        grammar.first(of: $0, in: context).contains(starter)
      }.compactMap { witness(for: starter, kind: .kind($0)) }
      guard let op = operators.min(by: { $0.count < $1.count }), let operand = shortest[.base(.expr)] else {
        return nil
      }
      return op + operand
    }
  }

  /// A sentence starting with `starter` that forms a complete node of `kind`.
  public func witness(for starter: CompletionStarter, kind: GrammarNodeKind) -> [String]? {
    let key = WitnessKey(starter: starter, kind: kind)
    if let cached = witnesses[key] {
      return cached
    }
    // A cycle: the node starts with itself, e.g. the callee of a call. The
    // shortest witness doesn't go through the cycle.
    guard !inProgress.contains(key) else {
      return nil
    }
    inProgress.insert(key)
    let result = computeWitness(for: starter, kind: kind)
    inProgress.remove(key)
    witnesses[key] = result
    return result
  }

  private func computeWitness(for starter: CompletionStarter, kind: GrammarNodeKind) -> [String]? {
    if let witness = annotatedWitnesses[kind]?[starter] {
      return witness
    }
    let syntaxKind: SyntaxKind
    switch kind {
    case .base(let base):
      return grammar.concreteKinds(of: base, in: context).filter {
        grammar.first(of: $0, in: context).contains(starter)
      }
      .compactMap { witness(for: starter, kind: .kind($0)) }
      .min(by: { $0.count < $1.count })
    case .kind(let kind):
      syntaxKind = kind
    }
    if let elements = grammar.elements(of: syntaxKind) {
      return elements.filter { grammar.first(of: $0, in: context).contains(starter) }
        .compactMap { witness(for: starter, kind: $0) }
        .min(by: { $0.count < $1.count })
    }
    guard let layout = grammar.layout(of: syntaxKind) else {
      return nil
    }
    return witness(for: starter, slots: layout.filter { !$0.isUnexpected }, owner: syntaxKind)
  }

  /// A sentence starting with `starter` that forms the sequence `slots`: the
  /// starter from the first slot that can produce it, followed by the shortest
  /// sentences of the required slots after it. A slot that produces it with
  /// the restrictions is preferred, e.g. the statements of a closure rather
  /// than its signature for 'async', which names a parameter there.
  func witness(for starter: CompletionStarter, slots: [GrammarSlot], owner: SyntaxKind) -> [String]? {
    if let witness = annotatedWitnesses[.kind(owner)]?[starter] {
      return witness
    }
    return witness(for: starter, slots: slots, owner: owner, appliesRestrictions: true)
      ?? witness(for: starter, slots: slots, owner: owner, appliesRestrictions: false)
  }

  private func witness(
    for starter: CompletionStarter,
    slots: [GrammarSlot],
    owner: SyntaxKind,
    appliesRestrictions: Bool
  ) -> [String]? {
    let site = Site(heldBy: nil, conditions: [], appliesRestrictions: appliesRestrictions)
    for (index, slot) in slots.enumerated() where !slot.isExperimental && !slot.isUnexpected {
      if grammar.starters(of: slot, owner: owner, in: context, at: site).contains(starter),
        let property = slot.property,
        let head = witness(for: starter, kind: slot.kind, property: property)
      {
        var tail: [String] = []
        for next in slots[(index + 1)...] where !next.isOptional && !next.isExperimental && !next.isUnexpected {
          guard let sentence = shortestSentence(of: next.kind) else {
            return nil
          }
          tail += sentence
        }
        // An opening delimiter whose closing delimiter is optional.
        if head.count == 1, let close = matchingDelimiters[head[0]], !tail.contains(close) {
          tail.append(close)
        }
        return head + tail
      }
      if !slot.isOptional && !grammar.isNullable(slot.kind, in: context) {
        return nil
      }
    }
    return nil
  }

  private func witness(
    for starter: CompletionStarter,
    kind slotKind: GrammarChildKind,
    property: AnySyntaxProperty
  ) -> [String]? {
    let site = Site(heldBy: nil, conditions: [], appliesRestrictions: false)
    switch slotKind {
    case .node(let kind):
      if let alternatives = additionalStarterWitnesses[property]?[starter] {
        return alternatives[min(variant, alternatives.count - 1)]
      }
      return witness(for: starter, kind: kind)
    case .collection(let kind, _):
      // Elements with restrictions of their own in this slot can start with
      // starters that the elements elsewhere can't, e.g. 'yielding' as a
      // modifier of an accessor.
      if grammar.rules.holdersWithRestrictions.contains(property), let elements = grammar.elements(of: kind) {
        return elements.compactMap { element -> [String]? in
          guard case .kind(let elementKind) = element, let layout = grammar.layout(of: elementKind) else {
            return nil
          }
          return witness(for: starter, slots: layout.filter { !$0.isUnexpected }, owner: elementKind)
        }.min(by: { $0.count < $1.count })
      }
      return witness(for: starter, kind: .kind(kind))
    case .choices(let choices):
      guard let owner = grammar.position(of: property)?.kind else {
        return nil
      }
      return choices.filter { choice in
        grammar.starters(of: GrammarSlot(property, choice), owner: owner, in: context, at: site).contains(starter)
      }
      .compactMap { witness(for: starter, kind: $0, property: property) }
      .min(by: { $0.count < $1.count })
    case .token:
      return tokenSpelling(of: starter).map { [$0] }
    case .unexpected:
      return nil
    }
  }

  // MARK: Recall

  /// The starters of the grammar with candidate sentences for checking that a
  /// starter can be written at a position: its shortest witnesses beginning
  /// nodes of any kind, and its representative. The identifier starters of
  /// all slots are one, since written text is just an identifier.
  public func recallCandidates() -> [(
    name: String, starter: CompletionStarter, sentences: [String]
  )] {
    func probeName(_ starter: CompletionStarter) -> String {
      if case .identifier = starter {
        return "identifier"
      }
      return starter.description
    }
    let kinds =
      grammar.kinds.map { GrammarNodeKind.kind($0) }
      + [.decl, .expr, .pattern, .stmt, .type].map { GrammarNodeKind.base($0) }
    var starters: [String: CompletionStarter] = [:]
    for kind in kinds {
      for starter in grammar.first(of: kind, in: context).sorted(by: { $0.description < $1.description }) {
        starters[probeName(starter)] = starters[probeName(starter)] ?? starter
      }
    }
    return starters.sorted { $0.key < $1.key }.map { name, starter in
      var sentences = Set<String>()
      for kind in kinds {
        if let first = grammar.first(of: kind, in: context).filter({ probeName($0) == name })
          .min(by: { $0.description < $1.description }),
          let witness = witness(for: first, kind: kind)
        {
          sentences.insert(joinTokens(witness))
        }
      }
      if let representative = representative(of: starter) {
        sentences.insert(representative)
      }
      let candidates = Array(sentences).sorted { ($0.count, $0) < ($1.count, $1) }.prefix(4)
      return (name, starter, Array(candidates))
    }
  }
}

extension Expectation {
  /// Whether the starters continue a sequence expression with an operator,
  /// which needs whitespace on both sides.
  @_spi(Testing)
  public var continuesSequence: Bool {
    if case .sequenceContinuation = witnessSource {
      return true
    }
    return false
  }
}
