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

// Witnesses: short sentences that start with a starter and complete the
// construct it begins, e.g. 'x: {}' for the label of an additional trailing
// closure. The oracle writes them instead of a single token, so that starters
// whose role is decided by later tokens can be checked.

import SyntaxSupport

/// A spelling of a single token for `starter`.
func tokenSpelling(of starter: Starter) -> String? {
  switch starter {
  case .keyword(let name):
    return name
  case .identifier:
    return "x"
  case .token(let name):
    switch name {
    case "binaryOperator": return "+"
    case "prefixOperator": return "-"
    case "postfixOperator": return nil
    case "integerLiteral": return "1"
    case "regexLiteralPattern": return "a"
    case "floatLiteral": return "1.0"
    case "dollarIdentifier": return "$0"
    case "#", "rawStringPoundDelimiter", "regexPoundDelimiter": return "#"
    case "'", "": return nil
    default: return name
    }
  }
}

/// A spelling of the first token choice of a token child.
private func tokenSpelling(of choice: TokenChoice, child: Child, owner: SyntaxNodeKind) -> String? {
  switch choice {
  case .keyword(let keyword):
    return keyword.spec.name
  case .token(.identifier):
    return "x"
  case .token(let token):
    return tokenSpelling(of: .token(token.spec.text ?? "\(token)"))
  }
}

private let matchingDelimiters: [String: String] = ["(": ")", "[": "]", "<": ">", "{": "}"]

/// Join tokens into source text, without a space where a space would change
/// how the tokens bind, e.g. after '.'.
func joinTokens(_ tokens: [String]) -> String {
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

final class WitnessGenerator {
  let grammar: Grammar
  /// Witnesses are generated with all kinds: the oracle checks a witness in
  /// the context of the position.
  private let context: Context = .matchingPattern
  /// The shortest sentence of each node kind.
  private var shortest: [SyntaxNodeKind: [String]] = [:]

  private struct WitnessKey: Hashable {
    let starter: Starter
    let kind: SyntaxNodeKind
  }
  /// Computed witnesses, `nil` values included.
  private var witnesses: [WitnessKey: [String]?] = [:]
  /// Witnesses being computed, to cut cycles through left-recursive nodes.
  private var inProgress: Set<WitnessKey> = []

  /// Which of the alternative witnesses of annotations to use.
  let variant: Int

  init(grammar: Grammar, variant: Int = 0) {
    self.grammar = grammar
    self.variant = variant
    computeShortest()
  }

  // MARK: Shortest sentences

  private func computeShortest() {
    var changed = true
    while changed {
      changed = false
      for (kind, node) in grammar.nodes where !kind.isBase {
        guard let sentence = shortestSentence(of: node) else {
          continue
        }
        if shortest[kind] == nil || sentence.count < shortest[kind]!.count {
          shortest[kind] = sentence
          changed = true
        }
      }
      for (base, kinds) in grammar.allConcreteKinds(in: context) {
        let candidates = kinds.compactMap { shortest[$0] }.filter { !$0.isEmpty }
        if let best = candidates.min(by: { $0.count < $1.count }),
          shortest[base] == nil || best.count < shortest[base]!.count
        {
          shortest[base] = best
          changed = true
        }
      }
    }
  }

  private func shortestSentence(of node: Node) -> [String]? {
    if let collection = node.collectionNode {
      return collection.elementChoices.compactMap { shortest[$0] }.min(by: { $0.count < $1.count })
    }
    guard let layout = node.layoutNode else {
      return nil
    }
    var result: [String] = []
    for child in layout.nonUnexpectedChildren where !child.isOptional && child.experimentalFeature == nil {
      guard let sentence = shortestSentence(of: child, owner: node.kind) else {
        return nil
      }
      result += sentence
    }
    return result
  }

  private func shortestSentence(of child: Child, owner: SyntaxNodeKind) -> [String]? {
    switch child.kind {
    case .node(let kind):
      return shortest[kind]
    case .nodeChoices(let choices, _):
      return choices.compactMap { shortestSentence(of: $0, owner: owner) }.min(by: { $0.count < $1.count })
    case .collection(let kind, _, let defaultsToEmpty, _, _):
      return defaultsToEmpty ? [] : shortest[kind]
    case .token(let choices, _, _):
      return choices.lazy.compactMap { tokenSpelling(of: $0, child: child, owner: owner) }.first.map { [$0] }
    }
  }

  // MARK: Witnesses

  /// A sentence starting with `starter` that completes what it begins in
  /// `expectation`.
  func witness(for starter: Starter, of expectation: Expectation) -> [String]? {
    switch expectation.witnessSource {
    case .children(let children, let owner):
      return witness(for: starter, children: children, owner: owner)
    case .kind(let kind):
      return witness(for: starter, kind: kind)
    case .sequenceContinuation:
      // An operator, followed by an operand.
      let operators = grammar.sequenceContinuationKinds.filter { grammar.first(of: $0, in: context).contains(starter) }
        .compactMap { witness(for: starter, kind: $0) }
      guard let op = operators.min(by: { $0.count < $1.count }), let operand = shortest[.expr] else {
        return nil
      }
      return op + operand
    }
  }

  /// A sentence starting with `starter` that forms a complete node of `kind`.
  func witness(for starter: Starter, kind: SyntaxNodeKind, depth: Int = 0) -> [String]? {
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
    let result = computeWitness(for: starter, kind: kind, depth: depth)
    inProgress.remove(key)
    witnesses[key] = result
    return result
  }

  private func computeWitness(for starter: Starter, kind: SyntaxNodeKind, depth: Int) -> [String]? {
    if let witness = grammar.annotatedWitness(for: starter, kind: kind) {
      return witness
    }
    if let concrete = grammar.concreteKinds(of: kind, in: context) {
      return concrete.filter { grammar.first(of: $0, in: context).contains(starter) }
        .compactMap { witness(for: starter, kind: $0, depth: depth + 1) }
        .min(by: { $0.count < $1.count })
    }
    guard let node = grammar.nodes[kind] else {
      return nil
    }
    if let collection = node.collectionNode {
      return collection.elementChoices.filter { grammar.first(of: $0, in: context).contains(starter) }
        .compactMap { witness(for: starter, kind: $0, depth: depth + 1) }
        .min(by: { $0.count < $1.count })
    }
    guard let layout = node.layoutNode else {
      return nil
    }
    return witness(for: starter, children: layout.nonUnexpectedChildren, owner: kind, depth: depth)
  }

  /// A sentence starting with `starter` that forms the sequence `children`:
  /// the starter from the first child that can produce it, followed by the
  /// shortest sentences of the required children after it.
  func witness(for starter: Starter, children: [Child], owner: SyntaxNodeKind, depth: Int = 0) -> [String]? {
    if let witness = grammar.annotatedWitness(for: starter, kind: owner) {
      return witness
    }
    for (index, child) in children.enumerated() where child.experimentalFeature == nil {
      if grammar.starters(of: child, owner: owner, in: context, at: .unrestricted).contains(starter),
        let head = witness(for: starter, child: child, owner: owner, depth: depth)
      {
        var tail: [String] = []
        for next in children[(index + 1)...] where !next.isOptional && next.experimentalFeature == nil {
          guard let sentence = shortestSentence(of: next, owner: owner) else {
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
      if !child.isOptional && !grammar.isNullable(child, in: context) {
        return nil
      }
    }
    return nil
  }

  private func witness(for starter: Starter, child: Child, owner: SyntaxNodeKind, depth: Int) -> [String]? {
    switch child.kind {
    case .node(let kind), .collection(let kind, _, _, _, _):
      // A starter the slot accepts in addition to those of its kind, e.g. an
      // operator reference as a whole argument, is the whole node.
      let slot = SlotName(owner, child.identifier.text)
      if let witness = grammar.additionalStarterWitness(for: starter, slot: slot, variant: variant) {
        return witness
      }
      // Elements with restrictions of their own in this slot can start with
      // starters that the elements elsewhere can't, e.g. 'yielding' as a
      // modifier of an accessor.
      if case .collection = child.kind, grammar.hasRestrictions(heldBy: slot),
        let elementChoices = grammar.nodes[kind]?.collectionNode?.elementChoices
      {
        return elementChoices.compactMap { element -> [String]? in
          guard let layout = grammar.nodes[element]?.layoutNode else {
            return nil
          }
          return witness(for: starter, children: layout.nonUnexpectedChildren, owner: element, depth: depth + 1)
        }.min(by: { $0.count < $1.count })
      }
      return witness(for: starter, kind: kind, depth: depth + 1)
    case .nodeChoices(let choices, _):
      return choices.filter { grammar.starters(of: $0, owner: owner, in: context, at: .unrestricted).contains(starter) }
        .compactMap { witness(for: starter, child: $0, owner: owner, depth: depth) }
        .min(by: { $0.count < $1.count })
    case .token:
      return tokenSpelling(of: starter).map { [$0] }
    }
  }
}
