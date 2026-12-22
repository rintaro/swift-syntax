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

// The compiled rules, for generating the tables of the SwiftCompletion module:
// what `Grammar` computes from the grammar and the annotations, in plain
// values. The fixed point and the validation stay here; the module only
// queries the tables.

import SyntaxSupport

public struct CompiledStarterRule {
  public let slot: SlotName
  public let heldBy: SlotName?
  public let restriction: Restriction
  public let condition: Condition?
  public let context: Context?
}

public struct CompiledRoleRule {
  public let slot: SlotName
  public let heldBy: SlotName?
  public let role: IdentifierRole
  public let condition: Condition?
}

public struct CompiledRules {
  /// The node kinds of the grammar, in a stable order: base kinds first.
  public let kinds: [SyntaxNodeKind]
  public let nodes: [SyntaxNodeKind: Node]
  public let first: [Context: [SyntaxNodeKind: Set<Starter>]]
  public let nullable: [Context: Set<SyntaxNodeKind>]
  public let foldedOnlyKinds: Set<SyntaxNodeKind>
  public let sequenceContinuationKinds: [SyntaxNodeKind]
  public let missingKinds: Set<SyntaxNodeKind>
  public let starterRules: [CompiledStarterRule]
  public let roleRules: [CompiledRoleRule]
  public let additionalStarters: [SlotName: Set<Starter>]
  public let elementStarters: [SyntaxNodeKind: (first: Set<Starter>, later: Set<Starter>)]
  public let prerequisites: [String: String]
  public let nonEmptyKinds: Set<SyntaxNodeKind>
  public let noTriviaWrappers: Set<SyntaxNodeKind>
  public let noNewlineStarters: [SyntaxNodeKind: Set<Starter>]
  public let notAfterBlankLineSlots: Set<SlotName>
  public let lineStartStarters: Set<Starter>
  public let newlineSeparatedKinds: Set<SyntaxNodeKind>
  public let contextSlots: [(context: Context, slot: SlotName, condition: Condition?)]
  public let contextBoundaries: Set<SyntaxNodeKind>
  public let choiceRules: [(slot: SlotName, enclosing: SyntaxNodeKind, choices: [SyntaxNodeKind: String])]
  public let readings: [SyntaxNodeKind: [(kind: SyntaxNodeKind, after: String)]]
  public let wrapperRules: [SyntaxNodeKind: (only: Set<SyntaxNodeKind>, unless: Condition?)]
  /// Matching delimiters, by token name, e.g. "rightParen" for "leftParen".
  public let delimiters: [String: String]
}

extension Grammar {
  public func compiledRules() -> CompiledRules {
    // All kinds, including the ones excluded from the grammar, e.g.
    // experimental ones, which children of other nodes can refer to.
    let bases = SyntaxNodeKind.allCases.filter(\.isBase).sorted { "\($0)" < "\($1)" }
    let others = SyntaxNodeKind.allCases.filter { !$0.isBase }.sorted { "\($0)" < "\($1)" }
    return CompiledRules(
      kinds: bases + others,
      nodes: nodes,
      first: tables.mapValues(\.first),
      nullable: tables.mapValues(\.nullable),
      foldedOnlyKinds: Set(kindClasses.filter { $0.value == .foldedOnly }.keys),
      sequenceContinuationKinds: sequenceContinuationKinds,
      missingKinds: Set(kindClasses.filter { $0.value == .recoveryOnly && "\($0.key)".hasPrefix("missing") }.keys),
      starterRules: starterRules.flatMap { slot, rules in
        rules.map {
          CompiledStarterRule(
            slot: slot,
            heldBy: $0.heldBy,
            restriction: $0.restriction,
            condition: $0.condition,
            context: $0.context
          )
        }
      },
      roleRules: roleRules.flatMap { slot, rules in
        rules.map { CompiledRoleRule(slot: slot, heldBy: $0.heldBy, role: $0.role, condition: $0.condition) }
      },
      additionalStarters: additionalStarters.mapValues { Set($0.keys) },
      elementStarters: elementStarters,
      prerequisites: prerequisites,
      nonEmptyKinds: nonEmptyKinds,
      noTriviaWrappers: noTriviaWrappers,
      noNewlineStarters: noNewlineStarters,
      notAfterBlankLineSlots: notAfterBlankLineSlots,
      lineStartStarters: lineStartStarters,
      newlineSeparatedKinds: newlineSeparatedKinds,
      contextSlots: contextSlots,
      contextBoundaries: contextBoundaries,
      choiceRules: choiceRules,
      readings: readings,
      wrapperRules: wrapperRules,
      delimiters: Dictionary(uniqueKeysWithValues: delimiters.map { ("\($0)", "\($1)") })
    )
  }
}
