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

import CompletionRules
import SwiftSyntax
import SwiftSyntaxBuilder
import SyntaxSupport
import Utils

/// The tables of `CompletionGrammar` in the SwiftCompletion module: the layouts
/// of the nodes, FIRST and nullability per context, and the compiled
/// annotations, from `CompletionRules`.
let completionGrammarTablesFile: SourceFileSyntax = {
  let grammar = CompletionRules.Grammar()
  let rules = grammar.compiledRules()
  let contexts = CompletionRules.Context.allCases

  let kindIndex = Dictionary(uniqueKeysWithValues: rules.kinds.enumerated().map { ($1, $0) })
  func kind(_ kind: SyntaxNodeKind) -> String { "Kind(\(kindIndex[kind]!))" }
  func slot(_ slot: SlotName) -> String { "Slot(\(kind(slot.kind)), \"\(slot.child)\")" }
  func optionalSlot(_ slot: SlotName?) -> String { slot.map { self_slot($0) } ?? "nil" }
  func self_slot(_ s: SlotName) -> String { slot(s) }

  // Starters, each emitted once, and sets of them by index.
  let keywordCaseNames = Dictionary(
    Keyword.allCases.map { ($0.spec.name, "\($0.spec.enumCaseCallName)") },
    uniquingKeysWith: { first, _ in first }
  )
  var starters: [Starter] = []
  var starterIndex: [Starter: Int] = [:]
  var sets: [[Int]] = [[]]
  var setIndex: [[Int]: Int] = [[]: 0]
  func set(_ starterSet: Set<Starter>) -> Int {
    // In a stable order: 'Set' iterates in a different order in each process.
    let indices = starterSet.sorted { $0.description < $1.description }.map { starter -> Int in
      if let index = starterIndex[starter] {
        return index
      }
      starterIndex[starter] = starters.count
      starters.append(starter)
      return starters.count - 1
    }.sorted()
    if let index = setIndex[indices] {
      return index
    }
    setIndex[indices] = sets.count
    sets.append(indices)
    return sets.count - 1
  }
  func starterLiteral(_ starter: Starter) -> String {
    switch starter {
    case .keyword(let name): return ".keyword(.\(keywordCaseNames[name]!))"
    case .token(let name): return ".token(\(stringLiteral(name)))"
    case .identifier(let owner, let child): return ".identifier(Slot(\(kind(owner)), \"\(child)\"))"
    }
  }
  func stringLiteral(_ text: String) -> String {
    "\"" + text.replacingOccurrences(of: "\\", with: "\\\\").replacingOccurrences(of: "\"", with: "\\\"") + "\""
  }
  func condition(_ condition: CompletionRules.Condition?) -> String { condition.map { ".\($0)" } ?? "nil" }
  func context(_ context: CompletionRules.Context?) -> String { context.map { ".\($0)" } ?? "nil" }
  func role(_ role: IdentifierRole) -> String {
    switch role {
    case .valueReference: return ".valueReference"
    case .memberReference: return ".memberReference"
    case .implicitMemberReference: return ".implicitMemberReference"
    case .keyPathMemberReference: return ".keyPathMemberReference"
    case .typeReference: return ".typeReference"
    case .memberTypeReference: return ".memberTypeReference"
    case .attributeName: return ".attributeName"
    case .macroReference: return ".macroReference"
    case .moduleReference: return ".moduleReference"
    case .argumentLabel: return ".argumentLabel"
    case .trailingClosureLabel: return ".trailingClosureLabel"
    case .statementLabelReference: return ".statementLabelReference"
    case .precedenceGroupReference: return ".precedenceGroupReference"
    case .parameterReference: return ".parameterReference"
    case .platformName: return ".platformName"
    case .word(let words): return ".word([\(words.sorted().map(stringLiteral).joined(separator: ", "))])"
    case .declarationName: return ".declarationName"
    case .none: return ".none"
    }
  }

  // Layouts.
  func childLiteral(_ child: Child, owner: SyntaxNodeKind) -> String {
    let childKind: String
    switch child.kind {
    case .node(let nodeKind):
      childKind = ".node(\(kind(nodeKind)))"
    case .nodeChoices(let choices, _):
      childKind = ".choices([\(choices.map { childLiteral($0, owner: owner) }.joined(separator: ", "))])"
    case .collection(let collectionKind, _, let defaultsToEmpty, _, _):
      childKind = ".collection(\(kind(collectionKind)), defaultsToEmpty: \(defaultsToEmpty))"
    case .token(let choices, _, _):
      let tokenStarters = grammar.starters(of: child, owner: owner, in: .general, at: .unrestricted)
      var single = "nil"
      if choices.count == 1, case .token(let token) = choices[0] {
        single = stringLiteral("\(token)")
      }
      childKind = ".token(set: \(set(tokenStarters)), single: \(single))"
    }
    var arguments = [stringLiteral(child.identifier.text), childKind]
    if child.isOptional { arguments.append("optional: true") }
    if child.experimentalFeature != nil { arguments.append("experimental: true") }
    return "Child(\(arguments.joined(separator: ", ")))"
  }
  var kindLiterals: [String] = []
  for nodeKind in rules.kinds {
    let node = rules.nodes[nodeKind]
    let hasSyntaxKind = !nodeKind.isBase && SYNTAX_NODES.contains { $0.kind == nodeKind }
    let syntaxKind = hasSyntaxKind ? ".\(nodeKind.enumCaseCallName)" : "nil"
    let base = node.map { kindIndex[$0.base].map { "Kind(\($0))" } ?? "nil" } ?? "nil"
    var layout = "nil"
    if let children = node?.layoutNode?.children {
      layout =
        "[\n"
        + children.map { child in
          "        "
            + (child.isUnexpectedNodes
              ? "Child(\(stringLiteral(child.identifier.text)), .unexpected)" : childLiteral(child, owner: nodeKind))
            + ",\n"
        }.joined() + "      ]"
    }
    let elements = node?.collectionNode.map { "[\($0.elementChoices.map(kind).joined(separator: ", "))]" } ?? "nil"
    kindLiterals.append(
      "KindInfo(\n"
        + "      name: \(stringLiteral("\(nodeKind.syntaxType)")),\n"
        + "      syntaxKind: \(syntaxKind),\n"
        + "      base: \(base),\n"
        + "      isBase: \(nodeKind.isBase),\n"
        + "      layout: \(layout),\n"
        + "      elements: \(elements)\n"
        + "    )"
    )
  }

  // FIRST and nullability.
  let firstRows = contexts.map { ctx in
    "[" + rules.kinds.map { "\(set(rules.first[ctx]?[$0] ?? []))" }.joined(separator: ", ") + "]"
  }
  let nullableRows = contexts.map { ctx in
    "[" + rules.kinds.filter { rules.nullable[ctx]?.contains($0) ?? false }.map { "\(kindIndex[$0]!)" }
      .joined(separator: ", ") + "]"
  }

  // Annotations, in a stable order.
  let starterRules = rules.starterRules.sorted { "\($0.slot)\($0.heldBy.map { "\($0)" } ?? "")" < "\($1.slot)\($1.heldBy.map { "\($0)" } ?? "")" }
    .map { rule -> String in
      let (excluding, restricted): (Bool, Set<Starter>)
      switch rule.restriction {
      case .excluding(let starters): (excluding, restricted) = (true, starters)
      case .only(let starters): (excluding, restricted) = (false, starters)
      }
      return
        "StarterRule(slot: \(slot(rule.slot)), heldBy: \(optionalSlot(rule.heldBy)), excluding: \(excluding), set: \(set(restricted)), condition: \(condition(rule.condition)), context: \(context(rule.context)))"
    }
  let roleRules = rules.roleRules.sorted { "\($0.slot)\($0.heldBy.map { "\($0)" } ?? "")\($0.condition.map { "\($0)" } ?? "")" < "\($1.slot)\($1.heldBy.map { "\($0)" } ?? "")\($1.condition.map { "\($0)" } ?? "")" }
    .map {
      "RoleRule(slot: \(slot($0.slot)), heldBy: \(optionalSlot($0.heldBy)), role: \(role($0.role)), condition: \(condition($0.condition)))"
    }
  let additional = rules.additionalStarters.sorted { "\($0.key)" < "\($1.key)" }.map { "(\(slot($0.key)), \(set($0.value)))" }
  let elementStarters = rules.elementStarters.sorted { "\($0.key)" < "\($1.key)" }
    .map { "(\(kind($0.key)), \(set($0.value.first)), \(set($0.value.later)))" }
  let prerequisites = rules.prerequisites.sorted { $0.key < $1.key }.map { "(\(stringLiteral($0.key)), \(stringLiteral($0.value)))" }
  func kindList(_ kinds: Set<SyntaxNodeKind>) -> String {
    "[" + kinds.sorted { kindIndex[$0]! < kindIndex[$1]! }.map(kind).joined(separator: ", ") + "]"
  }
  let noNewline = rules.noNewlineStarters.sorted { kindIndex[$0.key]! < kindIndex[$1.key]! }.map { "(\(kind($0.key)), \(set($0.value)))" }
  let notAfterBlankLine = rules.notAfterBlankLineSlots.sorted { "\($0)" < "\($1)" }.map(slot)
  let lineStart = set(rules.lineStartStarters)
  let contextSlots = rules.contextSlots.map { "(.\($0.context), \(slot($0.slot)), \(condition($0.condition)))" }
  let choiceRules = rules.choiceRules.map { rule in
    "(\(slot(rule.slot)), \(kind(rule.enclosing)), ["
      + rule.choices.sorted { kindIndex[$0.key]! < kindIndex[$1.key]! }.map { "(\(kind($0.key)), \(stringLiteral($0.value)))" }
      .joined(separator: ", ") + "])"
  }
  let readings = rules.readings.sorted { kindIndex[$0.key]! < kindIndex[$1.key]! }.flatMap { entry in
    entry.value.map { "(\(kind(entry.key)), \(kind($0.kind)), \(stringLiteral($0.after)))" }
  }
  let wrapperRules = rules.wrapperRules.sorted { kindIndex[$0.key]! < kindIndex[$1.key]! }
    .map { "(\(kind($0.key)), \(kindList($0.value.only)), \(condition($0.value.unless)))" }
  let delimiters = rules.delimiters.sorted { $0.key < $1.key }.map { "(\(stringLiteral($0.key)), \(stringLiteral($0.value)))" }

  func list(_ items: [String]) -> String {
    items.isEmpty ? "[]" : "[\n    " + items.joined(separator: ",\n    ") + ",\n  ]"
  }

  let body = """
    extension CompletionGrammar {
      static let generatedStarters: [CompletionStarter] = \(list(starters.map(starterLiteral)))

      static let generatedStarterSets: [[Int]] = \(list(sets.map { "[\($0.map(String.init).joined(separator: ", "))]" }))

      static let generatedKinds: [KindInfo] = \(list(kindLiterals))

      /// By context, the starter set of each kind.
      static let generatedFirst: [[Int]] = \(list(firstRows))

      /// By context, the nullable kinds.
      static let generatedNullable: [[Int]] = \(list(nullableRows))

      static let generatedStarterRules: [StarterRule] = \(list(starterRules))

      static let generatedRoleRules: [RoleRule] = \(list(roleRules))

      static let generatedAdditionalStarters: [(Slot, Int)] = \(list(additional))

      static let generatedElementStarters: [(Kind, Int, Int)] = \(list(elementStarters))

      static let generatedPrerequisites: [(String, String)] = \(list(prerequisites))

      static let generatedNonEmptyKinds: [Kind] = \(kindList(rules.nonEmptyKinds))

      static let generatedNoTriviaWrappers: [Kind] = \(kindList(rules.noTriviaWrappers))

      static let generatedNoNewlineStarters: [(Kind, Int)] = \(list(noNewline))

      static let generatedNotAfterBlankLineSlots: [Slot] = \(list(notAfterBlankLine))

      static let generatedLineStartStarters: Int = \(lineStart)

      static let generatedNewlineSeparatedKinds: [Kind] = \(kindList(rules.newlineSeparatedKinds))

      static let generatedContextSlots: [(CompletionContext, Slot, CompletionCondition?)] = \(list(contextSlots))

      static let generatedContextBoundaries: [Kind] = \(kindList(rules.contextBoundaries))

      static let generatedChoiceRules: [(Slot, Kind, [(Kind, String)])] = \(list(choiceRules))

      static let generatedReadings: [(Kind, Kind, String)] = \(list(readings))

      static let generatedWrapperRules: [(Kind, [Kind], CompletionCondition?)] = \(list(wrapperRules))

      static let generatedFoldedOnlyKinds: [Kind] = \(kindList(rules.foldedOnlyKinds))

      static let generatedSequenceContinuationKinds: [Kind] = [\(rules.sequenceContinuationKinds.map(kind).joined(separator: ", "))]

      static let generatedMissingKinds: [Kind] = \(kindList(rules.missingKinds))

      static let generatedDelimiters: [(String, String)] = \(list(delimiters))
    }
    """
  return SourceFileSyntax(leadingTrivia: copyrightHeader) {
    DeclSyntax("@_spi(Compiler) @_spi(ExperimentalLanguageFeatures) @_spi(RawSyntax) import SwiftSyntax")
    DeclSyntax("\(raw: body)")
  }
}()
