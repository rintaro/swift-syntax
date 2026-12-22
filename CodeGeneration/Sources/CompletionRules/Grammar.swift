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

// Tables derived from the grammar in SyntaxSupport: which tokens and
// identifier slots can start a node (FIRST), and which nodes can wrap a node
// as their first child (Wrappers).

import SwiftSyntax
import SyntaxSupport

/// Something that can start a node.
public enum Starter: Hashable, CustomStringConvertible {
  /// A keyword, e.g. `func`.
  case keyword(String)
  /// A non-identifier token, e.g. `(` or `binaryOperator`.
  case token(String)
  /// An identifier in a specific child of a node, whose role decides the
  /// contribution, e.g. `DeclReferenceExprSyntax.baseName`.
  case identifier(owner: SyntaxNodeKind, child: String)

  public var description: String {
    switch self {
    case .keyword(let name): return name
    case .token(let name): return name
    case .identifier(let owner, let child): return "identifier[\(owner.syntaxType).\(child)]"
    }
  }
}

/// A spelling of a single token for `starter`.
public func tokenSpelling(of starter: Starter) -> String? {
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

/// Matching delimiters. An optional opening delimiter with a matching optional
/// closing delimiter later in the layout encloses the children between them,
/// which can't be present without the delimiters.
let delimiters: [Token: Token] = [
  .leftParen: .rightParen, .leftSquare: .rightSquare, .leftAngle: .rightAngle, .leftBrace: .rightBrace,
]

/// Where the starters of a slot are asked for: the slot holding the node
/// with the slot, and the conditions that hold on the node holding it.
public struct Site {
  public let heldBy: SlotName?
  public let conditions: Set<Condition>
  /// The choices of slots with node choices that the node's enclosing nodes
  /// decide.
  public var selectedChoices: [SlotName: String] = [:]
  /// Whether the restrictions of starters apply.
  public var appliesRestrictions = true
  /// Whether a blank line is between the node and the position.
  public var isAfterBlankLine = false

  public init(
    heldBy: SlotName?,
    conditions: Set<Condition>,
    selectedChoices: [SlotName: String] = [:],
    appliesRestrictions: Bool = true,
    isAfterBlankLine: Bool = false
  ) {
    self.heldBy = heldBy
    self.conditions = conditions
    self.selectedChoices = selectedChoices
    self.appliesRestrictions = appliesRestrictions
    self.isAfterBlankLine = isAfterBlankLine
  }

  /// A node not held by a slot with annotations of its own.
  public static let anywhere = Site(heldBy: nil, conditions: [])
  /// Any starter of a slot, for spelling a witness, whose starter has been
  /// decided already, and for validating annotations.
  public static let unrestricted = Site(heldBy: nil, conditions: [], appliesRestrictions: false)
}

/// The position of an element in a collection.
public enum ElementPosition {
  case first
  case later
}

public final class Grammar {
  public let nodes: [SyntaxNodeKind: Node]
  /// The kind for the name of a runtime `SyntaxKind`, e.g. "functionCallExpr".
  public let kindsByName: [String: SyntaxNodeKind]

  // MARK: Compiled annotations

  /// The elements that can follow an expression in a sequence expression.
  public private(set) var sequenceContinuationKinds: [SyntaxNodeKind] = []
  var kindClasses: [SyntaxNodeKind: KindClass] = [:]
  struct StarterRule {
    let heldBy: SlotName?
    let restriction: Restriction
    let condition: Condition?
    let context: Context?
  }
  var starterRules: [SlotName: [StarterRule]] = [:]
  /// The slots that hold a node with restricted starters of their own.
  var holdersWithRestrictions: Set<SlotName> = []
  var roleRules: [SlotName: [(heldBy: SlotName?, role: IdentifierRole, condition: Condition?)]] = [:]
  var readings: [SyntaxNodeKind: [(kind: SyntaxNodeKind, after: String)]] = [:]
  var wrapperRules: [SyntaxNodeKind: (only: Set<SyntaxNodeKind>, unless: Condition?)] = [:]
  public private(set) var choiceRules:
    [(slot: SlotName, enclosing: SyntaxNodeKind, choices: [SyntaxNodeKind: String])] = []
  var additionalStarters: [SlotName: [Starter: [[String]]]] = [:]
  /// The number of witness variants: the most alternatives of a witness.
  public private(set) var witnessVariantCount = 1
  var elementStarters: [SyntaxNodeKind: (first: Set<Starter>, later: Set<Starter>)] = [:]
  var prerequisites: [String: String] = [:]
  var nonEmptyKinds: Set<SyntaxNodeKind> = []
  var noTriviaWrappers: Set<SyntaxNodeKind> = []
  var noNewlineStarters: [SyntaxNodeKind: Set<Starter>] = [:]
  var notAfterBlankLineSlots: Set<SlotName> = []
  var lineStartStarters: Set<Starter> = []
  var newlineSeparatedKinds: Set<SyntaxNodeKind> = []
  var witnesses: [SyntaxNodeKind: [Starter: [String]]] = [:]
  var contextSlots: [(context: Context, slot: SlotName, condition: Condition?)] = []
  var contextBoundaries: Set<SyntaxNodeKind> = []

  // MARK: Tables

  struct Table {
    /// The concrete kinds for each base kind, e.g. all expressions for `.expr`.
    var concreteKinds: [SyntaxNodeKind: [SyntaxNodeKind]] = [:]
    var first: [SyntaxNodeKind: Set<Starter>] = [:]
    var nullable: Set<SyntaxNodeKind> = []
  }

  var tables: [Context: Table] = [:]

  public init(includeExperimental: Bool = false, annotations: [Annotation] = allAnnotations) {
    var nodes: [SyntaxNodeKind: Node] = [:]
    var kindsByName: [String: SyntaxNodeKind] = [:]
    for node in SYNTAX_NODES where includeExperimental || node.experimentalFeature == nil {
      nodes[node.kind] = node
      kindsByName["\(node.kind)"] = node.kind
    }
    self.nodes = nodes
    self.kindsByName = kindsByName
    compile(annotations)
    for context in Context.allCases {
      tables[context] = computeTable(in: context)
    }
    let problems = validate(annotations)
    precondition(problems.isEmpty, "invalid annotations:\n" + problems.joined(separator: "\n"))
  }

  private func compile(_ annotations: [Annotation]) {
    for annotation in annotations {
      switch annotation {
      case .kinds(let kinds, let kindClass):
        for kind in kinds where kindClasses[kind] == nil {
          kindClasses[kind] = kindClass
        }
        if kindClass == .sequenceOnly {
          sequenceContinuationKinds += kinds
        }
      case .restrictedStarters(let slot, let heldBy, let restriction, let condition, let context):
        starterRules[slot, default: []].append(
          StarterRule(heldBy: heldBy, restriction: restriction, condition: condition, context: context)
        )
        if let heldBy {
          holdersWithRestrictions.insert(heldBy)
        }
      case .choiceByEnclosing(let slot, let enclosing, let choices):
        choiceRules.append((slot, enclosing, choices))
      case .wraps(let wrapper, let only, let condition):
        wrapperRules[wrapper] = (only, condition)
      case .readAs(let kind, let other, let after):
        readings[kind, default: []].append((other, after))
      case .identifierRole(let slot, let role, let heldBy, let condition):
        roleRules[slot, default: []].append((heldBy, role, condition))
      case .additionalStarters(let slot, let starters):
        additionalStarters[slot, default: [:]].merge(starters) { $1 }
        witnessVariantCount = max(witnessVariantCount, starters.values.map(\.count).max() ?? 1)
      case .elementStarters(let kind, let first, let later):
        elementStarters[kind] = (first, later)
      case .requires(let child, let earlier):
        prerequisites[child] = earlier
      case .nonEmpty(let kinds):
        nonEmptyKinds.formUnion(kinds)
      case .layout(.noTriviaBefore(let wrappers)):
        noTriviaWrappers.formUnion(wrappers)
      case .layout(.notAfterBlankLine(let slots)):
        notAfterBlankLineSlots.formUnion(slots)
      case .layout(.noNewlineBefore(let wrappers, let starters)):
        for wrapper in wrappers {
          noNewlineStarters[wrapper, default: []].formUnion(starters)
        }
      case .layout(.lineStart(let starters)):
        lineStartStarters.formUnion(starters)
      case .layout(.newlineSeparated(let kinds)):
        newlineSeparatedKinds.formUnion(kinds)
      case .witness(let kind, let starter, let tokens):
        witnesses[kind, default: [:]][starter] = tokens
      case .contextSlots(let context, let slots, let boundaries):
        contextSlots += slots.map { (context, $0.0, $0.1) }
        contextBoundaries.formUnion(boundaries)
      }
    }
  }

  // MARK: Validation

  /// The problems of annotations that don't match the grammar: slots that
  /// don't exist, choices a slot doesn't have, kinds in two classes, and
  /// witnesses that don't start with their starter.
  public func validate(_ annotations: [Annotation]) -> [String] {
    var problems: [String] = []
    // A child of the layout, or a choice of a child with node choices.
    func child(of slot: SlotName) -> Child? {
      let children = nodes[slot.kind]?.layoutNode?.children ?? []
      let choices = children.flatMap { child -> [Child] in
        if case .nodeChoices(let choices, _) = child.kind {
          return choices
        }
        return []
      }
      return (children + choices).first { $0.identifier.text == slot.child }
    }
    func checkSlot(_ slot: SlotName) {
      if child(of: slot) == nil {
        problems.append("no slot \(slot)")
      }
    }
    func checkCollection(_ kind: SyntaxNodeKind) {
      if nodes[kind]?.collectionNode == nil {
        problems.append("\(kind.syntaxType) isn't a collection")
      }
    }
    // Every identifier slot has a role for any holder, including the choices
    // of a slot with node choices.
    for (kind, node) in nodes {
      let children = node.layoutNode?.nonUnexpectedChildren ?? []
      let choices = children.flatMap { child -> [Child] in
        if case .nodeChoices(let choices, _) = child.kind {
          return choices
        }
        return []
      }
      for child in children + choices where child.experimentalFeature == nil {
        guard case .token(let choices, _, _) = child.kind,
          choices.contains(where: { if case .token(.identifier) = $0 { return true } else { return false } })
        else {
          continue
        }
        let slot = SlotName(kind, child.identifier.text)
        let hasRole = annotations.contains {
          if case .identifierRole(slot, _, nil, nil) = $0 { return true } else { return false }
        }
        if !hasRole {
          problems.append("\(slot) has no identifier role")
        }
      }
    }
    var classes: [SyntaxNodeKind: KindClass] = [:]
    for annotation in annotations {
      switch annotation {
      case .kinds(let kinds, let kindClass):
        for kind in kinds {
          if let existing = classes[kind], existing != kindClass {
            problems.append("\(kind.syntaxType) is in two kind classes")
          }
          classes[kind] = kindClass
        }
      case .restrictedStarters(let slot, let heldBy, let restriction, _, _):
        heldBy.map(checkSlot)
        guard let child = child(of: slot) else {
          problems.append("no slot \(slot)")
          continue
        }
        let all = Context.allCases.reduce(into: Set<Starter>()) {
          $0.formUnion(self.starters(of: child, owner: slot.kind, in: $1, at: .unrestricted))
        }
        let restricted: Set<Starter>
        switch restriction {
        case .excluding(let starters), .only(let starters):
          restricted = starters
        }
        for starter in restricted.subtracting(all) {
          problems.append("\(slot) has no starter \(starter)")
        }
      case .identifierRole(let slot, _, let heldBy, _):
        heldBy.map(checkSlot)
        guard let child = child(of: slot), case .token(let choices, _, _) = child.kind,
          choices.contains(where: { if case .token(.identifier) = $0 { return true } else { return false } })
        else {
          problems.append("\(slot) isn't an identifier slot")
          continue
        }
      case .readAs(let kind, let other, let after):
        if nodes[kind] == nil {
          problems.append("no node \(kind.syntaxType)")
        }
        checkSlot(SlotName(other, after))
      case .wraps(let wrapper, let only, _):
        for kind in [wrapper] + Array(only) where nodes[kind] == nil {
          problems.append("no node \(kind.syntaxType)")
        }
      case .choiceByEnclosing(let slot, let enclosing, let choices):
        guard case .nodeChoices(let children, _) = child(of: slot)?.kind else {
          problems.append("\(slot) has no node choices")
          continue
        }
        if nodes[enclosing] == nil {
          problems.append("no node \(enclosing.syntaxType)")
        }
        for (parent, choice) in choices {
          if nodes[parent] == nil {
            problems.append("no node \(parent.syntaxType)")
          }
          if !children.contains(where: { $0.identifier.text == choice }) {
            problems.append("\(slot) has no choice \(choice)")
          }
        }
      case .additionalStarters(let slot, let witnesses):
        checkSlot(slot)
        for (starter, alternatives) in witnesses {
          if alternatives.isEmpty || alternatives.contains(where: { $0.first != tokenSpelling(of: starter) }) {
            problems.append("a witness of \(starter) in \(slot) doesn't start with it")
          }
        }
      case .elementStarters(let kind, _, _):
        checkCollection(kind)
      case .requires(let child, let earlier):
        let hasPair = nodes.values.contains { node in
          let names = node.layoutNode?.children.map(\.identifier.text) ?? []
          return names.firstIndex(of: earlier).flatMap { e in names.firstIndex(of: child).map { e < $0 } } ?? false
        }
        if !hasPair {
          problems.append("no node has \(earlier) before \(child)")
        }
      case .nonEmpty(let kinds), .layout(.newlineSeparated(let kinds)):
        kinds.forEach(checkCollection)
      case .layout(.notAfterBlankLine(let slots)):
        slots.forEach(checkSlot)
      case .layout(.noTriviaBefore), .layout(.noNewlineBefore), .layout(.lineStart):
        break
      case .witness(let kind, let starter, let witness):
        if nodes[kind] == nil {
          problems.append("no node \(kind.syntaxType)")
        }
        // Identifiers and tokens without a fixed spelling can be spelled in
        // any way, e.g. an editor placeholder or '~'.
        if tokenSpelling(of: starter) == starter.description, witness.first != starter.description {
          problems.append("the witness of \(starter) for \(kind.syntaxType) doesn't start with it")
        }
      case .contextSlots(_, let slots, _):
        slots.map(\.0).forEach(checkSlot)
      }
    }
    return problems
  }

  /// The slots holding a node of `kind` that have no annotation as a holder,
  /// for annotations that depend on the slot holding a node.
  public func holdersWithoutAnnotations(of kind: SyntaxNodeKind) -> [SlotName] {
    var result: [SlotName] = []
    for node in SYNTAX_NODES where nodes[node.kind] != nil {
      for child in node.layoutNode?.nonUnexpectedChildren ?? [] {
        if case .node(kind) = child.kind {
          let slot = SlotName(node.kind, child.identifier.text)
          if !holdersWithRestrictions.contains(slot) {
            result.append(slot)
          }
        }
      }
    }
    return result
  }

  // MARK: Queries

  /// The concrete kinds of a base kind that can start a node of it in the
  /// context.
  public func concreteKinds(of base: SyntaxNodeKind, in context: Context) -> [SyntaxNodeKind]? {
    tables[context]!.concreteKinds[base]
  }

  /// All base kinds with concrete kinds, and their concrete kinds.
  public func allConcreteKinds(in context: Context) -> [SyntaxNodeKind: [SyntaxNodeKind]] {
    tables[context]!.concreteKinds
  }

  public func first(of kind: SyntaxNodeKind, in context: Context) -> Set<Starter> {
    tables[context]!.first[kind, default: []]
  }

  /// The starters of an element of a collection at the position.
  public func elementStarters(
    of kind: SyntaxNodeKind,
    at position: ElementPosition,
    in context: Context
  ) -> Set<Starter> {
    guard let elementChoices = nodes[kind]?.collectionNode?.elementChoices else {
      return []
    }
    let starters = elementChoices.reduce(into: Set<Starter>()) { $0.formUnion(first(of: $1, in: context)) }
    guard let restriction = elementStarters[kind] else {
      return starters
    }
    return starters.intersection(position == .first ? restriction.first : restriction.later)
  }

  /// The role of an identifier starter at a site: the role for the slot
  /// holding the node if it has its own, and otherwise the one for any slot.
  public func role(of starter: Starter, at site: Site?) -> IdentifierRole? {
    guard case .identifier(let owner, let child) = starter, let rules = roleRules[SlotName(owner, child)] else {
      return nil
    }
    let specific = rules.filter { $0.heldBy != nil && $0.heldBy == site?.heldBy }
    let applicable = specific.isEmpty ? rules.filter { $0.heldBy == nil } : specific
    // A rule with a condition that holds takes precedence.
    return applicable.first { rule in rule.condition.map { site?.conditions.contains($0) ?? false } ?? false }?.role
      ?? applicable.first { $0.condition == nil }?.role
  }

  /// The kinds a node of `kind` can be read as when more text follows, with
  /// their children after the node's tokens.
  public func readings(of kind: SyntaxNodeKind) -> [(kind: SyntaxNodeKind, children: [Child])] {
    readings[kind, default: []].compactMap { reading in
      guard let children = nodes[reading.kind]?.layoutNode?.nonUnexpectedChildren,
        let index = children.firstIndex(where: { $0.identifier.text == reading.after })
      else {
        return nil
      }
      return (reading.kind, Array(children[(index + 1)...]))
    }
  }

  /// Whether nodes held by the slot have restrictions of their own.
  public func hasRestrictions(heldBy slot: SlotName) -> Bool {
    holdersWithRestrictions.contains(slot)
  }

  /// Whether a collection has at least one element.
  public func isNonEmpty(_ kind: SyntaxNodeKind) -> Bool {
    nonEmptyKinds.contains(kind)
  }

  /// Whether the slot of a wrapper after the wrapped node follows it without
  /// trivia.
  /// The starters of a wrapper's slot after the wrapped node that don't follow
  /// a newline.
  public func startersRequiringNoNewline(wrapper kind: SyntaxNodeKind) -> Set<Starter> {
    noNewlineStarters[kind, default: []]
  }

  public func requiresNoTriviaBefore(wrapper kind: SyntaxNodeKind) -> Bool {
    noTriviaWrappers.contains(kind)
  }

  /// Whether a starter is written only at the start of a line.
  public func requiresLineStart(_ starter: Starter) -> Bool {
    lineStartStarters.contains(starter)
  }

  /// Whether the elements of a collection are separated by a newline or ';'.
  public func isNewlineSeparated(_ kind: SyntaxNodeKind) -> Bool {
    newlineSeparatedKinds.contains(kind)
  }

  /// The annotated witness of a starter beginning a node of the kind.
  public func annotatedWitness(for starter: Starter, kind: SyntaxNodeKind) -> [String]? {
    witnesses[kind]?[starter]
  }

  /// The witness of a starter that a slot accepts in addition to those of its
  /// kind.
  public func additionalStarterWitness(for starter: Starter, slot: SlotName, variant: Int) -> [String]? {
    additionalStarters[slot]?[starter].map { $0[min(variant, $0.count - 1)] }
  }

  /// The context that a slot starts, given the node holding it, if any.
  public func context(startedBy slot: SlotName, conditions: Set<Condition>) -> Context? {
    contextSlots.first { $0.slot == slot && ($0.condition.map { conditions.contains($0) } ?? true) }?.context
  }

  /// Whether nodes of the kind start a context of their own.
  public func isContextBoundary(_ kind: SyntaxNodeKind) -> Bool {
    contextBoundaries.contains(kind)
  }

  // MARK: FIRST

  private func computeTable(in context: Context) -> Table {
    var table = Table()
    for node in SYNTAX_NODES where nodes[node.kind] != nil {
      if !node.kind.isBase, startsBase(node.kind, in: context) {
        table.concreteKinds[node.base, default: []].append(node.kind)
      }
    }
    tables[context] = table
    var changed = true
    while changed {
      changed = false
      // Base kinds are computed from their concrete kinds below.
      for kind in nodes.keys where !kind.isBase {
        let (newFirst, newNullable) = computeFirst(of: kind, in: context)
        if newFirst != tables[context]!.first[kind, default: []] {
          tables[context]!.first[kind] = newFirst
          changed = true
        }
        if newNullable, !tables[context]!.nullable.contains(kind) {
          tables[context]!.nullable.insert(kind)
          changed = true
        }
      }
      // Base kinds aren't in `nodes`. Compute them from their concrete kinds.
      for (base, kinds) in tables[context]!.concreteKinds {
        let newFirst = kinds.reduce(into: Set<Starter>()) { $0.formUnion(first(of: $1, in: context)) }
        if newFirst != tables[context]!.first[base, default: []] {
          tables[context]!.first[base] = newFirst
          changed = true
        }
      }
    }
    return tables[context]!
  }

  /// Whether nodes of the kind start a node of their base kind in the context.
  private func startsBase(_ kind: SyntaxNodeKind, in context: Context) -> Bool {
    // Underscored kinds are internal to a specific construct, e.g. the
    // version of 'canImport'.
    if "\(kind)".hasPrefix("_") {
      return false
    }
    switch kindClasses[kind] {
    case nil:
      return true
    case .onlyIn(let only):
      return only == context
    case .foldedOnly, .sequenceOnly, .recoveryOnly, .contextOnly, .wrapperOnly:
      return false
    }
  }

  private func computeFirst(of kind: SyntaxNodeKind, in context: Context) -> (Set<Starter>, Bool) {
    guard let node = nodes[kind] else {
      return ([], false)
    }
    if node.collectionNode != nil {
      // Whether the collection can be empty depends on the child that holds
      // it (see `isNullable`).
      return (elementStarters(of: kind, at: .first, in: context), false)
    }
    guard let layout = node.layoutNode else {
      return ([], false)
    }
    return startersOfSequence(layout.nonUnexpectedChildren, owner: kind, in: context, at: .anywhere)
  }

  /// The starters of a sequence of children of `owner`, and whether all of them
  /// can be absent.
  public func startersOfSequence(
    _ children: [Child],
    owner: SyntaxNodeKind,
    in context: Context,
    at site: Site
  ) -> (Set<Starter>, Bool) {
    var result = Set<Starter>()
    var index = 0
    while index < children.count {
      let child = children[index]
      if child.experimentalFeature != nil {
        index += 1
        continue
      }
      // An optional opening delimiter: the children up to its closing
      // delimiter can't be present without it.
      if child.isOptional, let open = singleToken(of: child), let close = delimiters[open],
        let closeIndex = children[(index + 1)...].firstIndex(where: { $0.isOptional && singleToken(of: $0) == close })
      {
        result.formUnion(starters(of: child, owner: owner, in: context, at: site))
        index = closeIndex + 1
        continue
      }
      // A child that can't be present without an earlier child, which is
      // absent here.
      if let prerequisite = prerequisites[child.identifier.text],
        children[..<index].contains(where: { $0.identifier.text == prerequisite })
      {
        index += 1
        continue
      }
      result.formUnion(starters(of: child, owner: owner, in: context, at: site))
      if !child.isOptional && !isNullable(child, in: context) {
        return (result, false)
      }
      index += 1
    }
    return (result, true)
  }

  private func singleToken(of child: Child) -> Token? {
    if case .token(let choices, _, _) = child.kind, choices.count == 1, case .token(let token) = choices[0] {
      return token
    }
    return nil
  }

  /// The starters of a child of `owner`, where `owner` is at `site`.
  public func starters(of child: Child, owner: SyntaxNodeKind, in context: Context, at site: Site) -> Set<Starter> {
    let slot = SlotName(owner, child.identifier.text)
    if site.isAfterBlankLine && notAfterBlankLineSlots.contains(slot) {
      return []
    }
    let starters: Set<Starter>
    switch child.kind {
    case .node(let kind):
      if holdersWithRestrictions.contains(slot) {
        // A node with restrictions of its own in this slot.
        starters = startersOfNode(kind, heldBy: slot, in: context)
      } else {
        starters = first(of: kind, in: context).union(additionalStarters[slot].map { Set($0.keys) } ?? [])
      }
    case .nodeChoices(let choices, _):
      let selected = site.selectedChoices[slot].map { name in choices.filter { $0.identifier.text == name } } ?? choices
      starters = selected.reduce(into: Set<Starter>()) {
        $0.formUnion(self.starters(of: $1, owner: owner, in: context, at: site))
      }
    case .collection(let kind, _, _, _, _):
      if holdersWithRestrictions.contains(slot), let elementChoices = nodes[kind]?.collectionNode?.elementChoices {
        // Elements with restrictions of their own in this slot.
        starters = elementChoices.reduce(into: Set<Starter>()) {
          $0.formUnion(startersOfNode($1, heldBy: slot, in: context))
        }
      } else {
        starters = first(of: kind, in: context)
      }
    case .token(let choices, _, _):
      starters = Set(
        choices.map { choice -> Starter in
          switch choice {
          case .keyword(let keyword):
            return .keyword(keyword.spec.name)
          case .token(.identifier):
            return .identifier(owner: owner, child: child.identifier.text)
          case .token(let token):
            return .token(token.spec.text ?? "\(token)")
          }
        }
      )
    }
    return restricted(starters, in: slot, in: context, at: site)
  }

  /// The starters of a node of `kind` held by `slot`. A base kind isn't
  /// restricted by the slot holding it.
  private func startersOfNode(_ kind: SyntaxNodeKind, heldBy slot: SlotName, in context: Context) -> Set<Starter> {
    guard let layout = nodes[kind]?.layoutNode else {
      return first(of: kind, in: context)
    }
    let site = Site(heldBy: slot, conditions: [])
    return startersOfSequence(layout.nonUnexpectedChildren, owner: kind, in: context, at: site).0
  }

  /// `starters` of a slot with the restrictions at a site: those for the slot
  /// holding the node if it has its own, and otherwise those for any slot.
  private func restricted(
    _ starters: Set<Starter>,
    in slot: SlotName,
    in context: Context,
    at site: Site
  ) -> Set<Starter> {
    guard site.appliesRestrictions, let rules = starterRules[slot] else {
      return starters
    }
    let specific = rules.filter { $0.heldBy != nil && $0.heldBy == site.heldBy }
    let applicable = (specific.isEmpty ? rules.filter { $0.heldBy == nil } : specific).filter { rule in
      (rule.condition.map { site.conditions.contains($0) } ?? true) && (rule.context.map { $0 == context } ?? true)
    }
    var result = starters
    for rule in applicable {
      switch rule.restriction {
      case .excluding(let excluded):
        result.subtract(excluded)
      case .only(let allowed):
        result.formIntersection(allowed)
      }
    }
    return result
  }

  public func isNullable(_ child: Child, in context: Context) -> Bool {
    switch child.kind {
    case .node(let kind):
      return tables[context]!.nullable.contains(kind)
    case .nodeChoices(let choices, _):
      return choices.contains { isNullable($0, in: context) }
    case .collection(_, _, let defaultsToEmpty, _, _):
      // A collection that defaults to empty, e.g. attributes or modifiers, can
      // be absent.
      return defaultsToEmpty
    case .token:
      return false
    }
  }

  // MARK: Wrappers

  /// A node kind that can wrap a node as its first child, with the starters of
  /// its slot after the wrapped node.
  public struct Wrapper {
    public let kind: SyntaxNodeKind
    public let starters: Set<Starter>
    /// The wrapper's children after the wrapped node. Empty for a sequence
    /// expression, which continues with an operator.
    public let children: [Child]
  }

  /// The wrappers of a node of `kind`: nodes of the same base kind whose first
  /// child accepts `kind`, so they can take the place of the node, except
  /// those that don't wrap it, given the conditions that hold on it.
  public func wrappers(
    of kind: SyntaxNodeKind,
    in context: Context,
    conditions: Set<Condition> = [],
    isAfterBlankLine: Bool = false
  ) -> [Wrapper] {
    guard let base = nodes[kind]?.base, base.isBase, base != .syntax else {
      return []
    }
    var result: [Wrapper] = []
    for (wrapperKind, node) in nodes where node.base == base && kindClasses[wrapperKind] != .foldedOnly {
      guard let children = node.layoutNode?.nonUnexpectedChildren, let firstChild = children.first,
        accepts(firstChild, kind: kind, base: base)
      else {
        continue
      }
      if let rule = wrapperRules[wrapperKind],
        !rule.only.contains(kind) || rule.unless.map({ conditions.contains($0) }) ?? false
      {
        continue
      }
      let rest = Array(children.dropFirst())
      var site = Site.anywhere
      site.isAfterBlankLine = isAfterBlankLine
      let (starters, _) = startersOfSequence(rest, owner: wrapperKind, in: context, at: site)
      if !starters.isEmpty {
        result.append(Wrapper(kind: wrapperKind, starters: starters, children: rest))
      }
    }
    if base == .expr {
      // A sequence expression continues an expression with an operator.
      let starters = sequenceContinuationKinds.reduce(into: Set<Starter>()) { $0.formUnion(first(of: $1, in: context)) }
      result.append(Wrapper(kind: .sequenceExpr, starters: starters, children: []))
    }
    return result.sorted { "\($0.kind)" < "\($1.kind)" }
  }

  private func accepts(_ child: Child, kind: SyntaxNodeKind, base: SyntaxNodeKind) -> Bool {
    switch child.kind {
    case .node(let childKind):
      return childKind == kind || childKind == base
    case .nodeChoices(let choices, _):
      return choices.contains { accepts($0, kind: kind, base: base) }
    default:
      return false
    }
  }
}
