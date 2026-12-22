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

// The grammar that completion queries: the layouts of the syntax nodes, FIRST
// and nullability per context, and the compiled annotations, generated from
// the grammar and the annotations in CodeGeneration (see
// `generated/CompletionGrammarTables.swift`). This file answers the queries of
// the walk on them; the fixed point and the validation of the annotations are
// done when generating.

@_spi(Compiler) @_spi(ExperimentalLanguageFeatures) @_spi(RawSyntax) import SwiftSyntax

/// Something that can start a node: a keyword, another token, or an
/// identifier in a specific slot, whose role decides what completion offers.
public enum CompletionStarter: Hashable, CustomStringConvertible, Sendable {
  case keyword(Keyword)
  /// A token by its spelling, e.g. `(`, or its kind if it has no fixed
  /// spelling, e.g. `binaryOperator`.
  case token(String)
  case identifier(CompletionGrammar.Slot)

  public var description: String {
    switch self {
    case .keyword(let keyword):
      return String(syntaxText: keyword.defaultText)
    case .token(let name):
      return name
    case .identifier(let slot):
      return "identifier[\(slot)]"
    }
  }
}

/// A context that changes which node kinds can start a node of their base
/// kind. Each context has its own FIRST table.
public enum CompletionContext: Int, CaseIterable, Sendable {
  case general
  case matchingPattern
}

/// A condition on a node in the tree, for annotations that depend on more than
/// a slot.
public enum CompletionCondition: CaseIterable, Sendable {
  case memberAccessWithoutBase
  case forWithCase
  case elseClause

  func holds(on node: Syntax) -> Bool {
    switch self {
    case .memberAccessWithoutBase:
      return node.as(MemberAccessExprSyntax.self).map { $0.base == nil } ?? false
    case .forWithCase:
      return node.as(ForStmtSyntax.self)?.caseKeyword != nil
    case .elseClause:
      return node.as(IfConfigClauseSyntax.self)?.poundKeyword.tokenKind == .poundElse
    }
  }
}

/// What an identifier does in its slot, which decides what completion offers
/// for it.
public enum IdentifierRole: Hashable, CustomStringConvertible, Sendable {
  case valueReference
  case memberReference
  case implicitMemberReference
  case keyPathMemberReference
  case typeReference
  case memberTypeReference
  case attributeName
  case macroReference
  case moduleReference
  case argumentLabel
  case trailingClosureLabel
  case statementLabelReference
  case precedenceGroupReference
  case parameterReference
  case platformName
  case word(Set<String>)
  case declarationName
  case none

  public var description: String {
    switch self {
    case .valueReference: return "value reference"
    case .memberReference: return "member reference"
    case .implicitMemberReference: return "implicit member reference"
    case .keyPathMemberReference: return "key path member reference"
    case .typeReference: return "type reference"
    case .memberTypeReference: return "member type reference"
    case .attributeName: return "attribute name"
    case .macroReference: return "macro reference"
    case .moduleReference: return "module reference"
    case .argumentLabel: return "argument label"
    case .trailingClosureLabel: return "trailing closure label"
    case .statementLabelReference: return "statement label reference"
    case .precedenceGroupReference: return "precedence group reference"
    case .parameterReference: return "parameter reference"
    case .platformName: return "platform name"
    case .word(let words): return "word (\(words.sorted().joined(separator: ", ")))"
    case .declarationName: return "declaration name"
    case .none: return "none"
    }
  }
}

public final class CompletionGrammar: Sendable {
  /// A node kind of the grammar, including the base kinds, e.g. expressions.
  public struct Kind: Hashable, Sendable {
    let index: Int
    init(_ index: Int) { self.index = index }
  }

  /// A child of a node kind, by name.
  public struct Slot: Hashable, CustomStringConvertible, Sendable {
    public let kind: Kind
    public let child: String
    init(_ kind: Kind, _ child: String) {
      self.kind = kind
      self.child = child
    }

    public var description: String { "\(CompletionGrammar.shared.name(of: kind)).\(child)" }
  }

  indirect enum ChildKind: Sendable {
    case node(Kind)
    case choices([Child])
    case collection(Kind, defaultsToEmpty: Bool)
    /// A token, with the starter set of its choices and, if it has a single
    /// choice, the name of that token kind, e.g. "leftParen".
    case token(set: Int, single: String?)
    case unexpected
  }

  struct Child: Sendable {
    let name: String
    let kind: ChildKind
    let isOptional: Bool
    let isExperimental: Bool

    init(_ name: String, _ kind: ChildKind, optional: Bool = false, experimental: Bool = false) {
      self.name = name
      self.kind = kind
      self.isOptional = optional
      self.isExperimental = experimental
    }

    var isUnexpected: Bool {
      if case .unexpected = kind { return true }
      return false
    }
  }

  struct KindInfo: Sendable {
    let name: String
    let syntaxKind: SyntaxKind?
    let base: Kind?
    let isBase: Bool
    let layout: [Child]?
    let elements: [Kind]?
  }

  struct StarterRule: Sendable {
    let slot: Slot
    let heldBy: Slot?
    let excluding: Bool
    let set: Int
    let condition: CompletionCondition?
    let context: CompletionContext?
  }

  struct RoleRule: Sendable {
    let slot: Slot
    let heldBy: Slot?
    let role: IdentifierRole
    let condition: CompletionCondition?
  }

  public static let shared = CompletionGrammar()

  let kinds: [KindInfo]
  private let starterSets: [Set<CompletionStarter>]
  private let first: [[Int]]
  private let nullable: [Set<Kind>]
  private let kindsBySyntaxKind: [SyntaxKind: Kind]
  private let starterRules: [Slot: [StarterRule]]
  private let holdersWithRestrictions: Set<Slot>
  private let roleRules: [Slot: [RoleRule]]
  private let additionalStarters: [Slot: Set<CompletionStarter>]
  private let elementStarterRestrictions: [Kind: (first: Int, later: Int)]
  private let prerequisites: [String: String]
  private let nonEmptyKinds: Set<Kind>
  private let noTriviaWrappers: Set<Kind>
  private let noNewlineStarters: [Kind: Int]
  private let notAfterBlankLineSlots: Set<Slot>
  private let lineStartStarters: Set<CompletionStarter>
  private let newlineSeparatedKinds: Set<Kind>
  private let contextSlots: [(context: CompletionContext, slot: Slot, condition: CompletionCondition?)]
  private let contextBoundaries: Set<Kind>
  let choiceRules: [(slot: Slot, enclosing: Kind, choices: [Kind: String])]
  private let readings: [Kind: [(kind: Kind, after: String)]]
  private let wrapperRules: [Kind: (only: Set<Kind>, unless: CompletionCondition?)]
  private let foldedOnlyKinds: Set<Kind>
  let sequenceContinuationKinds: [Kind]
  let missingKinds: Set<Kind>
  private let delimiters: [String: String]

  private init() {
    kinds = Self.generatedKinds
    let starterSets = Self.generatedStarterSets.map { Set($0.map { Self.generatedStarters[$0] }) }
    self.starterSets = starterSets
    first = Self.generatedFirst
    nullable = Self.generatedNullable.map { Set($0.map(Kind.init)) }
    var kindsBySyntaxKind: [SyntaxKind: Kind] = [:]
    for (index, info) in kinds.enumerated() {
      if let syntaxKind = info.syntaxKind {
        kindsBySyntaxKind[syntaxKind] = Kind(index)
      }
    }
    self.kindsBySyntaxKind = kindsBySyntaxKind
    starterRules = Dictionary(grouping: Self.generatedStarterRules, by: \.slot)
    holdersWithRestrictions = Set(Self.generatedStarterRules.compactMap(\.heldBy))
    roleRules = Dictionary(grouping: Self.generatedRoleRules, by: \.slot)
    additionalStarters = Dictionary(
      uniqueKeysWithValues: Self.generatedAdditionalStarters.map { ($0.0, starterSets[$0.1]) }
    )
    elementStarterRestrictions = Dictionary(
      uniqueKeysWithValues: Self.generatedElementStarters.map { ($0.0, (first: $0.1, later: $0.2)) }
    )
    prerequisites = Dictionary(uniqueKeysWithValues: Self.generatedPrerequisites)
    nonEmptyKinds = Set(Self.generatedNonEmptyKinds)
    noTriviaWrappers = Set(Self.generatedNoTriviaWrappers)
    noNewlineStarters = Dictionary(uniqueKeysWithValues: Self.generatedNoNewlineStarters)
    notAfterBlankLineSlots = Set(Self.generatedNotAfterBlankLineSlots)
    lineStartStarters = starterSets[Self.generatedLineStartStarters]
    newlineSeparatedKinds = Set(Self.generatedNewlineSeparatedKinds)
    contextSlots = Self.generatedContextSlots.map { (context: $0.0, slot: $0.1, condition: $0.2) }
    contextBoundaries = Set(Self.generatedContextBoundaries)
    choiceRules = Self.generatedChoiceRules.map {
      (slot: $0.0, enclosing: $0.1, choices: Dictionary(uniqueKeysWithValues: $0.2))
    }
    readings = Dictionary(grouping: Self.generatedReadings, by: \.0).mapValues { $0.map { (kind: $0.1, after: $0.2) } }
    wrapperRules = Dictionary(
      uniqueKeysWithValues: Self.generatedWrapperRules.map { ($0.0, (only: Set($0.1), unless: $0.2)) }
    )
    foldedOnlyKinds = Set(Self.generatedFoldedOnlyKinds)
    sequenceContinuationKinds = Self.generatedSequenceContinuationKinds
    missingKinds = Set(Self.generatedMissingKinds)
    delimiters = Dictionary(uniqueKeysWithValues: Self.generatedDelimiters)
  }

  // MARK: Kinds

  func kind(of syntaxKind: SyntaxKind) -> Kind? {
    kindsBySyntaxKind[syntaxKind]
  }

  public func name(of kind: Kind) -> String {
    kinds[kind.index].name
  }

  func info(_ kind: Kind) -> KindInfo {
    kinds[kind.index]
  }

  func layout(of kind: Kind) -> [Child]? {
    kinds[kind.index].layout
  }

  func isCollection(_ kind: Kind) -> Bool {
    kinds[kind.index].elements != nil
  }

  func base(of kind: Kind) -> Kind? {
    kinds[kind.index].base
  }

  // MARK: Queries

  func first(of kind: Kind, in context: CompletionContext) -> Set<CompletionStarter> {
    starterSets[first[context.rawValue][kind.index]]
  }

  /// The starters of an element of a collection at the position.
  func elementStarters(of kind: Kind, at position: ElementPosition, in context: CompletionContext) -> Set<
    CompletionStarter
  > {
    guard let elements = kinds[kind.index].elements else {
      return []
    }
    let starters = elements.reduce(into: Set<CompletionStarter>()) { $0.formUnion(first(of: $1, in: context)) }
    guard let restriction = elementStarterRestrictions[kind] else {
      return starters
    }
    return starters.intersection(starterSets[position == .first ? restriction.first : restriction.later])
  }

  func isNonEmpty(_ kind: Kind) -> Bool { nonEmptyKinds.contains(kind) }
  func requiresNoTriviaBefore(wrapper kind: Kind) -> Bool { noTriviaWrappers.contains(kind) }
  func requiresLineStart(_ starter: CompletionStarter) -> Bool { lineStartStarters.contains(starter) }
  func isNewlineSeparated(_ kind: Kind) -> Bool { newlineSeparatedKinds.contains(kind) }
  func isContextBoundary(_ kind: Kind) -> Bool { contextBoundaries.contains(kind) }

  func startersRequiringNoNewline(wrapper kind: Kind) -> Set<CompletionStarter> {
    noNewlineStarters[kind].map { starterSets[$0] } ?? []
  }

  func context(startedBy slot: Slot, conditions: Set<CompletionCondition>) -> CompletionContext? {
    contextSlots.first { $0.slot == slot && ($0.condition.map { conditions.contains($0) } ?? true) }?.context
  }

  func readings(of kind: Kind) -> [(kind: Kind, children: [Child])] {
    readings[kind, default: []].compactMap { reading in
      guard let children = layout(of: reading.kind)?.filter({ !$0.isUnexpected }),
        let index = children.firstIndex(where: { $0.name == reading.after })
      else {
        return nil
      }
      return (reading.kind, Array(children[(index + 1)...]))
    }
  }

  /// The role of an identifier starter at a site: the role for the slot
  /// holding the node if it has its own, and otherwise the one for any slot.
  func role(of starter: CompletionStarter, at site: Site?) -> IdentifierRole? {
    guard case .identifier(let slot) = starter, let rules = roleRules[slot] else {
      return nil
    }
    let specific = rules.filter { $0.heldBy != nil && $0.heldBy == site?.heldBy }
    let applicable = specific.isEmpty ? rules.filter { $0.heldBy == nil } : specific
    return applicable.first { rule in rule.condition.map { site?.conditions.contains($0) ?? false } ?? false }?.role
      ?? applicable.first { $0.condition == nil }?.role
  }

  // MARK: Starters of slots

  /// The starters of a sequence of children of `owner`, and whether all of them
  /// can be absent.
  func startersOfSequence(
    _ children: [Child],
    owner: Kind,
    in context: CompletionContext,
    at site: Site
  ) -> (Set<CompletionStarter>, Bool) {
    var result = Set<CompletionStarter>()
    var index = 0
    while index < children.count {
      let child = children[index]
      if child.isExperimental || child.isUnexpected {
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
      if let prerequisite = prerequisites[child.name], children[..<index].contains(where: { $0.name == prerequisite }) {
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

  private func singleToken(of child: Child) -> String? {
    if case .token(_, let single) = child.kind {
      return single
    }
    return nil
  }

  /// The starters of a child of `owner`, where `owner` is at `site`.
  func starters(
    of child: Child,
    owner: Kind,
    in context: CompletionContext,
    at site: Site
  ) -> Set<CompletionStarter> {
    let slot = Slot(owner, child.name)
    if site.isAfterBlankLine && notAfterBlankLineSlots.contains(slot) {
      return []
    }
    let starters: Set<CompletionStarter>
    switch child.kind {
    case .node(let kind):
      if holdersWithRestrictions.contains(slot) {
        starters = startersOfNode(kind, heldBy: slot, in: context)
      } else {
        starters = first(of: kind, in: context).union(additionalStarters[slot] ?? [])
      }
    case .choices(let choices):
      let selected = site.selectedChoices[slot].map { name in choices.filter { $0.name == name } } ?? choices
      starters = selected.reduce(into: Set<CompletionStarter>()) {
        $0.formUnion(self.starters(of: $1, owner: owner, in: context, at: site))
      }
    case .collection(let kind, _):
      if holdersWithRestrictions.contains(slot), let elements = kinds[kind.index].elements {
        starters = elements.reduce(into: Set<CompletionStarter>()) {
          $0.formUnion(startersOfNode($1, heldBy: slot, in: context))
        }
      } else {
        starters = first(of: kind, in: context)
      }
    case .token(let set, _):
      starters = starterSets[set]
    case .unexpected:
      starters = []
    }
    return restricted(starters, in: slot, in: context, at: site)
  }

  private func startersOfNode(_ kind: Kind, heldBy slot: Slot, in context: CompletionContext) -> Set<
    CompletionStarter
  > {
    guard let layout = layout(of: kind) else {
      return first(of: kind, in: context)
    }
    return startersOfSequence(layout, owner: kind, in: context, at: Site(heldBy: slot, conditions: [])).0
  }

  private func restricted(
    _ starters: Set<CompletionStarter>,
    in slot: Slot,
    in context: CompletionContext,
    at site: Site
  ) -> Set<CompletionStarter> {
    guard site.appliesRestrictions, let rules = starterRules[slot] else {
      return starters
    }
    let specific = rules.filter { $0.heldBy != nil && $0.heldBy == site.heldBy }
    let applicable = (specific.isEmpty ? rules.filter { $0.heldBy == nil } : specific).filter { rule in
      (rule.condition.map { site.conditions.contains($0) } ?? true) && (rule.context.map { $0 == context } ?? true)
    }
    var result = starters
    for rule in applicable {
      if rule.excluding {
        result.subtract(starterSets[rule.set])
      } else {
        result.formIntersection(starterSets[rule.set])
      }
    }
    return result
  }

  func isNullable(_ child: Child, in context: CompletionContext) -> Bool {
    switch child.kind {
    case .node(let kind):
      return nullable[context.rawValue].contains(kind)
    case .choices(let choices):
      return choices.contains { isNullable($0, in: context) }
    case .collection(_, let defaultsToEmpty):
      return defaultsToEmpty
    case .token, .unexpected:
      return false
    }
  }

  // MARK: Wrappers

  /// A node kind that can wrap a node as its first child, with the starters of
  /// its slot after the wrapped node.
  struct Wrapper {
    let kind: Kind
    let starters: Set<CompletionStarter>
    /// The wrapper's children after the wrapped node. Empty for a sequence
    /// expression, which continues with an operator.
    let children: [Child]
  }

  /// The wrappers of a node of `kind`: nodes of the same base kind whose first
  /// child accepts `kind`, except those that don't wrap it, given the
  /// conditions that hold on it.
  func wrappers(
    of kind: Kind,
    in context: CompletionContext,
    conditions: Set<CompletionCondition>,
    isAfterBlankLine: Bool
  ) -> [Wrapper] {
    guard let base = base(of: kind), info(base).isBase, info(base).name != "Syntax" else {
      return []
    }
    var result: [Wrapper] = []
    for (index, node) in kinds.enumerated() where node.base == base && !foldedOnlyKinds.contains(Kind(index)) {
      let wrapperKind = Kind(index)
      guard let children = node.layout?.filter({ !$0.isUnexpected }), let firstChild = children.first,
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
    if info(base).name == "ExprSyntax" {
      // A sequence expression continues an expression with an operator.
      let starters = sequenceContinuationKinds.reduce(into: Set<CompletionStarter>()) {
        $0.formUnion(first(of: $1, in: context))
      }
      if let sequence = self.kind(of: .sequenceExpr) {
        result.append(Wrapper(kind: sequence, starters: starters, children: []))
      }
    }
    return result.sorted { name(of: $0.kind) < name(of: $1.kind) }
  }

  private func accepts(_ child: Child, kind: Kind, base: Kind) -> Bool {
    switch child.kind {
    case .node(let childKind):
      return childKind == kind || childKind == base
    case .choices(let choices):
      return choices.contains { accepts($0, kind: kind, base: base) }
    default:
      return false
    }
  }
}

/// Where the starters of a slot are asked for: the slot holding the node with
/// the slot, and the conditions that hold on the node and the node holding it.
struct Site {
  let heldBy: CompletionGrammar.Slot?
  let conditions: Set<CompletionCondition>
  /// The choices of slots with node choices that the node's enclosing nodes
  /// decide.
  var selectedChoices: [CompletionGrammar.Slot: String] = [:]
  /// Whether the restrictions of starters apply.
  var appliesRestrictions = true
  /// Whether a blank line is between the node and the position.
  var isAfterBlankLine = false

  /// A node not held by a slot with annotations of its own.
  static let anywhere = Site(heldBy: nil, conditions: [])
}

/// The position of an element in a collection.
enum ElementPosition {
  case first
  case later
}
