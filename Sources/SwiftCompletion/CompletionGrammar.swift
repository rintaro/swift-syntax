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

// The grammar that completion derives what can be written at a position from:
// the grammar of the syntax nodes (`generated/GrammarLayouts.swift`), which
// accepts more than the parser, narrowed by the annotations (`Annotations/`)
// where they are attached. FIRST and nullability per context are computed when
// the grammar is created, with the annotations applied while deriving them.

@_spi(Compiler) @_spi(ExperimentalLanguageFeatures) @_spi(RawSyntax) import SwiftSyntax

// MARK: The grammar

/// A base kind of syntax nodes, which `SyntaxKind` has no case for.
@_spi(Experimental) public enum GrammarBase: Hashable, Sendable {
  case decl
  case expr
  case pattern
  case stmt
  case type
  case syntax
  case syntaxCollection

  var name: String {
    switch self {
    case .decl: return "DeclSyntax"
    case .expr: return "ExprSyntax"
    case .pattern: return "PatternSyntax"
    case .stmt: return "StmtSyntax"
    case .type: return "TypeSyntax"
    case .syntax: return "Syntax"
    case .syntaxCollection: return "SyntaxCollection"
    }
  }
}

/// A node kind a slot accepts: a node kind, or any node of a base kind.
@_spi(Experimental) public enum GrammarNodeKind: Hashable, Sendable, CustomStringConvertible {
  case kind(SyntaxKind)
  case base(GrammarBase)

  public var description: String {
    switch self {
    case .kind(let kind): return "\(kind.syntaxNodeType)"
    case .base(let base): return base.name
    }
  }
}

/// A token choice of a slot.
@_spi(RawSyntax)
@_spi(Experimental) public enum GrammarToken: Hashable, Sendable {
  case keyword(Keyword)
  case token(RawTokenKind)
}

/// What a slot accepts.
indirect enum GrammarChildKind: Sendable {
  case node(GrammarNodeKind)
  case choices([GrammarChildKind])
  case collection(SyntaxKind, defaultsToEmpty: Bool)
  case token([GrammarToken])
  case unexpected

  /// The node kind of a choice, which annotations identify it by.
  var choiceKind: GrammarNodeKind? {
    switch self {
    case .node(let kind): return kind
    case .collection(let kind, _): return .kind(kind)
    default: return nil
    }
  }
}

/// A slot of a layout node.
struct GrammarSlot: Sendable {
  /// The slot, or `nil` for unexpected nodes.
  let property: AnySyntaxProperty?
  let kind: GrammarChildKind
  let isOptional: Bool
  let isExperimental: Bool

  init(_ property: AnySyntaxProperty?, _ kind: GrammarChildKind, optional: Bool = false, experimental: Bool = false) {
    self.property = property
    self.kind = kind
    self.isOptional = optional
    self.isExperimental = experimental
  }

  /// Unexpected nodes, which are absent unless the parser recovers.
  static let unexpected = GrammarSlot(nil, .unexpected, optional: true)

  var isUnexpected: Bool {
    if case .unexpected = kind { return true }
    return false
  }
}

/// Something that can start a node: a keyword, another token, or an
/// identifier in a specific slot, whose role decides what completion offers.
@_spi(RawSyntax)
@_spi(Experimental) public enum CompletionStarter: Hashable, Sendable, CustomStringConvertible {
  case keyword(Keyword)
  case token(RawTokenKind)
  case identifier(AnySyntaxProperty)

  public var description: String {
    switch self {
    case .keyword(let keyword):
      return String(syntaxText: keyword.defaultText)
    case .token(let kind):
      return kind.defaultText.map { String(syntaxText: $0) } ?? "\(kind)"
    case .identifier(let property):
      return "identifier[\(CompletionGrammar.shared.describe(property))]"
    }
  }
}

/// A context that changes which node kinds can start a node of their base
/// kind. Each context has its own FIRST table.
@_spi(Experimental) public enum CompletionContext: Int, CaseIterable, Sendable {
  /// Anywhere not in a more specific context.
  case general
  /// A matching pattern, e.g. after 'case'.
  case matchingPattern
  /// The statements of a local scope: of a function, closure or accessor
  /// body, a 'switch' case and the like, rather than of the file.
  case localStatements
  /// The statements of the body of a coroutine accessor, e.g. '_modify',
  /// which can 'yield'.
  case coroutineAccessorStatements
}

/// A condition on a node in the tree, for annotations that depend on more than
/// a slot. For the starters of a slot, it's checked on the node with the slot
/// and on the node holding it.
@_spi(Experimental) public enum CompletionCondition: CaseIterable, Sendable {
  /// A member access without a base, e.g. '.foo'.
  case memberAccessWithoutBase
  /// A 'for' statement with 'case'.
  case forWithCase
  /// A conditional compilation clause with '#else'.
  case elseClause
  /// A type expression after 'as' or 'is' in a sequence expression, where
  /// the parser parses a type, not an expression.
  case typeOperand
  /// A call whose trailing closure has no argument list before it, e.g.
  /// 'foo {}'.
  case bareTrailingClosureCall
  /// An expression that is a statement, e.g. an 'if' at the start of a
  /// statement.
  case expressionStatement
  /// A pattern binding with an initializer, e.g. 'let x = 1'.
  case bindingWithInitializer
  /// The first condition of a condition list, e.g. right after 'if'.
  case firstConditionElement
  /// A member or code block item whose declaration isn't written yet after
  /// its attributes or modifiers, e.g. after '@objc' or 'public'.
  case missingDeclarationAfterAttributesOrModifiers
  /// A member or code block item whose declaration isn't written yet after
  /// its modifiers, e.g. after 'public'.
  case missingDeclarationAfterModifiers
  /// The module of a scoped import, the first path component of an import
  /// with a kind, e.g. 'Foo' in 'import func Foo::bar'.
  case scopedImportModule
  /// The declaration of a scoped import, the path component after '::',
  /// e.g. '==' in 'import func Swift::=='.
  case scopedImportDeclaration
  /// A path component after the first in an import with a kind, which
  /// names a declaration of the module, e.g. 'bar' in 'import func Foo.bar'.
  case importedDeclaration
  /// The body of a coroutine accessor: '_read', '_modify', 'read', 'modify'
  /// or a 'yielding' one.
  case coroutineAccessorBody

  func holds(on node: Syntax) -> Bool {
    switch self {
    case .memberAccessWithoutBase:
      // A member access at the start of a clause of a postfix '#if' has the
      // base of the postfix '#if'.
      return node.as(MemberAccessExprSyntax.self).map { $0.base == nil && postfixIfConfigBase(of: node) == nil }
        ?? false
    case .forWithCase:
      return node.as(ForStmtSyntax.self)?.caseKeyword != nil
    case .elseClause:
      return node.as(IfConfigClauseSyntax.self)?.poundKeyword.tokenKind == .poundElse
    case .typeOperand:
      guard node.kind == .typeExpr, let list = node.parent, list.kind == .exprList else {
        return false
      }
      let elements = Array(list.children(viewMode: .sourceAccurate))
      guard let index = elements.firstIndex(where: { $0.id == node.id }), index > 0 else {
        return false
      }
      return [.unresolvedAsExpr, .unresolvedIsExpr].contains(elements[index - 1].kind)
    case .bareTrailingClosureCall:
      guard let call = node.as(FunctionCallExprSyntax.self) else {
        return false
      }
      return call.leftParen == nil && call.trailingClosure != nil
    case .expressionStatement:
      return node.parent?.kind == .expressionStmt
    case .bindingWithInitializer:
      return node.as(PatternBindingSyntax.self)?.initializer != nil
    case .missingDeclarationAfterAttributesOrModifiers:
      return missingDeclaration(of: node).map { !$0.attributes.isEmpty || !$0.modifiers.isEmpty } ?? false
    case .missingDeclarationAfterModifiers:
      return missingDeclaration(of: node).map { !$0.modifiers.isEmpty } ?? false
    case .firstConditionElement:
      guard node.kind == .conditionElement, let list = node.parent else {
        return false
      }
      return list.children(viewMode: .all).first?.id == node.id
    case .scopedImportModule:
      guard node.kind == .importPathComponent, let list = node.parent,
        list.children(viewMode: .sourceAccurate).first?.id == node.id,
        let importDecl = list.parent?.as(ImportDeclSyntax.self)
      else {
        return false
      }
      return importDecl.importKindSpecifier != nil
    case .scopedImportDeclaration:
      guard let component = node.as(ImportPathComponentSyntax.self), let list = node.parent else {
        return false
      }
      let components = Array(list.children(viewMode: .sourceAccurate))
      guard let index = components.firstIndex(where: { $0.id == component.id }), index > 0 else {
        return false
      }
      return components[index - 1].as(ImportPathComponentSyntax.self)?.trailingPeriod?.tokenKind == .colonColon
    case .importedDeclaration:
      guard node.kind == .importPathComponent, let list = node.parent,
        list.children(viewMode: .sourceAccurate).first?.id != node.id,
        let importDecl = list.parent?.as(ImportDeclSyntax.self)
      else {
        return false
      }
      return importDecl.importKindSpecifier != nil
    case .coroutineAccessorBody:
      guard node.kind == .codeBlock, let accessor = node.parent?.as(AccessorDeclSyntax.self) else {
        return false
      }
      let coroutines: Set<TokenKind> = [.keyword(._read), .keyword(._modify), .keyword(.read), .keyword(.modify)]
      return coroutines.contains(accessor.accessorSpecifier.tokenKind)
        || accessor.modifiers.contains { $0.name.tokenKind == .keyword(.yielding) }
    }
  }
}

/// The declaration not written yet of a member or code block item.
private func missingDeclaration(of node: Syntax) -> MissingDeclSyntax? {
  let decl = node.as(MemberBlockItemSyntax.self)?.decl ?? node.as(CodeBlockItemSyntax.self)?.item.as(DeclSyntax.self)
  return decl?.as(MissingDeclSyntax.self)
}

/// The base of a postfix '#if' whose clause starts with `node`, e.g. 'foo'
/// for '.bar' in 'foo⏎#if X⏎.bar⏎#endif': the clause continues the base, so
/// a member access without a base at its start is a member of it. `node` is
/// the clause itself, its elements, or a node starting them.
func postfixIfConfigBase(of node: Syntax) -> ExprSyntax? {
  var current = node
  while current.kind != .ifConfigClause {
    guard let parent = current.parent,
      parent.firstToken(viewMode: .sourceAccurate)?.id == current.firstToken(viewMode: .sourceAccurate)?.id
        || parent.kind == .ifConfigClause
    else {
      return nil
    }
    // Only the elements of a clause, not its condition.
    if parent.kind == .ifConfigClause, current.keyPathInParent != \IfConfigClauseSyntax.elements {
      return nil
    }
    current = parent
  }
  // A clause, in the clauses of a '#if', which is the config of a postfix
  // '#if'. A postfix '#if' without a base starts a clause of an outer one,
  // e.g. in its '#else', and continues its base.
  guard let postfix = current.parent?.parent?.parent?.as(PostfixIfConfigExprSyntax.self) else {
    return nil
  }
  return postfix.base ?? postfixIfConfigBase(of: Syntax(postfix))
}

/// Where the starters of a slot are asked for: the slot holding the node with
/// the slot, and the conditions that hold on the node and the node holding it.
struct Site {
  let heldBy: AnySyntaxProperty?
  let conditions: Set<CompletionCondition>
  /// The choices of slots with node choices that the node's enclosing nodes
  /// decide.
  var selectedChoices: [AnySyntaxProperty: GrammarNodeKind] = [:]
  /// Whether the restrictions of starters apply.
  var appliesRestrictions = true
  /// Whether a blank line is between the node and the position.
  var isAfterBlankLine = false
  /// Whether a newline is between the node and the position.
  var isAfterNewline = false

  /// A node not held by a slot with annotations of its own.
  static let anywhere = Site(heldBy: nil, conditions: [])
}

/// The position of an element in a collection.
enum ElementPosition {
  case first
  case later
}

// MARK: CompletionGrammar

@_spi(Experimental) public final class CompletionGrammar: @unchecked Sendable {
  public static let shared = CompletionGrammar()
  /// The grammar without the policy annotations, of what the parser takes.
  public static let withoutPolicy = CompletionGrammar(appliesPolicy: false)

  /// The annotations, compiled.
  let rules: CompiledAnnotations
  private let layouts: [SyntaxKind: [GrammarSlot]]
  private let elements: [SyntaxKind: [GrammarNodeKind]]
  private let bases: [SyntaxKind: GrammarBase]
  /// The kind and layout index of each slot, for describing it.
  private let slotPositions: [AnySyntaxProperty: (kind: SyntaxKind, index: Int)]
  /// The kinds of the grammar, in a stable order.
  let kinds: [SyntaxKind]

  private struct Table {
    var concreteKinds: [GrammarBase: [SyntaxKind]] = [:]
    var first: [GrammarNodeKind: Set<CompletionStarter>] = [:]
    var nullable: Set<SyntaxKind> = []
  }
  private var tables: [CompletionContext: Table] = [:]

  init(annotations: [Annotation] = allAnnotations, appliesPolicy: Bool = true) {
    let annotations = annotations.flattened(appliesPolicy: appliesPolicy)
    kinds = Self.generatedKinds
    var layouts: [SyntaxKind: [GrammarSlot]] = [:]
    var elements: [SyntaxKind: [GrammarNodeKind]] = [:]
    var bases: [SyntaxKind: GrammarBase] = [:]
    var slotPositions: [AnySyntaxProperty: (kind: SyntaxKind, index: Int)] = [:]
    for kind in kinds {
      if let layout = Self.generatedLayout(of: kind) {
        layouts[kind] = layout
        for (index, slot) in layout.enumerated() {
          if let property = slot.property {
            slotPositions[property] = (kind, index)
          }
        }
      }
      elements[kind] = Self.generatedElements(of: kind)
      bases[kind] = Self.generatedBase(of: kind)
    }
    self.layouts = layouts
    self.elements = elements
    self.bases = bases
    self.slotPositions = slotPositions
    self.rules = CompiledAnnotations(annotations)
    computeTables()
  }

  // MARK: Kinds and slots

  /// Whether the kind is a node kind of the grammar.
  func contains(_ kind: SyntaxKind) -> Bool {
    layouts[kind] != nil || elements[kind] != nil
  }

  func layout(of kind: SyntaxKind) -> [GrammarSlot]? {
    layouts[kind]
  }

  func elements(of kind: SyntaxKind) -> [GrammarNodeKind]? {
    elements[kind]
  }

  func isCollection(_ kind: SyntaxKind) -> Bool {
    elements[kind] != nil
  }

  func base(of kind: SyntaxKind) -> GrammarBase? {
    bases[kind]
  }

  /// A description of a slot, by its node kind and its position in the
  /// layout, e.g. `MemberAccessExprSyntax[5]`.
  public func describe(_ property: AnySyntaxProperty) -> String {
    guard let position = slotPositions[property] else {
      return "\(property)"
    }
    return "\(position.kind.syntaxNodeType)[\(position.index)]"
  }

  /// The kind and the layout index of a slot.
  func position(of property: AnySyntaxProperty) -> (kind: SyntaxKind, index: Int)? {
    slotPositions[property]
  }

  // MARK: FIRST

  func first(of kind: GrammarNodeKind, in context: CompletionContext) -> Set<CompletionStarter> {
    tables[context]!.first[kind, default: []]
  }

  func first(of kind: SyntaxKind, in context: CompletionContext) -> Set<CompletionStarter> {
    first(of: .kind(kind), in: context)
  }

  func concreteKinds(of base: GrammarBase, in context: CompletionContext) -> [SyntaxKind] {
    tables[context]!.concreteKinds[base, default: []]
  }

  /// Compute FIRST and nullability in every context, as one fixed point: a
  /// slot starting a context takes FIRST of its node from that context's
  /// table, e.g. the pattern of a catch item from the matching pattern table,
  /// while computing the general one.
  private func computeTables() {
    for context in CompletionContext.allCases {
      var table = Table()
      for kind in kinds {
        if let base = bases[kind], startsBase(kind, in: context) {
          table.concreteKinds[base, default: []].append(kind)
        }
      }
      tables[context] = table
    }
    var changed = true
    while changed {
      changed = false
      for context in CompletionContext.allCases where updateTable(in: context) {
        changed = true
      }
    }
  }

  /// One iteration of the fixed point in a context, and whether it changed
  /// the table.
  private func updateTable(in context: CompletionContext) -> Bool {
    var changed = false
    for kind in kinds {
      let (newFirst, newNullable) = computeFirst(of: kind, in: context)
      if newFirst != tables[context]!.first[.kind(kind), default: []] {
        tables[context]!.first[.kind(kind)] = newFirst
        changed = true
      }
      if newNullable, !tables[context]!.nullable.contains(kind) {
        tables[context]!.nullable.insert(kind)
        changed = true
      }
    }
    for (base, kinds) in tables[context]!.concreteKinds {
      let newFirst = kinds.reduce(into: Set<CompletionStarter>()) { $0.formUnion(first(of: $1, in: context)) }
      if newFirst != tables[context]!.first[.base(base), default: []] {
        tables[context]!.first[.base(base)] = newFirst
        changed = true
      }
    }
    return changed
  }

  /// Whether nodes of the kind start a node of their base kind in the context.
  private func startsBase(_ kind: SyntaxKind, in context: CompletionContext) -> Bool {
    // Underscored kinds are internal to a specific construct, e.g. the
    // version of 'canImport'.
    if "\(kind)".hasPrefix("_") {
      return false
    }
    switch rules.kindClasses[kind] {
    case nil:
      return true
    case .onlyIn(let only):
      return only == context
    case .foldedOnly, .sequenceOnly, .recoveryOnly, .contextOnly, .wrapperOnly:
      return false
    }
  }

  private func computeFirst(of kind: SyntaxKind, in context: CompletionContext) -> (Set<CompletionStarter>, Bool) {
    if isCollection(kind) {
      // Whether the collection can be empty depends on the slot that holds it
      // (see `isNullable`).
      return (elementStarters(of: kind, at: .first, in: context), false)
    }
    guard let layout = layouts[kind] else {
      return ([], false)
    }
    return startersOfSequence(layout, owner: kind, in: context, at: .anywhere)
  }

  // MARK: Starters of slots

  /// The starters of an element of a collection at the position.
  func elementStarters(
    of kind: SyntaxKind,
    at position: ElementPosition,
    in context: CompletionContext
  ) -> Set<CompletionStarter> {
    guard let elements = elements[kind] else {
      return []
    }
    let starters = elements.reduce(into: Set<CompletionStarter>()) { $0.formUnion(first(of: $1, in: context)) }
    guard let restriction = rules.elementStarters[kind] else {
      return starters
    }
    return starters.intersection(position == .first ? restriction.first : restriction.later)
  }

  /// The starters of a sequence of slots of `owner`, and whether all of them
  /// can be absent.
  func startersOfSequence(
    _ slots: [GrammarSlot],
    owner: SyntaxKind,
    in context: CompletionContext,
    at site: Site
  ) -> (Set<CompletionStarter>, Bool) {
    var result = Set<CompletionStarter>()
    var index = 0
    while index < slots.count {
      let slot = slots[index]
      if slot.isExperimental || slot.isUnexpected {
        index += 1
        continue
      }
      // An optional opening delimiter: the slots up to its closing delimiter
      // can't be present without it.
      if slot.isOptional, let open = singleToken(of: slot), let close = Self.delimiters[open],
        let closeIndex = slots[(index + 1)...].firstIndex(where: { $0.isOptional && singleToken(of: $0) == close })
      {
        result.formUnion(starters(of: slot, owner: owner, in: context, at: site))
        index = closeIndex + 1
        continue
      }
      // A slot that can't be present without an earlier slot, which is absent
      // here.
      if let property = slot.property, let prerequisite = rules.prerequisites[property],
        slots[..<index].contains(where: { $0.property == prerequisite })
      {
        index += 1
        continue
      }
      result.formUnion(starters(of: slot, owner: owner, in: context, at: site))
      if !slot.isOptional,
        !isNullable(
          slot.kind,
          in: slot.property.map { self.context(ofSlot: $0, kind: slot.kind, in: context, at: site) } ?? context
        )
      {
        return (result, false)
      }
      index += 1
    }
    return (result, true)
  }

  /// Matching delimiters. An optional opening delimiter with a matching
  /// optional closing delimiter later in the layout encloses the slots between
  /// them, which can't be present without the delimiters.
  private static let delimiters: [RawTokenKind: RawTokenKind] = [
    .leftParen: .rightParen, .leftSquare: .rightSquare, .leftAngle: .rightAngle, .leftBrace: .rightBrace,
  ]

  private func singleToken(of slot: GrammarSlot) -> RawTokenKind? {
    if case .token(let choices) = slot.kind, choices.count == 1, case .token(let token) = choices[0] {
      return token
    }
    return nil
  }

  /// The starters of a slot of `owner`, where `owner` is at `site`.
  func starters(
    of slot: GrammarSlot,
    owner: SyntaxKind,
    in context: CompletionContext,
    at site: Site
  ) -> Set<CompletionStarter> {
    guard let property = slot.property else {
      return []
    }
    if site.isAfterBlankLine && rules.notAfterBlankLineSlots.contains(property) {
      return []
    }
    if site.isAfterNewline, let condition = rules.notAfterNewlineSlots[property], site.conditions.contains(condition) {
      return []
    }
    let context = self.context(ofSlot: property, kind: slot.kind, in: context, at: site)
    return starters(of: slot.kind, property: property, choice: nil, in: context, at: site)
  }

  /// The context of the node filling a slot of a node in `context`: the
  /// context the slot starts, if any; the general context for a node starting
  /// a context of its own, e.g. a closure in a pattern; and otherwise
  /// `context`.
  private func context(
    ofSlot property: AnySyntaxProperty,
    kind: GrammarChildKind,
    in context: CompletionContext,
    at site: Site
  ) -> CompletionContext {
    if let started = self.context(startedBy: property, conditions: site.conditions) {
      return started
    }
    if case .node(.kind(let nodeKind)) = kind, isContextBoundary(nodeKind) {
      return .general
    }
    return context
  }

  private func starters(
    of kind: GrammarChildKind,
    property: AnySyntaxProperty,
    choice: GrammarNodeKind?,
    in context: CompletionContext,
    at site: Site
  ) -> Set<CompletionStarter> {
    let starters: Set<CompletionStarter>
    switch kind {
    case .node(let nodeKind):
      if choice == nil, rules.holdersWithRestrictions.contains(property), case .kind(let held) = nodeKind {
        // A node with restrictions of its own in this slot.
        starters = startersOfNode(held, heldBy: property, conditions: site.conditions, in: context)
      } else {
        let additional = choice == nil ? rules.additionalStarters[property] ?? [] : []
        starters = first(of: nodeKind, in: context).union(additional)
      }
    case .choices(let choices):
      let selected =
        site.selectedChoices[property].map { selected in choices.filter { $0.choiceKind == selected } } ?? choices
      starters = selected.reduce(into: Set<CompletionStarter>()) {
        $0.formUnion(self.starters(of: $1, property: property, choice: $1.choiceKind, in: context, at: site))
      }
    case .collection(let collectionKind, _):
      if choice == nil, rules.holdersWithRestrictions.contains(property), let elements = elements[collectionKind] {
        // Elements with restrictions of their own in this slot.
        starters = elements.reduce(into: Set<CompletionStarter>()) { result, element in
          if case .kind(let held) = element {
            result.formUnion(startersOfNode(held, heldBy: property, conditions: site.conditions, in: context))
          } else {
            result.formUnion(first(of: element, in: context))
          }
        }
      } else {
        starters = first(of: collectionKind, in: context)
      }
    case .token(let choices):
      starters = Set(
        choices.map { choice -> CompletionStarter in
          switch choice {
          case .keyword(let keyword): return .keyword(keyword)
          case .token(.identifier): return .identifier(property)
          case .token(let token): return .token(token)
          }
        }
      )
    case .unexpected:
      starters = []
    }
    return restricted(starters, in: RestrictedSlot(property, choice: choice), in: context, at: site)
  }

  /// The starters of a node of `kind` held by `property`, where the
  /// conditions hold on the node holding it, e.g. a member access without a
  /// base for its member name.
  private func startersOfNode(
    _ kind: SyntaxKind,
    heldBy property: AnySyntaxProperty,
    conditions: Set<CompletionCondition>,
    in context: CompletionContext
  ) -> Set<CompletionStarter> {
    guard let layout = layouts[kind] else {
      return first(of: kind, in: context)
    }
    return startersOfSequence(layout, owner: kind, in: context, at: Site(heldBy: property, conditions: conditions)).0
  }

  /// `starters` of a slot with the restrictions at a site: those for the slot
  /// holding the node if it has its own, and otherwise those for any slot.
  private func restricted(
    _ starters: Set<CompletionStarter>,
    in slot: RestrictedSlot,
    in context: CompletionContext,
    at site: Site
  ) -> Set<CompletionStarter> {
    guard site.appliesRestrictions, let rules = rules.starterRules[slot] else {
      return starters
    }
    let specific = rules.filter { $0.heldBy != nil && $0.heldBy == site.heldBy }
    let applicable = (specific.isEmpty ? rules.filter { $0.heldBy == nil } : specific).filter { rule in
      (rule.condition.map { site.conditions.contains($0) } ?? true)
        && (rule.exception.map { !site.conditions.contains($0) } ?? true)
        && (rule.contexts.map { $0.contains(context) } ?? true)
    }
    var result = starters
    for rule in applicable {
      switch rule.restriction {
      case .excluding(let excluded): result.subtract(excluded)
      case .only(let allowed): result.formIntersection(allowed)
      }
    }
    return result
  }

  func isNullable(_ kind: GrammarChildKind, in context: CompletionContext) -> Bool {
    switch kind {
    case .node(.kind(let nodeKind)):
      return tables[context]!.nullable.contains(nodeKind)
    case .node(.base):
      return false
    case .choices(let choices):
      return choices.contains { isNullable($0, in: context) }
    case .collection(_, let defaultsToEmpty):
      return defaultsToEmpty
    case .token, .unexpected:
      return false
    }
  }

  // MARK: Wrappers

  /// The starters of a wrapper wrapping a node of `kind`, with the
  /// restrictions for the wrapped node.
  private func restrictedWrapperStarters(
    _ starters: Set<CompletionStarter>,
    wrapper: SyntaxKind,
    wrapping kind: SyntaxKind,
    conditions: Set<CompletionCondition>
  ) -> Set<CompletionStarter> {
    var result = starters
    for rule in rules.wrappedStarterRules
    where (rule.wrapper.map { $0 == wrapper } ?? true) && (rule.wrapping.map { $0.contains(kind) } ?? true)
      && (rule.condition.map { conditions.contains($0) } ?? true)
    {
      switch rule.restriction {
      case .excluding(let excluded): result.subtract(excluded)
      case .only(let allowed): result.formIntersection(allowed)
      }
    }
    return result
  }

  /// A node kind that can wrap a node as its first child, with the starters of
  /// its slots after the wrapped node.
  struct Wrapper {
    let kind: SyntaxKind
    let starters: Set<CompletionStarter>
    /// The wrapper's slots after the wrapped node. Empty for a sequence
    /// expression, which continues with an operator.
    let slots: [GrammarSlot]
  }

  /// The wrappers of a node of `kind`: nodes of the same base kind whose first
  /// slot accepts `kind`, except those that don't wrap it, given the
  /// conditions that hold on it.
  func wrappers(
    of kind: SyntaxKind,
    in context: CompletionContext,
    conditions: Set<CompletionCondition>,
    isAfterBlankLine: Bool,
    isAfterNewline: Bool
  ) -> [Wrapper] {
    guard let base = bases[kind], base != .syntax else {
      return []
    }
    var result: [Wrapper] = []
    // Wrappers not offered after a blank line or a newline.
    func isOffered(_ wrapperKind: SyntaxKind) -> Bool {
      !(isAfterBlankLine && rules.notAfterBlankLineWrappers.contains(wrapperKind))
        && !(isAfterNewline && rules.notAfterNewlineWrappers.contains(wrapperKind))
    }
    for wrapperKind in kinds
    where bases[wrapperKind] == base && rules.kindClasses[wrapperKind] != .foldedOnly && isOffered(wrapperKind) {
      guard let slots = layouts[wrapperKind]?.filter({ !$0.isUnexpected }), let firstSlot = slots.first,
        accepts(firstSlot.kind, kind: kind, base: base)
      else {
        continue
      }
      if let rule = rules.wrapperRules[wrapperKind],
        !rule.only.contains(kind) || rule.unless.map({ conditions.contains($0) }) ?? false
      {
        continue
      }
      let rest = Array(slots.dropFirst())
      var site = Site.anywhere
      site.isAfterBlankLine = isAfterBlankLine
      let (starters, _) = startersOfSequence(rest, owner: wrapperKind, in: context, at: site)
      let restricted = restrictedWrapperStarters(starters, wrapper: wrapperKind, wrapping: kind, conditions: conditions)
      if !restricted.isEmpty {
        result.append(Wrapper(kind: wrapperKind, starters: restricted, slots: rest))
      }
    }
    if base == .expr, isOffered(.sequenceExpr) {
      // A sequence expression continues an expression with an operator.
      let starters = rules.sequenceContinuationKinds.reduce(into: Set<CompletionStarter>()) {
        $0.formUnion(first(of: $1, in: context))
      }
      let restricted = restrictedWrapperStarters(
        starters,
        wrapper: .sequenceExpr,
        wrapping: kind,
        conditions: conditions
      )
      if !restricted.isEmpty {
        result.append(Wrapper(kind: .sequenceExpr, starters: restricted, slots: []))
      }
    }
    return result.sorted { "\($0.kind)" < "\($1.kind)" }
  }

  private func accepts(_ slotKind: GrammarChildKind, kind: SyntaxKind, base: GrammarBase) -> Bool {
    switch slotKind {
    case .node(let accepted):
      return accepted == .kind(kind) || accepted == .base(base)
    case .choices(let choices):
      return choices.contains { accepts($0, kind: kind, base: base) }
    default:
      return false
    }
  }

  // MARK: Other queries

  /// The kinds a node of `kind` can be read as when more text follows, with
  /// their slots after the node's tokens.
  func readings(of kind: SyntaxKind) -> [(kind: SyntaxKind, slots: [GrammarSlot])] {
    rules.readings[kind, default: []].compactMap { reading in
      guard let slots = layouts[reading.kind]?.filter({ !$0.isUnexpected }),
        let index = slots.firstIndex(where: { $0.property == reading.after })
      else {
        return nil
      }
      return (reading.kind, Array(slots[(index + 1)...]))
    }
  }

  /// The role of an identifier starter at a site: the role for the slot
  /// holding the node if it has its own, and otherwise the one for any slot.
  func role(of starter: CompletionStarter, at site: Site?) -> IdentifierRole? {
    guard case .identifier(let property) = starter, let rules = rules.roleRules[property] else {
      return nil
    }
    let specific = rules.filter { $0.heldBy != nil && $0.heldBy == site?.heldBy }
    let applicable = specific.isEmpty ? rules.filter { $0.heldBy == nil } : specific
    return applicable.first { rule in rule.condition.map { site?.conditions.contains($0) ?? false } ?? false }?.role
      ?? applicable.first { $0.condition == nil }?.role
  }

  func context(startedBy property: AnySyntaxProperty, conditions: Set<CompletionCondition>) -> CompletionContext? {
    rules.contextSlots.first { $0.slot == property && ($0.condition.map { conditions.contains($0) } ?? true) }?.context
  }
}
