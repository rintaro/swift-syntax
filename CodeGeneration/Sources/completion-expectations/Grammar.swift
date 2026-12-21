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

import SyntaxSupport

/// Something that can start a node.
enum Starter: Hashable, CustomStringConvertible {
  /// A keyword, e.g. `func`.
  case keyword(String)
  /// A non-identifier token, e.g. `(` or `binaryOperator`.
  case token(String)
  /// An identifier in a specific child of a node, whose role decides the
  /// contribution, e.g. `DeclReferenceExprSyntax.baseName`.
  case identifier(owner: SyntaxNodeKind, child: String)

  var description: String {
    switch self {
    case .keyword(let name): return name
    case .token(let name): return name
    case .identifier(let owner, let child): return "identifier[\(owner.syntaxType).\(child)]"
    }
  }
}

/// Node kinds that only exist after operator folding, which the parser never
/// produces. The parser produces a sequence expression with unresolved
/// elements instead.
let foldedOnlyKinds: Set<SyntaxNodeKind> = [.infixOperatorExpr, .asExpr, .isExpr, .ternaryExpr]

/// Node kinds that can only appear in a specific context, so they don't start
/// a node of their base kind elsewhere: accessors only appear in an accessor
/// block, and `class` as a type only in the inheritance clause of a protocol.
let contextOnlyKinds: Set<SyntaxNodeKind> = [.accessorDecl, .classRestrictionType]

/// Node kinds that only the parser's recovery produces: unexpected code and
/// missing nodes. They don't start a node of their base kind.
let recoveryOnlyKinds: Set<SyntaxNodeKind> = [
  .unexpectedCodeDecl, .missingDecl, .missingExpr, .missingStmt, .missingPattern, .missingType, .missing,
]

/// Children that can be present only if an earlier child of the same node is.
/// The grammar has both as optional children.
let childPrerequisites: [String: String] = [
  "additionalTrailingClosures": "trailingClosure"
]

/// The elements that can follow an expression in a sequence expression.
let sequenceContinuationKinds: [SyntaxNodeKind] = [
  .binaryOperatorExpr, .assignmentExpr, .unresolvedTernaryExpr, .unresolvedAsExpr, .unresolvedIsExpr, .arrowExpr,
]

/// Wrappers whose slot after the wrapped node must follow it without trivia,
/// e.g. a call's '(' or a postfix '!'.
let wrappersRequiringNoTrivia: Set<SyntaxNodeKind> = [
  .functionCallExpr, .subscriptCallExpr, .forceUnwrapExpr, .optionalChainingExpr, .postfixOperatorExpr,
  .genericSpecializationExpr,
]

/// Matching delimiters. An optional opening delimiter with a matching optional
/// closing delimiter later in the layout encloses the children between them,
/// which can't be present without the delimiters.
private let delimiters: [Token: Token] = [
  .leftParen: .rightParen, .leftSquare: .rightSquare, .leftAngle: .rightAngle, .leftBrace: .rightBrace,
]

final class Grammar {
  let nodes: [SyntaxNodeKind: Node]
  /// The concrete kinds for each base kind, e.g. all expressions for `.expr`.
  let concreteKinds: [SyntaxNodeKind: [SyntaxNodeKind]]
  /// The kind for the name of a runtime `SyntaxKind`, e.g. "functionCallExpr".
  let kindsByName: [String: SyntaxNodeKind]

  private(set) var first: [SyntaxNodeKind: Set<Starter>] = [:]
  private(set) var nullable: Set<SyntaxNodeKind> = []

  /// - Parameter excluding: Node kinds that don't start a node of their base
  ///   kind in the context the grammar is for, e.g. the kinds only valid in a
  ///   matching pattern.
  init(includeExperimental: Bool = false, excluding excludedKinds: Set<SyntaxNodeKind> = []) {
    var nodes: [SyntaxNodeKind: Node] = [:]
    var concreteKinds: [SyntaxNodeKind: [SyntaxNodeKind]] = [:]
    var kindsByName: [String: SyntaxNodeKind] = [:]
    for node in SYNTAX_NODES where includeExperimental || node.experimentalFeature == nil {
      nodes[node.kind] = node
      kindsByName["\(node.kind)"] = node.kind
      // Underscored kinds are internal to a specific construct, e.g. the
      // version of 'canImport', so they're context-only too.
      let isInternal = "\(node.kind)".hasPrefix("_")
      if !node.kind.isBase, !foldedOnlyKinds.contains(node.kind), !contextOnlyKinds.contains(node.kind),
        !sequenceContinuationKinds.contains(node.kind), !recoveryOnlyKinds.contains(node.kind), !isInternal,
        !wrapperOnlyKinds.contains(node.kind), !excludedKinds.contains(node.kind)
      {
        concreteKinds[node.base, default: []].append(node.kind)
      }
    }
    self.nodes = nodes
    self.concreteKinds = concreteKinds
    self.kindsByName = kindsByName
    computeFixedPoint()
  }

  // MARK: FIRST

  private func computeFixedPoint() {
    var changed = true
    while changed {
      changed = false
      // Base kinds are computed from their concrete kinds below.
      for kind in nodes.keys where !kind.isBase {
        let (newFirst, newNullable) = computeFirst(of: kind)
        if newFirst != first[kind, default: []] {
          first[kind] = newFirst
          changed = true
        }
        if newNullable, !nullable.contains(kind) {
          nullable.insert(kind)
          changed = true
        }
      }
      // Base kinds aren't in `nodes`. Compute them from their concrete kinds.
      for (base, kinds) in concreteKinds {
        let newFirst = kinds.reduce(into: Set<Starter>()) { $0.formUnion(first[$1, default: []]) }
        if newFirst != first[base, default: []] {
          first[base] = newFirst
          changed = true
        }
      }
    }
  }

  private func computeFirst(of kind: SyntaxNodeKind) -> (Set<Starter>, Bool) {
    guard let node = nodes[kind] else {
      return ([], false)
    }
    if let collection = node.collectionNode {
      // Whether the collection can be empty depends on the child that holds
      // it (see `isNullable`).
      var starters = collection.elementChoices.reduce(into: Set<Starter>()) { $0.formUnion(first[$1, default: []]) }
      if let restriction = elementStarterRestrictions[kind] {
        starters.formIntersection(restriction.first)
      }
      return (starters, false)
    }
    guard let layout = node.layoutNode else {
      return ([], false)
    }
    let (starters, isNullable) = startersOfSequence(layout.nonUnexpectedChildren, owner: kind)
    if kind == .declReferenceExpr {
      return (starters.subtracting(baseNameExcludedInExpressions), isNullable)
    }
    return (starters, isNullable)
  }

  /// The starters of `DeclReferenceExprSyntax` with all the choices of its base
  /// name.
  func nameReferenceStarters() -> Set<Starter> {
    guard let layout = nodes[.declReferenceExpr]?.layoutNode else {
      return []
    }
    return startersOfSequence(layout.nonUnexpectedChildren, owner: .declReferenceExpr).0
  }

  /// The starters of a sequence of children, and whether all of them can be
  /// absent.
  func startersOfSequence(_ children: [Child], owner: SyntaxNodeKind) -> (Set<Starter>, Bool) {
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
        result.formUnion(starters(of: child, owner: owner))
        index = closeIndex + 1
        continue
      }
      // A child that can't be present without an earlier child, which is
      // absent here.
      if let prerequisite = childPrerequisites[child.identifier.text],
        children[..<index].contains(where: { $0.identifier.text == prerequisite })
      {
        index += 1
        continue
      }
      result.formUnion(starters(of: child, owner: owner))
      if !child.isOptional && !isNullable(child) {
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

  func starters(of child: Child, owner: SyntaxNodeKind) -> Set<Starter> {
    switch child.kind {
    case .node(let kind):
      let slot = "\(owner.syntaxType).\(child.identifier.text)"
      if kind == .declReferenceExpr, let excluded = baseNameExcludedBySlot[slot] {
        return nameReferenceStarters().subtracting(excluded)
      }
      return first[kind, default: []].union(expressionSlotAdditions[slot] ?? [])
    case .nodeChoices(let choices, _):
      return choices.reduce(into: Set<Starter>()) { $0.formUnion(starters(of: $1, owner: owner)) }
    case .collection(let kind, _, _, _, _):
      return first[kind, default: []]
    case .token(let choices, _, _):
      return Set(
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
  }

  func isNullable(_ child: Child) -> Bool {
    switch child.kind {
    case .node(let kind):
      return nullable.contains(kind)
    case .nodeChoices(let choices, _):
      return choices.contains { isNullable($0) }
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
  struct Wrapper {
    let kind: SyntaxNodeKind
    let starters: Set<Starter>
    /// The wrapper's children after the wrapped node. Empty for a sequence
    /// expression, which continues with an operator.
    let children: [Child]
  }

  /// The wrappers of a node of `kind`: nodes of the same base kind whose first
  /// child accepts `kind`, so they can take the place of the node.
  func wrappers(of kind: SyntaxNodeKind) -> [Wrapper] {
    guard let base = nodes[kind]?.base, base.isBase, base != .syntax else {
      return []
    }
    var result: [Wrapper] = []
    for (wrapperKind, node) in nodes where node.base == base && !foldedOnlyKinds.contains(wrapperKind) {
      guard let children = node.layoutNode?.nonUnexpectedChildren, let firstChild = children.first,
        accepts(firstChild, kind: kind, base: base)
      else {
        continue
      }
      let (starters, _) = startersOfSequence(Array(children.dropFirst()), owner: wrapperKind)
      if !starters.isEmpty {
        result.append(Wrapper(kind: wrapperKind, starters: starters, children: Array(children.dropFirst())))
      }
    }
    if base == .expr {
      // A sequence expression continues an expression with an operator.
      let starters = sequenceContinuationKinds.reduce(into: Set<Starter>()) { $0.formUnion(first[$1, default: []]) }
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
