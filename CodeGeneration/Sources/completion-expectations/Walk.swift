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

// The walk from a position in a syntax tree to the expectations at it: what
// can be inserted into an open slot, and what can extend a node that ends
// right before the position.

@_spi(RawSyntax) import SwiftSyntax
import SyntaxSupport

struct Expectation {
  enum Kind: String {
    /// A new node in an open slot of a node containing the position.
    case insert
    /// A node wrapping a node that ends right before the position.
    case extend
    /// A missing node that the parser recovered at the position.
    case missing
  }

  let kind: Kind
  /// Where the expectation comes from, e.g. 'FunctionCallExprSyntax.additionalTrailingClosures'.
  let source: String
  let starters: Set<Starter>
  /// The node a starter written at the position becomes part of: the node with
  /// the open slot, the collection, the wrapper, or the parent of the missing
  /// node.
  let nodeKind: SyntaxNodeKind
  /// Where that node starts. A wrapper starts where the node it wraps starts.
  let nodeStart: AbsolutePosition
  /// What a starter begins, for completing it into a witness.
  let witnessSource: WitnessSource
}

/// What a starter of an expectation begins.
enum WitnessSource {
  /// The sequence of children of `owner`.
  case children([Child], owner: SyntaxNodeKind)
  /// A node of the kind.
  case kind(SyntaxNodeKind)
  /// An operator continuing a sequence expression.
  case sequenceContinuation
}

/// The tokens around the position.
struct Boundary {
  /// The last present token that ends at or before the position.
  let previous: TokenSyntax?
  /// The first present token that ends after the position.
  let next: TokenSyntax
  /// Whether there is trivia between `previous` and the position.
  let hasTriviaBefore: Bool
  /// Whether that trivia contains a newline.
  let hasNewlineBefore: Bool

  init?(tree: SourceFileSyntax, offset: AbsolutePosition, source: [UInt8]) {
    var next: TokenSyntax?
    if let found = tree.token(at: offset) {
      if found.tokenKind != .endOfFile, found.endPositionBeforeTrailingTrivia <= offset {
        next = found.nextToken(viewMode: .sourceAccurate)
      } else {
        next = found
      }
    } else if offset == tree.endPosition {
      next = tree.endOfFileToken
    }
    guard let next, next.positionAfterSkippingLeadingTrivia >= offset else {
      // No token, or the position is in the middle of a token's text.
      return nil
    }
    self.next = next
    self.previous = next.previousToken(viewMode: .sourceAccurate)
    let triviaStart = previous?.endPositionBeforeTrailingTrivia.utf8Offset ?? 0
    let trivia = source[triviaStart..<offset.utf8Offset]
    self.hasTriviaBefore = !trivia.isEmpty
    self.hasNewlineBefore = trivia.contains(UInt8(ascii: "\n")) || trivia.contains(UInt8(ascii: "\r"))
  }
}

/// A child slot of a node in the tree, with the grammar child it corresponds to.
private struct Slot {
  let child: Child
  let raw: RawSyntax?
  let start: AbsolutePosition
  let end: AbsolutePosition

  /// Whether the slot has no text: absent, an empty collection, or missing.
  var isEmpty: Bool { start == end }
}

/// Collections whose elements are separated by a newline or ';'.
private let newlineSeparatedKinds: Set<SyntaxNodeKind> = [.codeBlockItemList, .memberBlockItemList]

/// The nodes the parser creates for a missing node of a base kind.
private let missingKinds: Set<SyntaxNodeKind> = [
  .missingExpr, .missingType, .missingDecl, .missingStmt, .missingPattern, .missing,
]

final class ExpectationWalker {
  let grammar: Grammar

  init(grammar: Grammar) {
    self.grammar = grammar
  }

  func expectations(at boundary: Boundary) -> [Expectation] {
    // A missing node at the position has to be written first: the nodes
    // containing it can't be extended or followed until it is.
    let missing = missingExpectations(boundary)
    if !missing.isEmpty {
      return missing
    }
    var result: [Expectation] = []
    guard let previous = boundary.previous else {
      return result + containerExpectations(container: Syntax(boundary.next.root), boundary: boundary)
    }

    // Walk up the right spine: the nodes whose last present token is `previous`.
    var node: Syntax = Syntax(previous)
    while let parent = node.parent, parent.lastToken(viewMode: .sourceAccurate)?.id == previous.id {
      result += spineExpectations(parent, boundary: boundary)
      node = parent
    }
    // The first node that extends past the position.
    if let container = node.parent {
      result += containerExpectations(container: container, boundary: boundary)
    }
    return result.filter { !$0.starters.isEmpty }
  }

  // MARK: Missing nodes

  private func missingExpectations(_ boundary: Boundary) -> [Expectation] {
    var token = boundary.previous?.nextToken(viewMode: .all) ?? boundary.next.root.firstToken(viewMode: .all)
    var result: [Expectation] = []
    while let current = token, current.id != boundary.next.id {
      // The parser's recovery can put a present token in unexpected nodes and
      // add a missing token of the same kind after them, e.g. the '.' of 'foo.'
      // at the end of a line. The token is already written.
      let isRecoveredTwin =
        boundary.previous.map {
          $0.tokenKind == current.tokenKind && $0.parent?.kind == .unexpectedNodes
        } ?? false
      if current.presence == .missing, !isRecoveredTwin, let parent = current.parent, let kind = kind(of: parent) {
        if let base = grammar.nodes[kind]?.base, missingKinds.contains(kind) {
          // A node written in place of the missing node becomes part of the
          // missing node's parent.
          let owner = parent.parent ?? parent
          result.append(
            Expectation(
              kind: .missing,
              source: "\(kind.syntaxType)",
              starters: grammar.first[base, default: []],
              nodeKind: self.kind(of: owner) ?? kind,
              nodeStart: owner.position,
              witnessSource: .kind(base)
            )
          )
        } else if let slot = slots(of: parent)?.first(where: { $0.raw?.id == current.raw.id }) {
          result.append(
            Expectation(
              kind: .missing,
              source: "\(kind.syntaxType).\(slot.child.identifier.text)",
              starters: grammar.starters(of: slot.child, owner: kind),
              nodeKind: kind,
              nodeStart: parent.position,
              witnessSource: .children([slot.child], owner: kind)
            )
          )
        }
      }
      token = current.nextToken(viewMode: .all)
    }
    return result
  }

  // MARK: The right spine

  /// The expectations of a node that ends right before the position: its open
  /// slots after its last present child, its wrappers, and the next element if
  /// it's in a collection.
  private func spineExpectations(_ node: Syntax, boundary: Boundary) -> [Expectation] {
    guard let kind = kind(of: node) else {
      return []
    }
    var result: [Expectation] = []

    // Open slots after the last child with text.
    if let slots = slots(of: node), let lastIndex = slots.lastIndex(where: { !$0.isEmpty }) {
      let trailing = slots[(lastIndex + 1)...].filter { $0.isEmpty && !$0.child.isUnexpectedNodes }
      let (starters, _) = grammar.startersOfSequence(trailing.map(\.child), owner: kind)
      if !starters.isEmpty {
        let names = trailing.map(\.child.identifier.text).joined(separator: ", ")
        result.append(
          Expectation(
            kind: .insert,
            source: "\(kind.syntaxType) after its last child: \(names)",
            starters: starters,
            nodeKind: kind,
            nodeStart: node.position,
            witnessSource: .children(trailing.map(\.child), owner: kind)
          )
        )
      }
    }

    // Wrappers, if the slot holding the node accepts a wrapper of the same
    // base kind, e.g. not for the trailing closure of a call.
    let wrappers = slotAcceptsBase(of: node, kind: kind) ? grammar.wrappers(of: kind) : []
    for wrapper in wrappers {
      if boundary.hasTriviaBefore && wrappersRequiringNoTrivia.contains(wrapper.kind) {
        continue
      }
      result.append(
        Expectation(
          kind: .extend,
          source: "\(kind.syntaxType) wrapped by \(wrapper.kind.syntaxType)",
          starters: wrapper.starters,
          nodeKind: wrapper.kind,
          nodeStart: node.position,
          witnessSource: wrapper.kind == .sequenceExpr
            ? .sequenceContinuation : .children(wrapper.children, owner: wrapper.kind)
        )
      )
    }

    // The next element of a collection. Statements and members are separated
    // by a newline or ';'.
    if let parent = node.parent, let parentKind = self.kind(of: parent),
      let elementChoices = grammar.nodes[parentKind]?.collectionNode?.elementChoices,
      !(newlineSeparatedKinds.contains(parentKind) && !boundary.hasNewlineBefore
        && boundary.previous?.tokenKind != .semicolon)
    {
      let starters = elementChoices.reduce(into: Set<Starter>()) { $0.formUnion(grammar.first[$1, default: []]) }
      result.append(
        Expectation(
          kind: .insert,
          source: "\(parentKind.syntaxType) next element",
          starters: starters,
          nodeKind: parentKind,
          nodeStart: parent.position,
          witnessSource: .kind(parentKind)
        )
      )
    }
    return result
  }

  // MARK: The container

  /// The expectations of the first node that extends past the position: its
  /// empty slots between the child before the position and the child after it.
  private func containerExpectations(container: Syntax, boundary: Boundary) -> [Expectation] {
    guard let kind = kind(of: container), let slots = slots(of: container) else {
      return []
    }
    let position = boundary.previous?.endPositionBeforeTrailingTrivia ?? container.position
    var children: [Child] = []
    for slot in slots where !slot.child.isUnexpectedNodes {
      // The child containing `previous`, and the ones before it.
      if slot.start < position || (slot.end <= position && !slot.isEmpty) {
        continue
      }
      if slot.isEmpty {
        children.append(slot.child)
        continue
      }
      // The first child with text after the position. A collection can take a
      // new element before its first one.
      if case .collection = slot.child.kind {
        children.append(slot.child)
      }
      break
    }
    let (starters, _) = grammar.startersOfSequence(children, owner: kind)
    let names = children.map(\.identifier.text).joined(separator: ", ")
    return [
      Expectation(
        kind: .insert,
        source: "\(kind.syntaxType) slots: \(names)",
        starters: starters,
        nodeKind: kind,
        nodeStart: container.position,
        witnessSource: .children(children, owner: kind)
      )
    ]
  }

  // MARK: Helpers

  /// Whether the slot holding `node` in its parent accepts any node of the base
  /// kind of `kind`.
  private func slotAcceptsBase(of node: Syntax, kind: SyntaxNodeKind) -> Bool {
    guard let base = grammar.nodes[kind]?.base, base.isBase, let parent = node.parent else {
      return false
    }
    guard let slot = slots(of: parent)?.first(where: { $0.raw?.id == node.raw.id }) else {
      // A collection element: the collection's element kinds.
      if let parentKind = self.kind(of: parent),
        let elementChoices = grammar.nodes[parentKind]?.collectionNode?.elementChoices
      {
        return elementChoices.contains(base)
      }
      return false
    }
    return accepts(slot.child, base: base)
  }

  private func accepts(_ child: Child, base: SyntaxNodeKind) -> Bool {
    switch child.kind {
    case .node(let kind):
      return kind == base
    case .nodeChoices(let choices, _):
      return choices.contains { accepts($0, base: base) }
    default:
      return false
    }
  }

  private func kind(of node: Syntax) -> SyntaxNodeKind? {
    return grammar.kindsByName["\(node.kind)"]
  }

  private func slots(of node: Syntax) -> [Slot]? {
    guard let kind = kind(of: node), let layout = grammar.nodes[kind]?.layoutNode,
      let rawChildren = node.raw.layoutView?.children, rawChildren.count == layout.children.count
    else {
      return nil
    }
    var position = node.position
    var result: [Slot] = []
    for (child, raw) in zip(layout.children, rawChildren) {
      let end = position.advanced(by: Int(raw?.byteLength ?? 0))
      result.append(Slot(child: child, raw: raw, start: position, end: end))
      position = end
    }
    return result
  }
}
