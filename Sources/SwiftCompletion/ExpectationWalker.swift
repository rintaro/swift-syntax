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

import SwiftParser
@_spi(Compiler) @_spi(ExperimentalLanguageFeatures) @_spi(RawSyntax) import SwiftSyntax

@_spi(Experimental) public struct Expectation {
  public enum Kind: String {
    /// A new node in an open slot of a node containing the position.
    case insert
    /// A node wrapping a node that ends right before the position.
    case extend
    /// A missing node that the parser recovered at the position.
    case missing
  }

  public let kind: Kind
  /// Where the expectation comes from, e.g. 'FunctionCallExprSyntax.additionalTrailingClosures'.
  public let source: String
  public internal(set) var starters: Set<CompletionStarter>
  /// The node a starter written at the position becomes part of: the node with
  /// the open slot, the collection, the wrapper, or the parent of the missing
  /// node.
  public let nodeKind: SyntaxKind
  /// Where that node starts. A wrapper starts where the node it wraps starts.
  public let nodeStart: AbsolutePosition
  /// Where in the tree text written at the position goes, for the hole of a
  /// contribution.
  public let anchor: CompletionAnchor
  /// What a starter begins, for completing it into a witness.
  let witnessSource: WitnessSource
  /// Where the node with the slots is, for the slots of an existing node, e.g.
  /// the missing name of the member access in 'foo.'. It decides the role of
  /// identifier starters.
  var site: Site? = nil
  /// The text before the position that a starter replaces: the whitespace
  /// that a token written without trivia before it erases, e.g. ' ' for '!'
  /// in 'foo |', or the '#' that a directive spelled with it replaces, e.g.
  /// for '#if' at '#|'. `nil` if a starter is inserted at the position.
  public internal(set) var replacedRange: Range<AbsolutePosition>? = nil
}

extension Expectation {
  func filtering(_ isIncluded: (CompletionStarter) -> Bool) -> Expectation {
    var result = self
    result.starters = starters.filter(isIncluded)
    return result
  }
}

extension Expectation {
  /// The expectation of a token spelled with '#' and more, e.g. '#if',
  /// written in place of the '#' in `replaced`.
  func continuingPound(replacing replaced: Range<AbsolutePosition>) -> Expectation? {
    var result = filtering { starter in
      guard case .token(let kind) = starter, let text = kind.defaultText.map({ String(syntaxText: $0) }) else {
        return false
      }
      return text.hasPrefix("#") && text != "#"
    }
    guard !result.starters.isEmpty else {
      return nil
    }
    result.replacedRange = replaced
    return result
  }
}

/// What a starter of an expectation begins.
enum WitnessSource {
  /// The sequence of children of `owner`.
  case children([GrammarSlot], owner: SyntaxKind)
  /// A node of the kind.
  case kind(GrammarNodeKind)
  /// An operator continuing a sequence expression.
  case sequenceContinuation
}

/// The tokens around the position.
@_spi(Experimental) public struct Boundary {
  /// The last present token that ends at or before the position.
  public let previous: TokenSyntax?
  /// The first present token that ends after the position.
  public let next: TokenSyntax
  /// The missing tokens between `previous` and `next`, which the parser added
  /// at the position, in the order of the tree; from the start of the file if
  /// no token is before the position.
  public let missingTokens: [TokenSyntax]
  /// Whether there is trivia between `previous` and the position.
  public let hasTriviaBefore: Bool
  /// Whether that trivia contains a newline.
  public let hasNewlineBefore: Bool
  /// Whether that trivia contains a blank line.
  public let hasBlankLineBefore: Bool
  /// Where that trivia starts if it's only spaces and tabs, which a token
  /// written without trivia before it can erase. Not across a newline or a
  /// comment.
  public let erasableTriviaStart: AbsolutePosition?
  /// The position.
  public let position: AbsolutePosition
  /// The result of parsing the tree incrementally, if given, for reparsing
  /// it with text written at the position.
  public let parsed: IncrementalParseResult?

  /// The boundary at a position of a tree parsed incrementally, whose result
  /// makes reparsing it with text written at the position cheap.
  public init?(parsed: IncrementalParseResult, offset: AbsolutePosition) {
    self.init(tree: parsed.tree, offset: offset, parsed: parsed)
  }

  public init?(tree: SourceFileSyntax, offset: AbsolutePosition) {
    self.init(tree: tree, offset: offset, parsed: nil)
  }

  private init?(tree: SourceFileSyntax, offset: AbsolutePosition, parsed: IncrementalParseResult?) {
    self.position = offset
    self.parsed = parsed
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
    // Only missing tokens are between them: `previous` and `next` are present
    // tokens next to each other in the source.
    var missingTokens: [TokenSyntax] = []
    var token = previous?.nextToken(viewMode: .all) ?? tree.firstToken(viewMode: .all)
    while let current = token, current.id != next.id {
      missingTokens.append(current)
      token = current.nextToken(viewMode: .all)
    }
    self.missingTokens = missingTokens
    self.hasTriviaBefore = offset > (previous?.endPositionBeforeTrailingTrivia ?? tree.position)
    // The newlines before the position, in the trivia between the tokens: the
    // previous token's trailing trivia, which only has newlines in multiline
    // string literals, and the next token's leading trivia, which follows it.
    // The position can be between two newlines of one piece, e.g. in
    // 'foo⏎|⏎bar'.
    var newlines = 0
    var isHorizontalWhitespace = true
    var pieceStart = previous?.endPositionBeforeTrailingTrivia ?? next.position
    for piece in (previous?.trailingTrivia.pieces ?? []) + next.leadingTrivia.pieces where pieceStart < offset {
      let length = min(piece.sourceLength.utf8Length, offset.utf8Offset - pieceStart.utf8Offset)
      switch piece {
      case .newlines(let count), .carriageReturns(let count):
        newlines += min(count, length)
      case .carriageReturnLineFeeds(let count):
        newlines += min(count, length / 2)
      default:
        break
      }
      switch piece {
      case .spaces, .tabs: break
      default: isHorizontalWhitespace = false
      }
      pieceStart += piece.sourceLength
    }
    self.hasNewlineBefore = newlines > 0
    self.hasBlankLineBefore = newlines >= 2
    self.erasableTriviaStart =
      hasTriviaBefore && isHorizontalWhitespace ? previous?.endPositionBeforeTrailingTrivia : nil
  }
}

/// A child slot of a node in the tree, with the grammar child it corresponds to.
private struct Slot {
  let child: GrammarSlot
  let raw: RawSyntax?
  let start: AbsolutePosition
  let end: AbsolutePosition

  /// Whether the slot has no text: absent, an empty collection, or missing.
  var isEmpty: Bool { start == end }

  /// Whether the slot is absent or an empty collection, not missing.
  var isAbsent: Bool {
    guard let raw else {
      return true
    }
    return raw.kind.isSyntaxCollection && raw.layoutView?.children.isEmpty == true
  }
}

/// The walk from a position to the expectations at it. It keeps no state of
/// a walk: the context of each phase comes from its node, and the layout from
/// the boundary, so one walker can walk any positions, also concurrently.
@_spi(Experimental) public struct ExpectationWalker: Sendable {
  let grammar: CompletionGrammar

  public init(grammar: CompletionGrammar = .shared) {
    self.grammar = grammar
  }

  /// The expectations at the position: what can be written at it, and what
  /// can replace the text before it, i.e. whitespace before a token written
  /// without trivia before it, or a '#' that a directive spelled with it
  /// replaces. A word before the position is complete: the position continues
  /// it.
  ///
  /// They come from three readings of the position:
  /// 1. the walk of the tree at the position;
  /// 2. after a '#', the walk before it, for the directives spelled with it;
  /// 3. the variant, the tree with a placeholder written at the position, for
  ///    a reading the parser decided against by the tokens after it, or
  ///    without them.
  ///
  /// Where the variant reads the position as what's more likely meant (see
  /// `variantExpectations`), its expectations come first, so that the anchors
  /// of what both readings have are the variant's, but for the continuations
  /// of the node before the position, which the parser takes in the original
  /// reading, e.g. the call 'copy (x)' of the name 'copy'.
  public func expectations(at boundary: Boundary) -> [Expectation] {
    let walked = walk(boundary) + poundExpectations(boundary)
    let variant = variantExpectations(boundary, besides: walked)
    guard variant.isPreferred else {
      return walked + variant.expectations
    }
    func isContinuation(_ expectation: Expectation) -> Bool {
      if case .wrap = expectation.anchor { return true }
      return false
    }
    let continued = Set(walked.filter(isContinuation).flatMap(\.starters))
    let preferred = variant.expectations.compactMap { expectation in
      let kept = expectation.filtering { !continued.contains($0) }
      return kept.starters.isEmpty ? nil : kept
    }
    let offered = Set(preferred.flatMap(\.starters))
    return preferred
      + walked.compactMap { expectation in
        guard !isContinuation(expectation) else {
          return expectation
        }
        let kept = expectation.filtering { !offered.contains($0) }
        return kept.starters.isEmpty ? nil : kept
      }
  }

  /// After a '#' right before the position, which the parser takes as the
  /// start of a macro expansion: the directives spelled with it, e.g. '#if',
  /// from the walk before it, replacing the '#'.
  private func poundExpectations(_ boundary: Boundary) -> [Expectation] {
    guard let pound = boundary.previous, pound.tokenKind == .pound, !boundary.hasTriviaBefore,
      let tree = boundary.next.root.as(SourceFileSyntax.self),
      let start = Boundary(tree: tree, offset: pound.positionAfterSkippingLeadingTrivia)
    else {
      return []
    }
    let replaced = pound.positionAfterSkippingLeadingTrivia..<boundary.position
    return walk(start).compactMap { $0.continuingPound(replacing: replaced) }
  }

  /// The tree with `text` written at `position`, reparsed incrementally from
  /// `parsed`, the result of parsing `tree`, if given.
  private func reparse(
    _ tree: SourceFileSyntax,
    inserting text: String,
    at position: AbsolutePosition,
    parsed: IncrementalParseResult?
  ) -> SourceFileSyntax {
    var bytes = Array(tree.syntaxTextBytes)
    bytes.insert(contentsOf: Array(text.utf8), at: position.utf8Offset)
    let source = String(decoding: bytes, as: UTF8.self)
    guard let parsed, parsed.tree.id == tree.id,
      let edits = try? ConcurrentEdits(concurrent: [SourceEdit(range: position..<position, replacement: text)])
    else {
      return Parser.parse(source: source)
    }
    let transition = IncrementalParseTransition(previousIncrementalParseResult: parsed, edits: edits)
    return Parser.parseIncrementally(source: source, parseTransition: transition).tree
  }

  /// The number of missing tokens, tokens in unexpected nodes, and tokens
  /// with a diagnostic in a tree, other than the variant's placeholder, whose
  /// diagnostic is about being a placeholder.
  ///
  /// Only in the innermost statement or member containing the position: the
  /// placeholder changes how the code around it parses, and counting in the
  /// whole file would cost as much as parsing it.
  private func errorCount(around boundary: Boundary) -> Int {
    var scope = Syntax(boundary.previous ?? boundary.next)
    while let parent = scope.parent,
      !([.codeBlockItem, .memberBlockItem].contains(scope.kind) && scope.position <= boundary.position
        && boundary.position <= scope.endPosition)
    {
      scope = parent
    }
    return scope.tokens(viewMode: .all).count { token in
      guard token.text != Self.variantPlaceholder else {
        return false
      }
      return token.presence == .missing || token.parent?.kind == .unexpectedNodes || token.tokenDiagnostic != nil
    }
  }

  /// The placeholder written at the position for the variant tree: an editor
  /// placeholder, a token of its own next to a word, unlike an identifier,
  /// which would merge with 'foo' in 'foo|'. Its content tells it from the
  /// placeholders in the source. A compile of the variant, e.g. for a hole in
  /// place of the placeholder, writes it there too.
  public static let variantPlaceholder = "<#_#>"

  /// The expectations of a reading that the parser chose against because of
  /// the tokens after the position, e.g. the argument of a call at
  /// 'f(foo:|)', which the parser reads as the compound name 'f(foo:)'. The
  /// parser reads the source with a placeholder written at the position as
  /// if something were written there; the slot the placeholder fills is that
  /// reading. Only the starters that `expectations` doesn't have are kept, so
  /// a variant read like the original adds nothing, unless the variant is
  /// preferred: where it reads the token before the position as the start of
  /// what's written, which the original reads as ending a node of its own,
  /// e.g. 'copy |' and '&|' (see `readsTokenBeforeAsStart`). Otherwise not
  /// where the parser added a missing node at the position: it already reads
  /// the source as if something were written there. Nor where the variant has
  /// more errors than the original, a reading of the parser's recovery, e.g.
  /// 'async x' as a misspelled 'await x'. The anchors are in the variant tree.
  private func variantExpectations(
    _ boundary: Boundary,
    besides expectations: [Expectation]
  ) -> (expectations: [Expectation], isPreferred: Bool) {
    guard let tree = boundary.next.root.as(SourceFileSyntax.self) else {
      return ([], false)
    }
    let variant = reparse(tree, inserting: Self.variantPlaceholder, at: boundary.position, parsed: boundary.parsed)
    guard let variantBoundary = Boundary(tree: variant, offset: boundary.position),
      variantBoundary.next.text == Self.variantPlaceholder,
      errorCount(around: variantBoundary) <= errorCount(around: boundary),
      !readsAnglesAsOperators(boundary, in: variantBoundary)
    else {
      return ([], false)
    }
    // What's written there replaces the placeholder, also as an element.
    let atPlaceholder = applyLineStart(
      nextSlotExpectations(variantBoundary, elementAnchor: { .replace($0) }, replacesElement: true),
      boundary: variantBoundary
    )
    if readsTokenBeforeAsStart(boundary, in: variantBoundary)
      || readsTokenAfterAsAnotherKind(boundary, in: variantBoundary)
    {
      return (atPlaceholder, true)
    }
    guard !expectations.contains(where: { $0.kind == .missing }) else {
      return ([], false)
    }
    let offered = Set(expectations.flatMap(\.starters))
    let added = atPlaceholder.compactMap { expectation in
      let added = expectation.filtering { !offered.contains($0) }
      return added.starters.isEmpty ? nil : added
    }
    return (added, false)
  }

  /// Whether the variant reads a '<' or '>' that the tree reads as an angle
  /// bracket of generic arguments as an operator, e.g. 'Foo < Int > <#_#>' for
  /// 'Foo<Int>|': it reads what's written differently, rather than what's
  /// written at the position.
  private func readsAnglesAsOperators(_ boundary: Boundary, in variantBoundary: Boundary) -> Bool {
    var token = boundary.previous
    var variantToken = variantBoundary.previous
    // Within the statement or member of the position.
    for _ in 0..<64 {
      guard let current = token, let variantCurrent = variantToken,
        current.positionAfterSkippingLeadingTrivia == variantCurrent.positionAfterSkippingLeadingTrivia
      else {
        return false
      }
      switch current.tokenKind {
      case .leftAngle, .rightAngle:
        switch variantCurrent.tokenKind {
        case .binaryOperator, .prefixOperator, .postfixOperator: return true
        default: break
        }
      default:
        break
      }
      if current.parent?.is(CodeBlockItemSyntax.self) == true || current.parent?.is(MemberBlockItemSyntax.self) == true
      {
        return false
      }
      token = current.previousToken(viewMode: .sourceAccurate)
      variantToken = variantCurrent.previousToken(viewMode: .sourceAccurate)
    }
    return false
  }

  /// Whether the variant reads the token before the position as the start of
  /// what the placeholder completes, e.g. the keyword of 'copy <#_#>' or the
  /// '&' of '&<#_#>', where the tree reads it as ending a node of another
  /// kind, e.g. the name 'copy', or '&' as an infix operator before a missing
  /// operand or the expression on the next line, or the operator of a
  /// sequence whose right operand is the placeholder, e.g. '1 + <#_#>', where
  /// the tree reads a postfix operator, '1+'. A word written after it is more
  /// likely the variant's. Not 'return', which ends its statement in both.
  private func readsTokenBeforeAsStart(_ boundary: Boundary, in variantBoundary: Boundary) -> Bool {
    guard let previous = boundary.previous, let parent = previous.parent,
      parent.lastToken(viewMode: .all)?.id == previous.id,
      let token = variantBoundary.previous, token.text == previous.text,
      token.positionAfterSkippingLeadingTrivia == previous.positionAfterSkippingLeadingTrivia,
      let variantParent = token.parent, variantParent.kind != parent.kind
    else {
      return false
    }
    let placeholder = Syntax(variantBoundary.next)
    if placeholder.ancestorOrSelf(mapping: { $0.id == variantParent.id ? $0 : nil }) != nil {
      return true
    }
    // An infix operator, whose right operand, the next element of the
    // sequence, starts with the placeholder.
    guard variantParent.is(BinaryOperatorExprSyntax.self), let elements = variantParent.parent?.as(ExprListSyntax.self),
      let index = elements.firstIndex(where: { $0.id == variantParent.id }),
      elements.index(after: index) != elements.endIndex
    else {
      return false
    }
    let operand = elements[elements.index(after: index)]
    return operand.firstToken(viewMode: .sourceAccurate)?.id == variantBoundary.next.id
  }

  /// Whether the variant reads the token after the position otherwise: as
  /// part of a node of another kind outside the expression of the
  /// placeholder, e.g. the '{' of 'for x in 1 ... | {}',
  /// which the tree reads as a closure, the right operand, and the variant
  /// as the loop's body, or, on a later line, as a token of another kind,
  /// e.g. 'case' of '.|' followed by 'case false:', which the tree reads as
  /// the member name '.case', an identifier, and the variant as the keyword
  /// of the next case label. Written there, what's written ends before it.
  private func readsTokenAfterAsAnotherKind(_ boundary: Boundary, in variantBoundary: Boundary) -> Bool {
    let next = boundary.next
    guard boundary.position <= next.position,
      let variantNext = variantBoundary.next.nextToken(viewMode: .sourceAccurate), variantNext.text == next.text
    else {
      return false
    }
    // Outside the expression that the placeholder is in, not e.g. the '(' of
    // '<#_#>(x)', a call of what's written.
    var expression = Syntax(variantBoundary.next)
    while let parent = expression.parent, parent.is(ExprSyntax.self) || parent.is(ExprListSyntax.self) {
      expression = parent
    }
    let isOutside = !(expression.position <= variantNext.position && variantNext.position < expression.endPosition)
    if isOutside, let parent = next.parent, let variantParent = variantNext.parent, parent.kind != variantParent.kind {
      return true
    }
    return next.leadingTrivia.contains(where: \.isNewline) && variantNext.tokenKind != next.tokenKind
  }

  /// Whether the missing tokens right after the position are closing
  /// delimiters, e.g. the ')' of 'foo(bar()|'.
  private func isOnlyClosingDelimiterMissing(_ boundary: Boundary) -> Bool {
    let closing: Set<TokenKind> = [.rightParen, .rightSquare, .rightBrace, .rightAngle]
    return !boundary.missingTokens.isEmpty && boundary.missingTokens.allSatisfy { closing.contains($0.tokenKind) }
  }

  /// Whether `node` is an expression whose last child with text is an
  /// expression, e.g. the operand of 'try x', not e.g. an array element.
  private func endsWithExpression(_ node: Syntax) -> Bool {
    guard let kind = kind(of: node), grammar.base(of: kind) == .expr,
      let last = slots(of: node)?.last(where: { !$0.isEmpty && !$0.child.isUnexpected })
    else {
      return false
    }
    if case .node(.base(.expr)) = last.child.kind {
      return true
    }
    return false
  }

  /// The trailing closure slots of calls, subscripts and macro expansions.
  private static let trailingClosureSlots: Set<AnySyntaxProperty> = [
    FunctionCallExprSyntax.layout[.trailingClosure], FunctionCallExprSyntax.layout[.additionalTrailingClosures],
    SubscriptCallExprSyntax.layout[.trailingClosure], SubscriptCallExprSyntax.layout[.additionalTrailingClosures],
    MacroExpansionExprSyntax.layout[.trailingClosure], MacroExpansionExprSyntax.layout[.additionalTrailingClosures],
  ]

  /// Whether the children of `node` after the position are its trailing
  /// closures, e.g. the '{}' of 'foo()| {}'.
  private func isFollowedOnlyByTrailingClosures(_ node: Syntax, boundary: Boundary) -> Bool {
    guard let previous = boundary.previous, let slots = slots(of: node) else {
      return false
    }
    let after = slots.filter { $0.start >= previous.endPosition && !$0.isEmpty }
    return !after.isEmpty
      && after.allSatisfy { slot in slot.child.property.map(Self.trailingClosureSlots.contains) ?? false }
  }

  /// The expectations of what's written at the position, from the phases of
  /// the walk, each in the context of the node it comes from:
  /// 1. Missing nodes and tokens at the position, which are written first, so
  ///    they're the only expectations, unless the missing tokens are closing
  ///    delimiters, which don't close what's before them, e.g. the ')' of
  ///    'foo(bar()|', where the argument is still open.
  /// 2. The right spine: the nodes ending at the token before the position,
  ///    with their open trailing slots, their extensions and the next element
  ///    of a collection; and a call before its trailing closures.
  /// 3. The container, the first node that extends past the position: its
  ///    empty slots at the position.
  /// 4. The slot the next token fills, unless an expectation of the phases
  ///    before is for its node.
  /// Last, the starters written only at the start of a line are removed if
  /// the position isn't at one.
  private func walk(_ boundary: Boundary) -> [Expectation] {
    // 1. Missing nodes and tokens.
    let missing = missingExpectations(boundary, context: context(of: contextNode(boundary)))
    let isOpen = !missing.isEmpty && isOnlyClosingDelimiterMissing(boundary)
    if !missing.isEmpty && !isOpen {
      return applyLineStart(missing, boundary: boundary)
    }
    var result = missing

    // 2. The right spine, up to the node with a missing closing delimiter,
    // which is closed first.
    let (spine, container) = rightSpine(boundary, stoppingAtMissingDelimiter: isOpen)
    for node in spine {
      // A node ending with its line isn't continued on the next one.
      if boundary.hasNewlineBefore && isInLineEndSlot(node) {
        continue
      }
      result += spineExpectations(node, boundary: boundary, context: context(of: node))
    }

    // 3. The container, unless it's the node with the missing closing
    // delimiter, whose expectation is the delimiter.
    if !isOpen, let container {
      // The child of the container before the position: the top of the
      // spine, or the token before the position, e.g. the ')' of 'foo()| {}'.
      if let top = spine.last ?? boundary.previous.map(Syntax.init) {
        result += extensionsBeforeTrailingClosures(container, after: top, boundary: boundary)
      }
      result += containerExpectations(container: container, boundary: boundary, context: context(of: container))
    }

    // 4. The slot the next token fills.
    if !isOpen {
      result = merge(result, nextSlotExpectations(boundary))
    }
    return applyLineStart(result, boundary: boundary)
  }

  /// The nodes whose last present token is the token before the position,
  /// innermost first, and the first node that extends past the position, the
  /// root if no token is before it. With a missing closing delimiter, the
  /// spine stops before the node with it.
  private func rightSpine(
    _ boundary: Boundary,
    stoppingAtMissingDelimiter: Bool
  ) -> (spine: [Syntax], container: Syntax?) {
    guard let previous = boundary.previous else {
      return ([], Syntax(boundary.next.root))
    }
    var spine: [Syntax] = []
    var node = Syntax(previous)
    while let parent = node.parent, parent.lastToken(viewMode: .sourceAccurate)?.id == previous.id {
      if stoppingAtMissingDelimiter && parent.lastToken(viewMode: .all)?.id != previous.id {
        break
      }
      spine.append(parent)
      node = parent
    }
    return (spine, node.parent)
  }

  /// The extensions of a call whose only children after the position are its
  /// trailing closures, e.g. 'foo()' in 'foo()| {}': the closures attach to
  /// what extends it, e.g. 'foo().bar {}'. Not if what's before the position,
  /// `top`, is just its callee, e.g. 'foo' of 'foo| {}', which the spine
  /// extends.
  private func extensionsBeforeTrailingClosures(
    _ container: Syntax,
    after top: Syntax,
    boundary: Boundary
  ) -> [Expectation] {
    guard isFollowedOnlyByTrailingClosures(container, boundary: boundary),
      slots(of: container)?.first(where: { !$0.isEmpty })?.raw?.id != top.raw.id
    else {
      return []
    }
    return spineExpectations(container, boundary: boundary, context: context(of: container)).filter {
      $0.kind == .extend
    }
  }

  /// Remove the starters written only at the start of a line if the position
  /// isn't at one.
  private func applyLineStart(_ expectations: [Expectation], boundary: Boundary) -> [Expectation] {
    let isLineStart = boundary.previous == nil || boundary.hasNewlineBefore
    return expectations.map { expectation in
      isLineStart ? expectation : expectation.filtering { !grammar.requiresLineStart($0) }
    }.filter { !$0.starters.isEmpty }
  }

  /// `expectations` followed by those of `atNext` for other nodes, e.g. not
  /// the element before the next statement when the statement before the
  /// position is followed by one in the same list.
  private func merge(_ expectations: [Expectation], _ atNext: [Expectation]) -> [Expectation] {
    let expectations = expectations.filter { !$0.starters.isEmpty }
    return expectations
      + atNext.filter { next in
        !expectations.contains { $0.nodeKind == next.nodeKind && $0.nodeStart == next.nodeStart }
      }
  }

  /// Whether the node is, or is in, a node held by a slot whose node ends
  /// with its line, e.g. the condition of '#if'.
  private func isInLineEndSlot(_ node: Syntax) -> Bool {
    guard !grammar.rules.lineEndSlots.isEmpty else {
      return false
    }
    var current = node
    while let parent = current.parent {
      if let property = slots(of: parent)?.first(where: { $0.raw?.id == current.raw.id })?.child.property,
        grammar.rules.lineEndSlots.contains(property)
      {
        return true
      }
      current = parent
    }
    return false
  }

  // MARK: Identifier roles

  /// The role of an identifier starter of an expectation. The identifier's
  /// node is the node with the expectation's slots, or a node one of those
  /// slots holds, e.g. the name reference in the member name slot of a member
  /// access.
  public func role(of starter: CompletionStarter, in expectation: Expectation) -> IdentifierRole? {
    guard case .identifier(let property) = starter, let owner = grammar.position(of: property)?.kind else {
      return nil
    }
    guard let site = expectation.site, case .children(let children, let slotsOwner) = expectation.witnessSource else {
      return grammar.role(of: starter, at: nil)
    }
    if owner == slotsOwner {
      return grammar.role(of: starter, at: site)
    }
    func holds(_ kind: GrammarChildKind) -> Bool {
      switch kind {
      // A node of the identifier's kind, or of its base kind, e.g. the type of
      // an attribute name.
      case .node(let nodeKind):
        return nodeKind == .kind(owner) || grammar.base(of: owner).map { nodeKind == .base($0) } ?? false
      case .choices(let choices): return choices.contains(where: holds)
      default: return false
      }
    }
    if let holder = children.first(where: { holds($0.kind) }), let property = holder.property {
      let holderSite = Site(heldBy: property, conditions: site.conditions)
      return grammar.role(of: starter, at: holderSite)
    }
    // A node further down, e.g. the name reference of the property component
    // that the component slot of a key path component holds.
    if let holder = holderSlot(of: owner, in: children, depth: 3) {
      return grammar.role(of: starter, at: Site(heldBy: holder, conditions: []))
    }
    return grammar.role(of: starter, at: nil)
  }

  /// The slot holding a node of `kind` in the nodes that `slots` hold, at most
  /// `depth` levels down.
  private func holderSlot(of kind: SyntaxKind, in slots: [GrammarSlot], depth: Int) -> AnySyntaxProperty? {
    guard depth > 0 else {
      return nil
    }
    func kinds(of slotKind: GrammarChildKind) -> [SyntaxKind] {
      switch slotKind {
      case .node(.kind(let kind)): return [kind]
      case .choices(let choices): return choices.flatMap(kinds)
      default: return []
      }
    }
    for slot in slots {
      for childKind in kinds(of: slot.kind) {
        if childKind == kind {
          return slot.property
        }
        if let layout = grammar.layout(of: childKind),
          let found = holderSlot(of: kind, in: layout.filter { !$0.isUnexpected }, depth: depth - 1)
        {
          return found
        }
      }
    }
    return nil
  }

  // MARK: Context

  /// Where the slots of `node` are: the slot holding it, or the collection
  /// it's an element of, the conditions on the node holding it, and the
  /// choices its enclosing nodes decide.
  private func site(of node: Syntax, at boundary: Boundary) -> Site {
    var held = node
    if let parent = node.parent, let parentKind = kind(of: parent), grammar.isCollection(parentKind) {
      held = parent
    }
    let conditions = holdingConditions(on: node)
    guard let holder = held.parent else {
      return Site(
        heldBy: nil,
        conditions: conditions,
        selectedChoices: selectedChoices(of: node),
        isAfterBlankLine: boundary.hasBlankLineBefore,
        isAfterNewline: boundary.hasNewlineBefore
      )
    }
    let slot = slots(of: holder)?.first(where: { $0.raw?.id == held.raw.id })
    let heldBy = slot?.child.property
    return Site(
      heldBy: heldBy,
      conditions: conditions.union(holdingConditions(on: holder)),
      selectedChoices: selectedChoices(of: node),
      isAfterBlankLine: boundary.hasBlankLineBefore,
      isAfterNewline: boundary.hasNewlineBefore
    )
  }

  /// The choices of the slots of `node` that its enclosing nodes decide, e.g.
  /// the content of a conditional compilation clause in a member block.
  private func selectedChoices(of node: Syntax) -> [AnySyntaxProperty: GrammarNodeKind] {
    guard let kind = kind(of: node) else {
      return [:]
    }
    var result: [AnySyntaxProperty: GrammarNodeKind] = [:]
    for rule in grammar.rules.choiceRules where grammar.position(of: rule.slot)?.kind == kind {
      var current: Syntax? = node
      while let candidate = current, self.kind(of: candidate) != rule.enclosing {
        current = candidate.parent
      }
      if let parentKind = current?.parent.flatMap({ self.kind(of: $0) }), let choice = rule.choices[parentKind] {
        result[rule.slot] = choice
      }
    }
    return result
  }

  /// The starters of a sequence of children of `node`.
  private func starters(
    of children: [GrammarSlot],
    in node: Syntax,
    kind: SyntaxKind,
    context: CompletionContext,
    boundary: Boundary
  ) -> Set<CompletionStarter> {
    grammar.startersOfSequence(children, owner: kind, in: context, at: site(of: node, at: boundary)).0
  }

  /// The node whose context is the position's: the first missing token
  /// between the tokens around the position, which is in the slot being
  /// written, or the innermost node containing both tokens.
  private func contextNode(_ boundary: Boundary) -> Syntax {
    if let missing = boundary.missingTokens.first {
      return Syntax(missing)
    }
    guard let previous = boundary.previous else {
      return Syntax(boundary.next)
    }
    var ancestors: Set<SyntaxIdentifier> = []
    var node: Syntax? = Syntax(previous)
    while let current = node {
      ancestors.insert(current.id)
      node = current.parent
    }
    node = Syntax(boundary.next)
    while let current = node, !ancestors.contains(current.id) {
      node = current.parent
    }
    return node ?? Syntax(boundary.next)
  }

  /// The context of `node`: the context started by the nearest slot holding
  /// it that starts one, up to a node starting a context of its own.
  private func context(of node: Syntax) -> CompletionContext {
    var current = node
    while let parent = current.parent, let kind = kind(of: parent) {
      // A slot of a node starting a context of its own can start another,
      // e.g. the statements of a code block, as in the FIRST sets.
      if let property = slots(of: parent)?.first(where: { $0.raw?.id == current.raw.id })?.child.property,
        let context = grammar.context(
          startedBy: property,
          conditions: holdingConditions(on: parent)
        )
      {
        return context
      }
      if grammar.isContextBoundary(kind) {
        return .general
      }
      current = parent
    }
    return .general
  }

  // MARK: The slot at the next token

  /// The expectations of the slot the next token fills: text written at the
  /// position can take the slot, e.g. the member name in '.|' followed by
  /// 'return obj' on the next line, which the parser reads as '.return', or
  /// in '.|x', where the text written becomes part of 'x'. What's written
  /// replaces the node in a slot that holds one node, as the C++ parser's
  /// completion token takes the identifier after it, and is inserted before
  /// an element of a collection, or as `elementAnchor` says. Where the next
  /// token is the variant's placeholder, `replacesElement`, what's written
  /// replaces the element, e.g. the operand of '1 + <#_#>', whatever separates
  /// the elements.
  private func nextSlotExpectations(
    _ boundary: Boundary,
    elementAnchor: (Syntax) -> CompletionAnchor = { .insertBefore($0) },
    replacesElement: Bool = false
  ) -> [Expectation] {
    let next = boundary.next
    guard next.tokenKind != .endOfFile, next.positionAfterSkippingLeadingTrivia >= boundary.position else {
      return []
    }
    // The innermost node that contains both the position and the next token.
    // The nodes below it start at the next token, and the slot of the one
    // directly below it is the slot the next token fills.
    var node = Syntax(next)
    while let parent = node.parent, parent.positionAfterSkippingLeadingTrivia >= boundary.position {
      node = parent
    }
    guard let parent = node.parent, let kind = kind(of: parent) else {
      return []
    }
    // Not unexpected nodes, which nothing is written into, e.g. the variant's
    // placeholder in syntax the parser doesn't take.
    guard parent.kind != .unexpectedNodes else {
      return []
    }
    // The context of the slot, which the node filling it is in.
    let context = self.context(of: node)
    if grammar.isCollection(kind) {
      // Before an element, where elements are separated by a newline, with a
      // newline on both sides.
      let hasNewlineAfter =
        boundary.position <= next.position && next.leadingTrivia.contains(where: \.isNewline)
      let isSeparatedBefore =
        boundary.hasNewlineBefore || boundary.previous == nil
        || [.leftBrace, .semicolon].contains(boundary.previous!.tokenKind)
      guard replacesElement || (grammar.isNewlineSeparated(kind) && hasNewlineAfter && isSeparatedBefore) else {
        return []
      }
      let position: ElementPosition = parent.children(viewMode: .sourceAccurate).first?.id == node.id ? .first : .later
      return [
        Expectation(
          kind: .insert,
          source: "\(grammar.name(of: kind)) element before the next token",
          starters: grammar.elementStarters(of: kind, at: position, in: context),
          nodeKind: kind,
          nodeStart: parent.position,
          anchor: elementAnchor(node),
          witnessSource: .kind(.kind(kind))
        )
      ]
    }
    // Not a slot of unexpected nodes, which nothing is written into.
    guard let slot = slots(of: parent)?.first(where: { $0.raw?.id == node.raw.id }), !slot.child.isUnexpected else {
      return []
    }
    // Not a slot of a fixed token, e.g. the '}' of '{ 1 |}': the next token is
    // already the token.
    if case .token(let choices) = slot.child.kind, !choices.contains(.token(.identifier)) {
      return []
    }
    return [
      Expectation(
        kind: .insert,
        source: "\(grammar.name(of: kind)).\(grammar.slotName(slot.child)) at the next token",
        starters: grammar.starters(of: slot.child, owner: kind, in: context, at: site(of: parent, at: boundary)),
        nodeKind: kind,
        nodeStart: parent.position,
        anchor: .replace(mergedName(at: boundary, in: node) ?? node),
        witnessSource: .children([slot.child], owner: kind),
        site: site(of: parent, at: boundary)
      )
    ]
  }

  /// The expression that a word written at the position merges with: the name
  /// reference whose name is the next token, e.g. 'b' of 'b + 1' or of 'b.c',
  /// or the expression that is just the next token, a word, e.g. 'nil', on the
  /// line of the position, where `node`, the node of the slot the next token
  /// fills, is an expression. What's written replaces it, and not `node`,
  /// which the rest of the line continues. Not e.g. the component of a key
  /// path, which the key path members replace.
  private func mergedName(at boundary: Boundary, in node: Syntax) -> Syntax? {
    let next = boundary.next
    guard node.is(ExprSyntax.self), let expression = next.parent, expression.is(ExprSyntax.self),
      !hasNewline(between: boundary.position, and: next)
    else {
      return nil
    }
    if let name = expression.as(DeclReferenceExprSyntax.self), name.baseName.id == next.id {
      return expression
    }
    let isWord: Bool
    switch next.tokenKind {
    case .identifier, .keyword, .dollarIdentifier: isWord = true
    default: isWord = false
    }
    guard isWord, expression.firstToken(viewMode: .sourceAccurate)?.id == next.id,
      expression.lastToken(viewMode: .sourceAccurate)?.id == next.id
    else {
      return nil
    }
    return expression
  }

  /// Whether the leading trivia of `token` has a newline after `position`.
  private func hasNewline(between position: AbsolutePosition, and token: TokenSyntax) -> Bool {
    var pieceStart = token.position
    for piece in token.leadingTrivia {
      if pieceStart >= position, piece.isNewline {
        return true
      }
      pieceStart += piece.sourceLength
    }
    return false
  }

  // MARK: Missing nodes

  /// Where `node` starts once text is written at the position. A node whose
  /// tokens before the position are all missing is placed after the trivia
  /// following the position, and starts at the position once written.
  private func start(of node: Syntax, at boundary: Boundary) -> AbsolutePosition {
    min(node.position, boundary.position)
  }

  /// The element of a collection whose tokens are all missing that `token` is
  /// in, if the element can be omitted.
  private func omittableMissingElement(containing token: TokenSyntax) -> Syntax? {
    var node = Syntax(token)
    while let parent = node.parent {
      if let parentKind = kind(of: parent), grammar.isCollection(parentKind) {
        guard node.tokens(viewMode: .all).allSatisfy({ $0.presence == .missing }) else {
          return nil
        }
        // The element can be omitted if the collection has other elements or
        // can be empty, e.g. not the condition of 'if'.
        let hasOtherElements = parent.children(viewMode: .sourceAccurate).contains { $0.id != node.id }
        return hasOtherElements || !grammar.isNonEmpty(parentKind) ? node : nil
      }
      node = parent
    }
    return nil
  }

  /// The empty slots right before `node` in the nodes it starts, e.g. the
  /// import kind before the missing path of 'import |': `node` has no text
  /// before the position, so the slots before it can be written first.
  private func emptySlotsBefore(_ node: Syntax, boundary: Boundary, context: CompletionContext) -> [Expectation] {
    var result: [Expectation] = []
    var current = node
    while var owner = current.parent {
      // The first element of a collection: the slots before the collection.
      if let ownerKind = kind(of: owner), grammar.isCollection(ownerKind) {
        guard owner.children(viewMode: .sourceAccurate).first?.id == current.id, let holder = owner.parent else {
          break
        }
        current = owner
        owner = holder
      }
      guard let kind = kind(of: owner), let slots = slots(of: owner),
        let index = slots.firstIndex(where: { $0.raw?.id == current.raw.id })
      else {
        break
      }
      // The other choices of the slot, which the parser decided by the missing
      // node, e.g. an optional or subscript component instead of the missing
      // property name of '\Person.'. Only for a node that is all missing, not
      // e.g. a declaration with a missing attribute name.
      if case .choices = slots[index].child.kind,
        current.tokens(viewMode: .all).allSatisfy({ $0.presence == .missing })
      {
        result.append(
          Expectation(
            kind: .missing,
            source: "\(grammar.name(of: kind)).\(grammar.slotName(slots[index].child)) for the missing node",
            starters: starters(of: [slots[index].child], in: owner, kind: kind, context: context, boundary: boundary),
            nodeKind: kind,
            nodeStart: start(of: owner, at: boundary),
            anchor: .replace(current),
            witnessSource: .children([slots[index].child], owner: kind),
            site: site(of: owner, at: boundary)
          )
        )
      }
      let before = slots[..<index].filter { !$0.child.isUnexpected }
      // Absent, not missing: a missing token before `current` is written
      // first, e.g. the missing period that has a present twin in 'foo.'.
      let empty = before.reversed().prefix(while: { $0.isAbsent }).reversed()
      if !empty.isEmpty {
        let children = empty.map(\.child)
        result.append(
          Expectation(
            kind: .missing,
            source:
              "\(grammar.name(of: kind)).\(children.map(grammar.slotName).joined(separator: ", ")) before the missing node",
            starters: starters(of: children, in: owner, kind: kind, context: context, boundary: boundary),
            nodeKind: kind,
            nodeStart: start(of: owner, at: boundary),
            anchor: .fill(owner),
            witnessSource: .children(children, owner: kind),
            site: site(of: owner, at: boundary)
          )
        )
      }
      // Further up only if nothing before `current` in `owner` has text.
      guard empty.count == before.count else {
        break
      }
      current = owner
    }
    return result
  }

  /// Whether `token` is a missing token whose present twin is the previous
  /// token, in unexpected nodes: the parser's recovery can put a present token
  /// in unexpected nodes and add a missing token of the same kind after them,
  /// e.g. the '.' of 'foo.' at the end of a line. The token is already written.
  private func isRecoveredTwin(_ token: TokenSyntax, boundary: Boundary) -> Bool {
    guard token.presence == .missing, let previous = boundary.previous else {
      return false
    }
    return previous.tokenKind == token.tokenKind && previous.parent?.kind == .unexpectedNodes
  }

  private func isRecoveredTwin(slot: Slot, in node: Syntax, boundary: Boundary) -> Bool {
    guard let raw = slot.raw,
      let token = node.children(viewMode: .all).first(where: { $0.raw.id == raw.id })?.as(TokenSyntax.self)
    else {
      return false
    }
    return isRecoveredTwin(token, boundary: boundary)
  }

  private func missingExpectations(_ boundary: Boundary, context: CompletionContext) -> [Expectation] {
    var result: [Expectation] = []
    var remaining = boundary.missingTokens[...]
    while let current = remaining.popFirst() {
      // The parser's recovery can put a present token in unexpected nodes and
      // add a missing token of the same kind after them, e.g. the '.' of 'foo.'
      // at the end of a line. The token is already written.
      guard !isRecoveredTwin(current, boundary: boundary), let parent = current.parent, let kind = kind(of: parent)
      else {
        continue
      }
      if let base = grammar.base(of: kind), grammar.rules.missingKinds.contains(kind) {
        result += missingNodeExpectations(parent, kind: kind, base: base, boundary: boundary, context: context)
      } else {
        result += missingTokenExpectations(current, in: parent, kind: kind, boundary: boundary, context: context)
      }
      // A missing token after this one can be written at the position only
      // if this one can be omitted: it's in a collection element that's all
      // missing, e.g. the argument the parser adds to 'foo('. Then the next
      // one is after the element, e.g. the ')', not the other missing tokens
      // of the element, which can't be written without this one.
      guard let element = omittableMissingElement(containing: current) else {
        break
      }
      let inElement = Set(element.tokens(viewMode: .all).map(\.id))
      remaining = remaining.drop { inElement.contains($0.id) }
    }
    return result
  }

  /// The expectations of a missing node, e.g. the expression of 'let x = |':
  /// a node written in place of it becomes part of the missing node's parent,
  /// with the starters of the slot holding it, with its restrictions, or of
  /// its base kind in a collection; and the empty slots before it.
  private func missingNodeExpectations(
    _ missing: Syntax,
    kind: SyntaxKind,
    base: GrammarBase,
    boundary: Boundary,
    context: CompletionContext
  ) -> [Expectation] {
    let owner = missing.parent ?? missing
    let ownerKind = self.kind(of: owner)
    let slot = slots(of: owner)?.first(where: { $0.raw?.id == missing.raw.id })
    let starters =
      slot.flatMap { slot in
        ownerKind.map { grammar.starters(of: slot.child, owner: $0, in: context, at: site(of: owner, at: boundary)) }
      } ?? grammar.first(of: .base(base), in: context)
    let expectation = Expectation(
      kind: .missing,
      source: "\(grammar.name(of: kind))",
      starters: starters,
      nodeKind: ownerKind ?? kind,
      nodeStart: start(of: owner, at: boundary),
      anchor: .replace(missing),
      witnessSource: slot.flatMap { slot in ownerKind.map { .children([slot.child], owner: $0) } }
        ?? .kind(.base(base)),
      site: slot == nil ? nil : site(of: owner, at: boundary)
    )
    // The empty slots before the missing node, e.g. the label of the argument
    // whose expression is missing in 'f(a: 1, |, b: 2)'.
    return [expectation] + emptySlotsBefore(missing, boundary: boundary, context: context)
  }

  /// The expectations of a missing token, e.g. the ']' of '[x, ', with the
  /// absent slots right before it, which can be written first: a slot holding
  /// missing tokens, e.g. the argument the parser adds to 'foo(', has its own
  /// expectation from them. If all the slots before it are absent, also the
  /// empty slots before its node.
  private func missingTokenExpectations(
    _ token: TokenSyntax,
    in parent: Syntax,
    kind: SyntaxKind,
    boundary: Boundary,
    context: CompletionContext
  ) -> [Expectation] {
    guard let slots = slots(of: parent), let index = slots.firstIndex(where: { $0.raw?.id == token.raw.id }) else {
      return []
    }
    let before = slots[..<index].filter { !$0.child.isUnexpected }
    let empty = slots[..<index].reversed()
      .prefix(while: { $0.isAbsent && !isRecoveredTwin(slot: $0, in: parent, boundary: boundary) }).reversed()
      .filter { !$0.child.isUnexpected }
    let children = empty.map(\.child) + [slots[index].child]
    let expectation = Expectation(
      kind: .missing,
      source: "\(grammar.name(of: kind)).\(children.map(grammar.slotName).joined(separator: ", "))",
      starters: starters(of: children, in: parent, kind: kind, context: context, boundary: boundary),
      nodeKind: kind,
      nodeStart: start(of: parent, at: boundary),
      anchor: .fill(parent),
      witnessSource: .children(children, owner: kind),
      site: site(of: parent, at: boundary)
    )
    guard empty.count == before.count else {
      return [expectation]
    }
    return [expectation] + emptySlotsBefore(parent, boundary: boundary, context: context)
  }

  // MARK: The right spine

  /// The expectations of a node that ends right before the position.
  private func spineExpectations(_ node: Syntax, boundary: Boundary, context: CompletionContext) -> [Expectation] {
    guard let kind = kind(of: node) else {
      return []
    }
    return trailingSlotExpectations(node, kind: kind, boundary: boundary, context: context)
      + extensionExpectations(node, kind: kind, boundary: boundary, context: context)
      + readingExpectations(node, kind: kind, context: context)
      + operandExpectations(node, kind: kind, context: context)
      + nextElementExpectations(node, boundary: boundary, context: context)
  }

  /// The open slots of `node` after its last child with text.
  private func trailingSlotExpectations(
    _ node: Syntax,
    kind: SyntaxKind,
    boundary: Boundary,
    context: CompletionContext
  ) -> [Expectation] {
    guard let slots = slots(of: node), let lastIndex = slots.lastIndex(where: { !$0.isEmpty }) else {
      return []
    }
    let trailing = slots[(lastIndex + 1)...].filter { $0.isEmpty && !$0.child.isUnexpected }
    let starters = starters(of: trailing.map(\.child), in: node, kind: kind, context: context, boundary: boundary)
    guard !starters.isEmpty else {
      return []
    }
    let names = trailing.map { grammar.slotName($0.child) }.joined(separator: ", ")
    return [
      Expectation(
        kind: .insert,
        source: "\(grammar.name(of: kind)) after its last child: \(names)",
        starters: starters,
        nodeKind: kind,
        nodeStart: node.position,
        anchor: .fill(node),
        witnessSource: .children(trailing.map(\.child), owner: kind),
        site: site(of: node, at: boundary)
      )
    ]
  }

  /// The wrappers of `node`, the nodes extending it.
  private func extensionExpectations(
    _ node: Syntax,
    kind: SyntaxKind,
    boundary: Boundary,
    context: CompletionContext
  ) -> [Expectation] {
    // Only if the slot holding the node accepts a wrapper of the same base
    // kind, e.g. not for the trailing closure of a call. A sequence
    // expression isn't wrapped: its last operand is. Nor is an operator in a
    // sequence, e.g. the '+' of '1 +', which an operand follows.
    guard kind != .sequenceExpr, !grammar.rules.sequenceContinuationKinds.contains(kind),
      slotAcceptsBase(of: node, kind: kind)
    else {
      return []
    }
    let wrappers = grammar.wrappers(
      of: kind,
      in: context,
      conditions: holdingConditions(on: node),
      isAfterBlankLine: boundary.hasBlankLineBefore,
      isAfterNewline: boundary.hasNewlineBefore
    )
    // An expression whose last child is an expression, e.g. 'try x', 'consume
    // x' or '-x', is an element of a sequence that continues it, 'try x + y',
    // while a postfix suffix binds to its operand, 'try x.y'. So it takes only
    // the sequence, and its operand only the postfix suffixes.
    let endsWithOperand = endsWithExpression(node)
    let isOperand = node.parent.map(endsWithExpression) ?? false
    return wrappers.filter { wrapper in
      wrapper.kind == .sequenceExpr ? !isOperand : !endsWithOperand
    }.compactMap { extensionExpectation(of: node, kind: kind, by: $0, boundary: boundary) }
  }

  /// The expectation of `node` extended by `wrapper`, if it can be written at
  /// the position.
  private func extensionExpectation(
    of node: Syntax,
    kind: SyntaxKind,
    by wrapper: CompletionGrammar.Wrapper,
    boundary: Boundary
  ) -> Expectation? {
    // A wrapper written without trivia before it, e.g. '!' in 'foo!',
    // replaces whitespace before the position.
    var replacedRange: Range<AbsolutePosition>? = nil
    if boundary.hasTriviaBefore && grammar.requiresNoTriviaBefore(wrapper: wrapper.kind) {
      guard let start = boundary.erasableTriviaStart else {
        return nil
      }
      replacedRange = start..<boundary.position
    }
    let starters =
      boundary.hasNewlineBefore
      ? wrapper.starters.subtracting(grammar.startersRequiringNoNewline(wrapper: wrapper.kind)) : wrapper.starters
    let isSequence = wrapper.kind == .sequenceExpr
    return Expectation(
      kind: .extend,
      source: "\(grammar.name(of: kind)) wrapped by \(grammar.name(of: wrapper.kind))",
      starters: starters,
      nodeKind: wrapper.kind,
      // A sequence continues the sequence the node is in, if any.
      nodeStart: isSequence ? (spineSequence(of: node) ?? node).position : node.position,
      anchor: .wrap(node),
      witnessSource: isSequence ? .sequenceContinuation : .children(wrapper.slots, owner: wrapper.kind),
      replacedRange: replacedRange
    )
  }

  /// The other kinds `node` can be read as, e.g. a tuple type as the
  /// parameters of a function type.
  private func readingExpectations(_ node: Syntax, kind: SyntaxKind, context: CompletionContext) -> [Expectation] {
    grammar.readings(of: kind).map { reading in
      let (starters, _) = grammar.startersOfSequence(reading.slots, owner: reading.kind, in: context, at: .anywhere)
      return Expectation(
        kind: .extend,
        source: "\(grammar.name(of: kind)) read as \(grammar.name(of: reading.kind))",
        starters: starters,
        nodeKind: reading.kind,
        nodeStart: node.position,
        anchor: .wrap(node),
        witnessSource: .children(reading.slots, owner: reading.kind)
      )
    }
  }

  /// The operand of an operator in a sequence expression, if the operand is
  /// written, e.g. after '=' in 'a = |b': text written at the position is the
  /// start of the operand, a type after 'as' and 'is', and an expression after
  /// other operators. Without the operand, the parser adds a missing one,
  /// which the walk handles first.
  private func operandExpectations(_ node: Syntax, kind: SyntaxKind, context: CompletionContext) -> [Expectation] {
    guard grammar.rules.sequenceContinuationKinds.contains(kind), let parent = node.parent, parent.kind == .exprList,
      let operand = parent.children(viewMode: .sourceAccurate).first(where: { $0.position >= node.endPosition })
    else {
      return []
    }
    let operandKind: GrammarNodeKind =
      kind == .unresolvedAsExpr || kind == .unresolvedIsExpr ? .base(.type) : .base(.expr)
    return [
      Expectation(
        kind: .insert,
        source: "\(grammar.name(of: kind)) operand at the next token",
        starters: grammar.first(of: operandKind, in: context),
        nodeKind: .exprList,
        nodeStart: parent.position,
        anchor: .insertBefore(operand),
        witnessSource: .kind(operandKind)
      )
    ]
  }

  /// The next element of the collection `node` is an element of. Statements
  /// and members are separated by a newline or ';'. Not for an operand of a
  /// sequence expression, which the sequence continues.
  private func nextElementExpectations(
    _ node: Syntax,
    boundary: Boundary,
    context: CompletionContext
  ) -> [Expectation] {
    guard let parent = node.parent, let parentKind = self.kind(of: parent), grammar.isCollection(parentKind),
      sequence(withOperand: node) == nil,
      !(grammar.isNewlineSeparated(parentKind) && !boundary.hasNewlineBefore
        && boundary.previous?.tokenKind != .semicolon)
    else {
      return []
    }
    var starters = grammar.elementStarters(of: parentKind, at: .later, in: context)
    // In a collection with separators, the next element needs the separator
    // after the current one first, e.g. a ',' or the '.' of an import path.
    if let separator = slots(of: node)?.first(where: { grammar.separator(of: $0.child) != nil }), separator.isEmpty,
      let token = grammar.separator(of: separator.child)
    {
      starters = [.token(token)]
    }
    return [
      Expectation(
        kind: .insert,
        source: "\(grammar.name(of: parentKind)) next element",
        starters: starters,
        nodeKind: parentKind,
        nodeStart: parent.position,
        anchor: .insertAfter(node),
        witnessSource: .kind(.kind(parentKind))
      )
    ]
  }

  /// The sequence expression `node` is an operand of.
  private func sequence(withOperand node: Syntax) -> Syntax? {
    guard let list = node.parent, list.kind == .exprList, let sequence = list.parent, sequence.kind == .sequenceExpr
    else {
      return nil
    }
    return sequence
  }

  /// The sequence expression that continues `node`: the one it's an operand
  /// of, or the one whose last operand it's on the right spine of, e.g. for
  /// the call in 'try x.f()', which 'try' covers with the rest of the
  /// sequence.
  private func spineSequence(of node: Syntax) -> Syntax? {
    if let sequence = sequence(withOperand: node) {
      return sequence
    }
    let last = node.lastToken(viewMode: .sourceAccurate)?.id
    var current = node
    while let parent = current.parent, parent.lastToken(viewMode: .sourceAccurate)?.id == last {
      if parent.kind == .exprList, let sequence = parent.parent, sequence.kind == .sequenceExpr {
        return sequence
      }
      current = parent
    }
    return nil
  }

  // MARK: The container

  /// The expectations of the first node that extends past the position: its
  /// empty slots between the child before the position and the child after it.
  private func containerExpectations(
    container: Syntax,
    boundary: Boundary,
    context: CompletionContext
  ) -> [Expectation] {
    guard let kind = kind(of: container), let slots = slots(of: container) else {
      return []
    }
    let position = boundary.previous?.endPositionBeforeTrailingTrivia ?? container.position
    var children: [GrammarSlot] = []
    for slot in slots where !slot.child.isUnexpected {
      // The child containing `previous`, and the ones before it.
      if slot.start < position || (slot.end <= position && !slot.isEmpty) {
        continue
      }
      // A missing token whose twin is written before the position, e.g. the
      // '.' of 'items. map', which the parser puts in unexpected nodes.
      if slot.isEmpty && isRecoveredTwin(slot: slot, in: container, boundary: boundary) {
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
    let starters = starters(of: children, in: container, kind: kind, context: context, boundary: boundary)
    let names = children.map(grammar.slotName).joined(separator: ", ")
    return [
      Expectation(
        kind: .insert,
        source: "\(grammar.name(of: kind)) slots: \(names)",
        starters: starters,
        nodeKind: kind,
        nodeStart: container.position,
        anchor: .fill(container),
        witnessSource: .children(children, owner: kind),
        site: site(of: container, at: boundary)
      )
    ]
  }

  // MARK: Helpers

  /// Whether the slot holding `node` in its parent accepts any node of the base
  /// kind of `kind`.
  private func slotAcceptsBase(of node: Syntax, kind: SyntaxKind) -> Bool {
    guard let base = grammar.base(of: kind), let parent = node.parent else {
      return false
    }
    guard let slot = slots(of: parent)?.first(where: { $0.raw?.id == node.raw.id }) else {
      // A collection element: the collection's element kinds.
      if let parentKind = self.kind(of: parent), let elements = grammar.elements(of: parentKind) {
        return elements.contains(.base(base))
      }
      return false
    }
    return accepts(slot.child.kind, base: base)
  }

  private func accepts(_ slotKind: GrammarChildKind, base: GrammarBase) -> Bool {
    switch slotKind {
    case .node(let kind):
      return kind == .base(base)
    case .choices(let choices):
      return choices.contains { accepts($0, base: base) }
    default:
      return false
    }
  }

  private func kind(of node: Syntax) -> SyntaxKind? {
    return grammar.contains(node.kind) ? node.kind : nil
  }

  private func slots(of node: Syntax) -> [Slot]? {
    guard let kind = kind(of: node), let layout = grammar.layout(of: kind),
      let rawChildren = node.raw.layoutView?.children, rawChildren.count == layout.count
    else {
      return nil
    }
    var position = node.position
    var result: [Slot] = []
    for (child, raw) in zip(layout, rawChildren) {
      let end = position.advanced(by: Int(raw?.byteLength ?? 0))
      result.append(Slot(child: child, raw: raw, start: position, end: end))
      position = end
    }
    return result
  }
}

/// The conditions of the annotations that hold on a node.
func holdingConditions(on node: Syntax) -> Set<CompletionCondition> {
  Set(CompletionCondition.allCases.filter { $0.holds(on: node) })
}

extension CompletionGrammar {
  /// A description of a slot for the source of an expectation.
  func slotName(_ slot: GrammarSlot) -> String {
    slot.property.map(describe) ?? "unexpected nodes"
  }

  /// Whether the slot is a trailing comma, which separates the elements of a
  /// collection.
  /// The token separating an element of a collection from the next one, if
  /// the slot holds it: a trailing ',' or the '.' after an import path
  /// component.
  func separator(of slot: GrammarSlot) -> RawTokenKind? {
    guard slot.isOptional, case .token(let choices) = slot.kind else {
      return nil
    }
    switch choices {
    case [.token(.comma)]: return .comma
    case [.token(.period), .token(.colonColon)]: return .period
    default: return nil
    }
  }

  func name(of kind: SyntaxKind) -> String { "\(kind.syntaxNodeType)" }
  func requiresLineStart(_ starter: CompletionStarter) -> Bool { rules.lineStartStarters.contains(starter) }
  func isContextBoundary(_ kind: SyntaxKind) -> Bool { rules.contextBoundaries.contains(kind) }
  func isNewlineSeparated(_ kind: SyntaxKind) -> Bool { rules.newlineSeparatedKinds.contains(kind) }
  func isNonEmpty(_ kind: SyntaxKind) -> Bool { rules.nonEmptyKinds.contains(kind) }
  func requiresNoTriviaBefore(wrapper kind: SyntaxKind) -> Bool { rules.noTriviaWrappers.contains(kind) }
  func startersRequiringNoNewline(wrapper kind: SyntaxKind) -> Set<CompletionStarter> {
    rules.noNewlineStarters[kind] ?? []
  }
}
