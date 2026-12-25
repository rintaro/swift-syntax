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

// Annotations: the facts about the language that the grammar of the syntax
// nodes doesn't state, because it's context free and accepts more than the
// parser. They narrow what completion derives from the grammar, where they are
// attached: a node kind, a slot, or a slot held by another slot. They are
// data, grouped by topic in the files next to this one.

@_spi(Compiler) @_spi(ExperimentalLanguageFeatures) @_spi(RawSyntax) import SwiftSyntax

/// A slot, or one choice of a slot with node choices, which a restriction of
/// starters is attached to.
// 'AnySyntaxProperty' is a node kind and a layout index; SwiftSyntax doesn't
// declare it 'Sendable' yet.
extension AnySyntaxProperty: @unchecked Sendable {}

struct RestrictedSlot: Hashable, Sendable {
  let property: AnySyntaxProperty
  let choice: GrammarNodeKind?

  init(_ property: AnySyntaxProperty, choice: GrammarNodeKind? = nil) {
    self.property = property
    self.choice = choice
  }
}

/// Why node kinds don't start a node of their base kind.
enum KindClass: Hashable, Sendable {
  /// Only exist after operator folding, which the parser never produces.
  case foldedOnly
  /// Only appear between the operands of a sequence expression, which they
  /// continue.
  case sequenceOnly
  /// Only produced by the parser's recovery.
  case recoveryOnly
  /// Only appear in a specific construct.
  case contextOnly
  /// Only wrap a node, though the grammar has the wrapped node as optional.
  case wrapperOnly
  /// Start a node of their base kind only in the context.
  case onlyIn(CompletionContext)
}

/// How an annotation restricts the starters of a slot.
enum Restriction: Sendable {
  /// The starters that aren't valid.
  case excluding(Set<CompletionStarter>)
  /// The only starters that are valid.
  case only(Set<CompletionStarter>)
}

/// A rule about the trivia before a starter or a slot.
enum LayoutRule: Sendable {
  /// The slots of a wrapper after the wrapped node follow it without trivia,
  /// e.g. a postfix '!'.
  case noTriviaBefore(wrappers: Set<SyntaxKind>)
  /// The starters of the wrappers' slots after the wrapped node don't follow a
  /// newline, e.g. a call's '(', which starts a tuple on the next line.
  case noNewlineBefore(wrappers: Set<SyntaxKind>, starters: Set<CompletionStarter>)
  /// The slots aren't offered after a blank line, e.g. a trailing closure,
  /// which the parser takes but diagnoses as separated from its callee.
  case notAfterBlankLine(slots: Set<AnySyntaxProperty>)
  /// The slots aren't offered after a newline where the condition holds on
  /// the node with them, e.g. the accessor block of a binding with an
  /// initializer, where '{' on the next line starts a closure.
  case notAfterNewline(slots: Set<AnySyntaxProperty>, when: CompletionCondition)
  /// The wrappers aren't offered after a blank line, e.g. a sequence
  /// continuing an expression with an operator, which the parser takes, but
  /// which is more likely the start of something else.
  case wrappersNotAfterBlankLine(Set<SyntaxKind>)
  /// The wrappers aren't offered after a newline, e.g. a member access
  /// continuing the expression on the previous line, which the parser takes,
  /// but which is more likely the start of something else.
  case wrappersNotAfterNewline(Set<SyntaxKind>)
  /// The starters are written only at the start of a line.
  case lineStart(Set<CompletionStarter>)
  /// The elements of the collections are separated by a newline or ';'.
  case newlineSeparated(Set<SyntaxKind>)
  /// The node in each of the slots ends with its line: nothing in it is
  /// extended or continued after a newline.
  case lineEnd(slots: Set<AnySyntaxProperty>)
}

enum Annotation: Sendable {
  /// The kinds don't start a node of their base kind, for the reason given.
  case kinds([SyntaxKind], KindClass)
  /// Restricts the starters of a slot where the node with the slot is held by
  /// the slot `heldBy`, or by any slot without restrictions of its own if
  /// `nil`; an element of a collection is held by the slot holding the
  /// collection. If given, only in the contexts, and where the condition holds
  /// on the node with the slot or on the node holding it.
  case restrictedStarters(
    RestrictedSlot,
    heldBy: AnySyntaxProperty?,
    Restriction,
    when: CompletionCondition? = nil,
    unless: CompletionCondition? = nil,
    in: Set<CompletionContext>? = nil
  )
  /// The choice of a slot with node choices, by the kind of the parent of the
  /// nearest enclosing node of the kind `enclosing`.
  case choiceByEnclosing(AnySyntaxProperty, enclosing: SyntaxKind, [SyntaxKind: GrammarNodeKind])
  /// The role of an identifier slot where its node is held by the slot
  /// `heldBy`, or by any slot without a role of its own if `nil`, and where
  /// the condition holds on the node holding it, if given.
  case identifierRole(
    AnySyntaxProperty,
    IdentifierRole,
    heldBy: AnySyntaxProperty? = nil,
    when: CompletionCondition? = nil
  )
  /// A node of the kind, followed by more text, is read as a node of the other
  /// kind with the same tokens up to its slot `after`, e.g. a tuple type
  /// followed by '->' as the parameters of a function type.
  case readAs(SyntaxKind, as: SyntaxKind, after: AnySyntaxProperty)
  /// The wrapper only wraps nodes of the kinds, and not where the condition
  /// holds on the wrapped node, if given.
  case wraps(SyntaxKind, only: Set<SyntaxKind>, unless: CompletionCondition? = nil)
  /// Restricts the starters of a wrapper, or of any wrapper if `nil`, where
  /// it wraps a node of the kinds, if given, and where the condition holds on
  /// the wrapped node, if given.
  case wrappedStarters(
    SyntaxKind?,
    Restriction,
    wrapping: Set<SyntaxKind>? = nil,
    when: CompletionCondition? = nil
  )
  /// Starters a slot accepts in addition to those of its kind, each the whole
  /// node.
  case additionalStarters(AnySyntaxProperty, Set<CompletionStarter>)
  /// The starters of the first element of a collection, and of the others.
  case elementStarters(SyntaxKind, first: Set<CompletionStarter>, later: Set<CompletionStarter>)
  /// A slot can be present only if the earlier slot of the same node is.
  case requires(AnySyntaxProperty, earlier: AnySyntaxProperty)
  /// The collections have at least one element.
  case nonEmpty(Set<SyntaxKind>)
  case layout(LayoutRule)
  /// The slots that start the context, where the condition holds on the node
  /// holding the slot, if given. The kinds start a context of their own.
  case contextSlots(CompletionContext, [(AnySyntaxProperty, CompletionCondition?)], boundaries: Set<SyntaxKind>)
  /// Annotations that leave out what the parser takes: what the compiler
  /// rejects later, e.g. a 'deinit' in a function, or what completion doesn't
  /// offer, e.g. 'some' at the start of an expression. Recall, which measures
  /// the grammar against the parser, doesn't apply them.
  indirect case policy([Annotation])
}

extension Array where Element == Annotation {
  /// The annotations with those of a policy in place of it, or without them.
  func flattened(appliesPolicy: Bool) -> [Annotation] {
    flatMap { annotation -> [Annotation] in
      if case .policy(let annotations) = annotation {
        return appliesPolicy ? annotations.flattened(appliesPolicy: true) : []
      }
      return [annotation]
    }
  }
}

/// All annotations.
let allAnnotations: [Annotation] =
  generalAnnotations + conditionalCompilationAnnotations + patternAnnotations + nameReferenceAnnotations
  + declarationAnnotations + statementAnnotations + expressionAnnotations + identifierRoleAnnotations

/// Annotations that aren't about a specific construct.
private let generalAnnotations: [Annotation] = [
  // Only operator folding produces these; the parser produces a sequence
  // expression with unresolved elements instead.
  .kinds([.infixOperatorExpr, .asExpr, .isExpr, .ternaryExpr], .foldedOnly),
  // These continue the operand before them in a sequence expression; they
  // don't start an expression.
  .kinds(
    [.binaryOperatorExpr, .assignmentExpr, .unresolvedTernaryExpr, .unresolvedAsExpr, .unresolvedIsExpr, .arrowExpr],
    .sequenceOnly
  ),
  // Only the parser's recovery produces these. Unexpected code can start with
  // any token.
  .kinds(
    [.unexpectedCodeDecl, .missingDecl, .missingExpr, .missingStmt, .missingPattern, .missingType, .missing],
    .recoveryOnly
  ),
  // Accessors only appear in an accessor block, and 'class' as a type only in
  // the inheritance clause of a protocol.
  .kinds([.accessorDecl, .classRestrictionType], .contextOnly),

  // Additional trailing closures follow a trailing closure, though the grammar
  // has both as optional.
  .requires(
    FunctionCallExprSyntax.layout[.additionalTrailingClosures],
    earlier: FunctionCallExprSyntax.layout[.trailingClosure]
  ),
  .requires(
    SubscriptCallExprSyntax.layout[.additionalTrailingClosures],
    earlier: SubscriptCallExprSyntax.layout[.trailingClosure]
  ),
  .requires(
    MacroExpansionExprSyntax.layout[.additionalTrailingClosures],
    earlier: MacroExpansionExprSyntax.layout[.trailingClosure]
  ),
  .requires(
    MacroExpansionDeclSyntax.layout[.additionalTrailingClosures],
    earlier: MacroExpansionDeclSyntax.layout[.trailingClosure]
  ),
  // The body of an 'else' follows 'else': 'if a {} if b {}' is two
  // statements, and 'if a {} {}' no 'else'.
  .requires(IfExprSyntax.layout[.elseBody], earlier: IfExprSyntax.layout[.elseKeyword]),
  // A type follows ':': '{ (x Int) in }' and '<T P>' aren't a closure
  // parameter's type or a generic parameter's constraint.
  .requires(ClosureParameterSyntax.layout[.type], earlier: ClosureParameterSyntax.layout[.colon]),
  .requires(GenericParameterSyntax.layout[.inheritedType], earlier: GenericParameterSyntax.layout[.colon]),
  // In '@derivative(of: foo.get, wrt: x)', the accessor follows '.' and the
  // parameters ','.
  .requires(
    DerivativeAttributeArgumentsSyntax.layout[.accessorSpecifier],
    earlier: DerivativeAttributeArgumentsSyntax.layout[.period]
  ),
  .requires(
    DerivativeAttributeArgumentsSyntax.layout[.arguments],
    earlier: DerivativeAttributeArgumentsSyntax.layout[.comma]
  ),

  // 'defaultsToEmpty' in the grammar is set only for attributes, modifiers and
  // the like, e.g. not for arguments, which can be empty, so it doesn't tell
  // these apart.
  .nonEmpty([
    .conditionElementList, .patternBindingList, .genericRequirementList, .inheritedTypeList,
    .genericParameterList, .genericArgumentList, .switchCaseItemList, .enumCaseElementList,
    .compositionTypeElementList, .importPathComponentList, .exprList, .primaryAssociatedTypeList,
    .precedenceGroupNameList, .availabilityArgumentList, .declModifierList,
  ]),

  // 'value (1)', 'value [1]', 'value <Int>' and 'value { 1 }' are a call, a
  // subscript, generic arguments and a trailing closure; after a newline,
  // '(1)' and '[1]' are a tuple and an array, while '<Int>' and '{ 1 }' still
  // extend 'value'. 'value !' and 'value ?.x' are operators.
  .layout(.noTriviaBefore(wrappers: [.forceUnwrapExpr, .optionalChainingExpr, .postfixOperatorExpr])),
  .layout(
    .noNewlineBefore(
      wrappers: [.functionCallExpr, .subscriptCallExpr],
      starters: [.token(.leftParen), .token(.leftSquare)]
    )
  ),
  // The parser takes generic arguments on the next line, 'foo⏎<Int>()', but
  // like the arguments of a call, they're offered on the same line only.
  .layout(.noNewlineBefore(wrappers: [.genericSpecializationExpr], starters: [.token(.leftAngle)])),
  .layout(.newlineSeparated([.codeBlockItemList, .memberBlockItemList])),
  // 'foo()⏎⏎{ 1 }': "braces here form a trailing closure separated from its
  // callee by multiple newlines".
  .layout(
    .notAfterBlankLine(slots: [
      FunctionCallExprSyntax.layout[.trailingClosure], FunctionCallExprSyntax.layout[.additionalTrailingClosures],
      SubscriptCallExprSyntax.layout[.trailingClosure], SubscriptCallExprSyntax.layout[.additionalTrailingClosures],
      MacroExpansionExprSyntax.layout[.trailingClosure], MacroExpansionExprSyntax.layout[.additionalTrailingClosures],
      MacroExpansionDeclSyntax.layout[.trailingClosure], MacroExpansionDeclSyntax.layout[.additionalTrailingClosures],
    ])
  ),
  // After an initializer, '{' on the next line is a closure unless an
  // observer follows it, 'let x = 1⏎{ ... }': the accessor block is offered on
  // the same line only. Without an initializer, it's an accessor block on the
  // next line too, 'var x: Int⏎{ get }'.
  .layout(.notAfterNewline(slots: [PatternBindingSyntax.layout[.accessorBlock]], when: .bindingWithInitializer)),
  // 'foo()⏎.bar' and 'foo()⏎+ 1' continue 'foo()', but on the next line, a
  // member or an operator is more likely the start of something else, and
  // completion doesn't offer to continue the previous line; after a '.'
  // written on the next line, the member name is offered.
  .layout(.wrappersNotAfterNewline([.memberAccessExpr, .sequenceExpr])),
  // After a blank line, a postfix '#if', which starts on the next line, is
  // more likely the start of something else.
  .layout(.wrappersNotAfterBlankLine([.postfixIfConfigExpr])),
  // A ';' after a statement or a member separates it from the next one on the
  // same line, which completion doesn't offer to write.
  .restrictedStarters(
    RestrictedSlot(CodeBlockItemSyntax.layout[.semicolon]),
    heldBy: nil,
    .excluding([.token(.semicolon)])
  ),
  .restrictedStarters(
    RestrictedSlot(MemberBlockItemSyntax.layout[.semicolon]),
    heldBy: nil,
    .excluding([.token(.semicolon)])
  ),
]

// MARK: Compiled annotations

/// The annotations, by what they are attached to.
struct CompiledAnnotations {
  struct StarterRule {
    let heldBy: AnySyntaxProperty?
    let restriction: Restriction
    let condition: CompletionCondition?
    /// A condition where the rule doesn't apply, which doesn't hold where no
    /// node is known, e.g. in the derivation of FIRST.
    let exception: CompletionCondition?
    let contexts: Set<CompletionContext>?
  }

  struct WrappedStarterRule {
    let wrapper: SyntaxKind?
    let restriction: Restriction
    let wrapping: Set<SyntaxKind>?
    let condition: CompletionCondition?
  }

  struct RoleRule {
    let heldBy: AnySyntaxProperty?
    let role: IdentifierRole
    let condition: CompletionCondition?
  }

  var kindClasses: [SyntaxKind: KindClass] = [:]
  var sequenceContinuationKinds: [SyntaxKind] = []
  var starterRules: [RestrictedSlot: [StarterRule]] = [:]
  /// The slots that hold a node with restricted starters of their own.
  var holdersWithRestrictions: Set<AnySyntaxProperty> = []
  var roleRules: [AnySyntaxProperty: [RoleRule]] = [:]
  var choiceRules: [(slot: AnySyntaxProperty, enclosing: SyntaxKind, choices: [SyntaxKind: GrammarNodeKind])] = []
  var readings: [SyntaxKind: [(kind: SyntaxKind, after: AnySyntaxProperty)]] = [:]
  var wrapperRules: [SyntaxKind: (only: Set<SyntaxKind>, unless: CompletionCondition?)] = [:]
  var additionalStarters: [AnySyntaxProperty: Set<CompletionStarter>] = [:]
  var elementStarters: [SyntaxKind: (first: Set<CompletionStarter>, later: Set<CompletionStarter>)] = [:]
  var prerequisites: [AnySyntaxProperty: AnySyntaxProperty] = [:]
  var nonEmptyKinds: Set<SyntaxKind> = []
  var noTriviaWrappers: Set<SyntaxKind> = []
  var noNewlineStarters: [SyntaxKind: Set<CompletionStarter>] = [:]
  var notAfterBlankLineSlots: Set<AnySyntaxProperty> = []
  var notAfterNewlineSlots: [AnySyntaxProperty: CompletionCondition] = [:]
  var notAfterBlankLineWrappers: Set<SyntaxKind> = []
  var notAfterNewlineWrappers: Set<SyntaxKind> = []
  var lineStartStarters: Set<CompletionStarter> = []
  var newlineSeparatedKinds: Set<SyntaxKind> = []
  var wrappedStarterRules: [WrappedStarterRule] = []
  var lineEndSlots: Set<AnySyntaxProperty> = []
  var contextSlots: [(context: CompletionContext, slot: AnySyntaxProperty, condition: CompletionCondition?)] = []
  var contextBoundaries: Set<SyntaxKind> = []

  /// The kinds the parser creates for a missing node of a base kind.
  var missingKinds: Set<SyntaxKind> {
    Set(kindClasses.filter { $0.value == .recoveryOnly && $0.key != .unexpectedCodeDecl }.keys)
  }

  init(_ annotations: [Annotation]) {
    for annotation in annotations {
      switch annotation {
      case .kinds(let kinds, let kindClass):
        for kind in kinds where kindClasses[kind] == nil {
          kindClasses[kind] = kindClass
        }
        if kindClass == .sequenceOnly {
          sequenceContinuationKinds += kinds
        }
      case .restrictedStarters(let slot, let heldBy, let restriction, let condition, let exception, let contexts):
        starterRules[slot, default: []].append(
          StarterRule(
            heldBy: heldBy,
            restriction: restriction,
            condition: condition,
            exception: exception,
            contexts: contexts
          )
        )
        if let heldBy {
          holdersWithRestrictions.insert(heldBy)
        }
      case .choiceByEnclosing(let slot, let enclosing, let choices):
        choiceRules.append((slot, enclosing, choices))
      case .identifierRole(let slot, let role, let heldBy, let condition):
        roleRules[slot, default: []].append(RoleRule(heldBy: heldBy, role: role, condition: condition))
      case .readAs(let kind, let other, let after):
        readings[kind, default: []].append((other, after))
      case .wraps(let wrapper, let only, let condition):
        wrapperRules[wrapper] = (only, condition)
      case .wrappedStarters(let wrapper, let restriction, let wrapping, let condition):
        wrappedStarterRules.append(
          WrappedStarterRule(wrapper: wrapper, restriction: restriction, wrapping: wrapping, condition: condition)
        )
      case .additionalStarters(let slot, let starters):
        additionalStarters[slot, default: []].formUnion(starters)
      case .elementStarters(let kind, let first, let later):
        elementStarters[kind] = (first, later)
      case .requires(let slot, let earlier):
        prerequisites[slot] = earlier
      case .nonEmpty(let kinds):
        nonEmptyKinds.formUnion(kinds)
      case .layout(.noTriviaBefore(let wrappers)):
        noTriviaWrappers.formUnion(wrappers)
      case .layout(.noNewlineBefore(let wrappers, let starters)):
        for wrapper in wrappers {
          noNewlineStarters[wrapper, default: []].formUnion(starters)
        }
      case .layout(.notAfterBlankLine(let slots)):
        notAfterBlankLineSlots.formUnion(slots)
      case .layout(.notAfterNewline(let slots, let condition)):
        for slot in slots {
          notAfterNewlineSlots[slot] = condition
        }
      case .layout(.wrappersNotAfterBlankLine(let wrappers)):
        notAfterBlankLineWrappers.formUnion(wrappers)
      case .layout(.wrappersNotAfterNewline(let wrappers)):
        notAfterNewlineWrappers.formUnion(wrappers)
      case .layout(.lineStart(let starters)):
        lineStartStarters.formUnion(starters)
      case .layout(.newlineSeparated(let kinds)):
        newlineSeparatedKinds.formUnion(kinds)
      case .layout(.lineEnd(let slots)):
        lineEndSlots.formUnion(slots)
      case .contextSlots(let context, let slots, let boundaries):
        contextSlots += slots.map { (context, $0.0, $0.1) }
        contextBoundaries.formUnion(boundaries)
      case .policy:
        preconditionFailure("the annotations of a policy are flattened before")
      }
    }
  }
}
