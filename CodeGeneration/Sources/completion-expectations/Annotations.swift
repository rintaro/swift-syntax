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

// Annotations: the facts about the language that the grammar in SyntaxSupport
// doesn't state, because it's context free and more permissive than the
// parser. They are data, grouped by topic in the files next to this one, and
// `Grammar` compiles them into its tables. The walk, the witnesses and the
// oracle only query `Grammar`.

import SwiftSyntax
import SyntaxSupport

/// A child of a node kind, e.g. `MemberAccessExprSyntax.declName`.
struct SlotName: Hashable, CustomStringConvertible {
  let kind: SyntaxNodeKind
  let child: String

  init(_ kind: SyntaxNodeKind, _ child: String) {
    self.kind = kind
    self.child = child
  }

  var description: String { "\(kind.syntaxType).\(child)" }
}

/// A context that changes which node kinds can start a node of their base
/// kind. Each context has its own FIRST table.
enum Context: Hashable, CaseIterable {
  /// Anywhere not in a more specific context.
  case general
  /// A matching pattern, e.g. after 'case'.
  case matchingPattern
}

/// A condition on a node in the tree, for annotations that depend on more than
/// the slot, e.g. whether a member access has a base. For the starters of a
/// slot, it's checked on the node with the slot and on the node holding it.
enum Condition: Hashable, CaseIterable {
  /// A member access without a base, e.g. '.foo'.
  case memberAccessWithoutBase
  /// A 'for' statement with 'case'.
  case forWithCase
  /// A conditional compilation clause with '#else'.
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

/// Why node kinds don't start a node of their base kind.
enum KindClass: Hashable {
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
  case onlyIn(Context)
}

/// A rule about the trivia before a starter or a slot.
enum LayoutRule {
  /// The slot of a wrapper after the wrapped node follows it without trivia,
  /// e.g. a postfix '!'.
  case noTriviaBefore(wrappers: Set<SyntaxNodeKind>)
  /// The starters of the wrappers' slot after the wrapped node don't follow a
  /// newline, e.g. a call's '(', which starts a tuple on the next line.
  case noNewlineBefore(wrappers: Set<SyntaxNodeKind>, starters: Set<Starter>)
  /// The slots aren't offered after a blank line, e.g. a trailing closure,
  /// which the parser takes but diagnoses as separated from its callee.
  case notAfterBlankLine(slots: Set<SlotName>)
  /// The starters are written only at the start of a line.
  case lineStart(Set<Starter>)
  /// The elements of the collections are separated by a newline or ';'.
  case newlineSeparated(Set<SyntaxNodeKind>)
}

/// How an annotation restricts the starters of a slot.
enum Restriction {
  /// The starters that aren't valid.
  case excluding(Set<Starter>)
  /// The only starters that are valid.
  case only(Set<Starter>)
}

enum Annotation {
  /// The kinds, in order, don't start a node of their base kind, for the
  /// reason given.
  case kinds([SyntaxNodeKind], KindClass)
  /// Restricts the starters of a slot where the node with the slot is held by
  /// the slot `heldBy`, or by any slot without restrictions of its own if
  /// `nil`; an element of a collection is held by the slot holding the
  /// collection. If given, only in the context, and where the condition holds
  /// on the node with the slot or on the node holding it.
  case restrictedStarters(
    SlotName,
    heldBy: SlotName?,
    Restriction,
    when: Condition? = nil,
    in: Context? = nil
  )
  /// The role of an identifier slot where its node is held by the slot
  /// `heldBy`, or by any slot without a role of its own if `nil`, and where
  /// the condition holds on the node holding it, if given.
  case identifierRole(SlotName, IdentifierRole, heldBy: SlotName?, when: Condition? = nil)
  /// A node of the kind, followed by more text, is read as a node of the
  /// other kind with the same tokens up to its child `after`, e.g. a tuple
  /// type followed by '->' as the parameters of a function type.
  case readAs(SyntaxNodeKind, as: SyntaxNodeKind, after: String)
  /// The wrapper only wraps nodes of the kinds, and not where the condition
  /// holds on the wrapped node, if given.
  case wraps(SyntaxNodeKind, only: Set<SyntaxNodeKind>, unless: Condition? = nil)
  /// The choice of a slot with node choices, by the kind of the parent of the
  /// nearest enclosing node of the kind `enclosing`.
  case choiceByEnclosing(SlotName, enclosing: SyntaxNodeKind, [SyntaxNodeKind: String])
  /// Starters a slot accepts in addition to those of its kind, each the whole
  /// node, with alternative witnesses where the witness depends on the text
  /// after the position.
  case additionalStarters(SlotName, [Starter: [[String]]])
  /// The starters of the first element of a collection, and of the others.
  case elementStarters(SyntaxNodeKind, first: Set<Starter>, later: Set<Starter>)
  /// A child, by name in any node, can be present only if the earlier child is.
  case requires(child: String, earlier: String)
  /// The collections have at least one element.
  case nonEmpty(Set<SyntaxNodeKind>)
  case layout(LayoutRule)
  /// The witness of a starter beginning a node of the kind, with "\n" where
  /// the parser needs a line break.
  case witness(SyntaxNodeKind, Starter, [String])
  /// The slots that start the context, where the condition holds on the node
  /// holding the slot, if given. The kinds start a context of their own.
  case contextSlots(Context, [(SlotName, Condition?)], boundaries: Set<SyntaxNodeKind>)
}

/// All annotations.
let allAnnotations: [Annotation] =
  generalAnnotations + conditionalCompilationAnnotations + patternAnnotations + nameReferenceAnnotations
  + declarationAnnotations + statementAnnotations + expressionAnnotations + identifierRoleAnnotations

/// Annotations that aren't about a specific construct.
private let generalAnnotations: [Annotation] = [
  .kinds([.infixOperatorExpr, .asExpr, .isExpr, .ternaryExpr], .foldedOnly),
  .kinds(
    [.binaryOperatorExpr, .assignmentExpr, .unresolvedTernaryExpr, .unresolvedAsExpr, .unresolvedIsExpr, .arrowExpr],
    .sequenceOnly
  ),
  .kinds(
    [.unexpectedCodeDecl, .missingDecl, .missingExpr, .missingStmt, .missingPattern, .missingType, .missing],
    .recoveryOnly
  ),
  // Accessors only appear in an accessor block, and 'class' as a type only in
  // the inheritance clause of a protocol.
  .kinds([.accessorDecl, .classRestrictionType], .contextOnly),

  .requires(child: "additionalTrailingClosures", earlier: "trailingClosure"),

  // 'defaultsToEmpty' in the grammar is set only for attributes, modifiers and
  // the like, e.g. not for arguments, which can be empty, so it doesn't tell
  // these apart.
  .nonEmpty([
    .conditionElementList, .patternBindingList, .genericRequirementList, .inheritedTypeList,
    .genericParameterList, .genericArgumentList, .switchCaseItemList, .enumCaseElementList,
    .compositionTypeElementList, .importPathComponentList, .exprList, .primaryAssociatedTypeList,
    .precedenceGroupNameList, .availabilityArgumentList, .declModifierList,
  ]),

  // Checked with swift-parser-cli: 'value (1)', 'value [1]', 'value <Int>' and
  // 'value { 1 }' are a call, a subscript, generic arguments and a trailing
  // closure; after a newline, '(1)' and '[1]' are a tuple and an array, while
  // '<Int>' and '{ 1 }' still extend 'value'. 'value !' and 'value ?.x' are
  // operators.
  .layout(.noTriviaBefore(wrappers: [.forceUnwrapExpr, .optionalChainingExpr, .postfixOperatorExpr])),
  .layout(
    .noNewlineBefore(wrappers: [.functionCallExpr, .subscriptCallExpr], starters: [.token("("), .token("[")])
  ),
  .layout(.newlineSeparated([.codeBlockItemList, .memberBlockItemList])),
  // 'foo()⏎⏎{ 1 }': "braces here form a trailing closure separated from its
  // callee by multiple newlines".
  .layout(
    .notAfterBlankLine(
      slots: Set(
        [SyntaxNodeKind.functionCallExpr, .subscriptCallExpr, .macroExpansionExpr, .macroExpansionDecl].flatMap {
          [SlotName($0, "trailingClosure"), SlotName($0, "additionalTrailingClosures")]
        }
      )
    )
  ),
]
