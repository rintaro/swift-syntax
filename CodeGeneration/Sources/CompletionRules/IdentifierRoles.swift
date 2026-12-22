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

// The roles of identifier slots. The grammar has an identifier token in many
// slots, and what completion offers for one depends on what the identifier
// does there: refer to a value found by unqualified lookup, to a member of a
// base, to a label of the callee, or name a new declaration, which offers
// nothing but override and conformance completion. A slot's role can depend on
// the slot holding its node, e.g. a name reference as a member name, like the
// restrictions of starters. Every identifier slot of the grammar has a role,
// which creating the grammar checks.

import SyntaxSupport

public enum IdentifierRole: Hashable, CustomStringConvertible {
  /// Values found by unqualified lookup: locals, members of `self`, globals.
  case valueReference
  /// Members of the type of the base.
  case memberReference
  /// Members of the contextual type, e.g. `.foo`.
  case implicitMemberReference
  /// Members of the root or value type of a key path.
  case keyPathMemberReference
  /// Types found by unqualified lookup.
  case typeReference
  /// Member types of the base type.
  case memberTypeReference
  /// Attributes, property wrappers and attached macros.
  case attributeName
  /// Freestanding macros.
  case macroReference
  /// Modules.
  case moduleReference
  /// Argument labels of the callee.
  case argumentLabel
  /// Labels of the additional trailing closures of the callee.
  case trailingClosureLabel
  /// Labels of the enclosing statements.
  case statementLabelReference
  /// Precedence groups.
  case precedenceGroupReference
  /// Parameters of the enclosing declaration.
  case parameterReference
  /// Platform names, e.g. in an availability condition.
  case platformName
  /// Contextual words that the grammar spells as identifiers.
  case word(Set<String>)
  /// A new name: nothing to look up; override and conformance completion
  /// where the declaration is in a type.
  case declarationName
  /// No contribution: placeholders and free text.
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

private func role(_ kind: SyntaxNodeKind, _ child: String, _ role: IdentifierRole) -> Annotation {
  .identifierRole(SlotName(kind, child), role, heldBy: nil)
}

public let identifierRoleAnnotations: [Annotation] =
  [
    // Name references, by the slot holding them.
    role(.declReferenceExpr, "baseName", .valueReference),
    .identifierRole(
      SlotName(.declReferenceExpr, "baseName"),
      .memberReference,
      heldBy: SlotName(.memberAccessExpr, "declName")
    ),
    .identifierRole(
      SlotName(.declReferenceExpr, "baseName"),
      .implicitMemberReference,
      heldBy: SlotName(.memberAccessExpr, "declName"),
      when: .memberAccessWithoutBase
    ),
    .identifierRole(
      SlotName(.declReferenceExpr, "baseName"),
      .keyPathMemberReference,
      heldBy: SlotName(.keyPathPropertyComponent, "declName")
    ),
    role(.closureCapture, "name", .valueReference),

    // Types.
    role(.identifierType, "name", .typeReference),
    .identifierRole(SlotName(.identifierType, "name"), .attributeName, heldBy: SlotName(.attribute, "attributeName")),
    role(.memberType, "name", .memberTypeReference),

    // Other references.
    role(.moduleSelector, "moduleName", .moduleReference),
    role(.importPathComponent, "name", .moduleReference),
    role(._canImportExpr, "importPath", .moduleReference),
    role(.macroExpansionExpr, "macroName", .macroReference),
    role(.macroExpansionDecl, "macroName", .macroReference),
    role(.labeledExpr, "label", .argumentLabel),
    role(.multipleTrailingClosureElement, "label", .trailingClosureLabel),
    role(.breakStmt, "label", .statementLabelReference),
    role(.continueStmt, "label", .statementLabelReference),
    role(.precedenceGroupName, "name", .precedenceGroupReference),
    role(.operatorPrecedenceAndTypes, "precedenceGroup", .precedenceGroupReference),
    role(.differentiabilityArgument, "argument", .parameterReference),

    // Contextual words.
    role(.platformVersion, "platform", .platformName),
    // A platform without a version, e.g. 'iOSApplicationExtension'; the choice
    // "token" of the argument.
    role(.availabilityArgument, "token", .platformName),
    role(.declModifierDetail, "detail", .word(["set"])),
    role(.fileDefaultDecl, "modifier", .word([])),
    role(.documentationAttributeArgument, "token", .none),

    // Placeholders.
    role(.editorPlaceholderDecl, "placeholder", .none),
    role(.editorPlaceholderExpr, "placeholder", .none),
  ]
  + [SyntaxNodeKind.missingDecl, .missingExpr, .missingPattern, .missingStmt, .missing, .missingType].map {
    role($0, "placeholder", .none)
  }
  // New names.
  + [
    (SyntaxNodeKind.actorDecl, "name"), (.associatedTypeDecl, "name"), (.classDecl, "name"), (.enumDecl, "name"),
    (.functionDecl, "name"), (.macroDecl, "name"), (.precedenceGroupDecl, "name"), (.protocolDecl, "name"),
    (.structDecl, "name"), (.typeAliasDecl, "name"), (.enumCaseElement, "name"), (.genericParameter, "name"),
    (.primaryAssociatedType, "name"), (.accessorParameters, "name"), (.closureShorthandParameter, "name"),
    (.closureParameter, "firstName"), (.closureParameter, "secondName"), (.enumCaseParameter, "firstName"),
    (.enumCaseParameter, "secondName"), (.functionParameter, "firstName"), (.functionParameter, "secondName"),
    (.tupleTypeElement, "firstName"), (.tupleTypeElement, "secondName"), (.tuplePatternElement, "label"),
    (.labeledStmt, "label"), (.identifierPattern, "identifier"),
  ].map { role($0.0, $0.1, .declarationName) }
