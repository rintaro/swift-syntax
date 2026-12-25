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
// which the tests check.

@_spi(Compiler) @_spi(ExperimentalLanguageFeatures) @_spi(RawSyntax) import SwiftSyntax

@_spi(Experimental) public enum IdentifierRole: Hashable, Sendable, CustomStringConvertible {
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
  /// Modules to import, e.g. in an import path or `canImport`.
  case moduleReference
  /// Imported modules, which qualify the name after them, e.g. 'Swift' in
  /// 'Swift::print'.
  case moduleSelectorReference
  /// Declarations of the module before it in an import with a kind, e.g.
  /// 'bar' in 'import func Foo.bar' or 'import func Foo::bar'.
  case importedDeclarationReference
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
    case .moduleSelectorReference: return "module selector reference"
    case .importedDeclarationReference: return "imported declaration reference"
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

private let baseName = DeclReferenceExprSyntax.layout[.baseName]

let identifierRoleAnnotations: [Annotation] = [
  // Name references, by the slot holding them.
  // A name as an expression is looked up unqualified.
  .identifierRole(baseName, .valueReference),
  // As a member name, it's a member of the base.
  .identifierRole(baseName, .memberReference, heldBy: MemberAccessExprSyntax.layout[.declName]),
  // Without a base, '.foo', a member of the contextual type.
  .identifierRole(
    baseName,
    .implicitMemberReference,
    heldBy: MemberAccessExprSyntax.layout[.declName],
    when: .memberAccessWithoutBase
  ),
  // In a key path, a member of its root or value type.
  .identifierRole(baseName, .keyPathMemberReference, heldBy: KeyPathPropertyComponentSyntax.layout[.declName]),
  // A capture, '[x]', refers to a value.
  .identifierRole(ClosureCaptureSyntax.layout[.name], .valueReference),

  // Types.
  // A type name is looked up unqualified.
  .identifierRole(IdentifierTypeSyntax.layout[.name], .typeReference),
  // As the name of an attribute: an attribute, a property wrapper or an
  // attached macro.
  .identifierRole(IdentifierTypeSyntax.layout[.name], .attributeName, heldBy: AttributeSyntax.layout[.attributeName]),
  // 'A.B', a member type of the base type.
  .identifierRole(MemberTypeSyntax.layout[.name], .memberTypeReference),

  // Other references.
  // 'Swift::Int', an imported module qualifying the name after it.
  .identifierRole(ModuleSelectorSyntax.layout[.moduleName], .moduleSelectorReference),
  // 'import Swift', 'canImport(Swift)', a module to import.
  .identifierRole(ImportPathComponentSyntax.layout[.name], .moduleReference),
  // After the module of an import with a kind, a declaration of the module.
  .identifierRole(ImportPathComponentSyntax.layout[.name], .importedDeclarationReference, when: .importedDeclaration),
  .identifierRole(CanImportExprSyntax.layout[.importPath], .moduleReference),
  // '#m', a freestanding macro.
  .identifierRole(MacroExpansionExprSyntax.layout[.macroName], .macroReference),
  .identifierRole(MacroExpansionDeclSyntax.layout[.macroName], .macroReference),
  // Labels of the arguments and of additional trailing closures of the callee.
  .identifierRole(LabeledExprSyntax.layout[.label], .argumentLabel),
  .identifierRole(MultipleTrailingClosureElementSyntax.layout[.label], .trailingClosureLabel),
  // 'break outer', a label of an enclosing statement.
  .identifierRole(BreakStmtSyntax.layout[.label], .statementLabelReference),
  .identifierRole(ContinueStmtSyntax.layout[.label], .statementLabelReference),
  // 'higherThan: AdditionPrecedence', 'infix operator +++: AdditionPrecedence'.
  .identifierRole(PrecedenceGroupNameSyntax.layout[.name], .precedenceGroupReference),
  .identifierRole(OperatorPrecedenceAndTypesSyntax.layout[.precedenceGroup], .precedenceGroupReference),
  // '@differentiable(wrt: x)', a parameter of the declaration.
  .identifierRole(DifferentiabilityArgumentSyntax.layout[.argument], .parameterReference),

  // Contextual words.
  // '#available(macOS 15, *)'.
  .identifierRole(PlatformVersionSyntax.layout[.platform], .platformName),
  // A platform without a version, e.g. 'iOSApplicationExtension'.
  .identifierRole(AvailabilityArgumentSyntax.layout[.argument], .platformName),
  // 'private(set)'.
  .identifierRole(DeclModifierDetailSyntax.layout[.detail], .word(["set"])),
  // 'default nonisolated', the modifier of a file default declaration; its
  // other specifiers are attributes, 'default @MainActor'.
  .identifierRole(FileDefaultDeclSyntax.layout[.specifier], .word(["nonisolated"])),
  // The value of a documentation attribute argument, free text.
  .identifierRole(DocumentationAttributeArgumentSyntax.layout[.value], .none),

  // Placeholders.
  // Placeholders and missing nodes have nothing to offer.
  .identifierRole(EditorPlaceholderDeclSyntax.layout[.placeholder], .none),
  .identifierRole(EditorPlaceholderExprSyntax.layout[.placeholder], .none),
  .identifierRole(MissingDeclSyntax.layout[.placeholder], .none),
  .identifierRole(MissingExprSyntax.layout[.placeholder], .none),
  .identifierRole(MissingPatternSyntax.layout[.placeholder], .none),
  .identifierRole(MissingStmtSyntax.layout[.placeholder], .none),
  .identifierRole(MissingSyntax.layout[.placeholder], .none),
  .identifierRole(MissingTypeSyntax.layout[.placeholder], .none),

  // New names.
  // Names of new declarations, parameters, generic parameters, tuple elements,
  // statement labels and pattern bindings: nothing to look up.
  .identifierRole(ActorDeclSyntax.layout[.name], .declarationName),
  .identifierRole(AssociatedTypeDeclSyntax.layout[.name], .declarationName),
  .identifierRole(ClassDeclSyntax.layout[.name], .declarationName),
  .identifierRole(EnumDeclSyntax.layout[.name], .declarationName),
  .identifierRole(FunctionDeclSyntax.layout[.name], .declarationName),
  .identifierRole(MacroDeclSyntax.layout[.name], .declarationName),
  .identifierRole(PrecedenceGroupDeclSyntax.layout[.name], .declarationName),
  .identifierRole(ProtocolDeclSyntax.layout[.name], .declarationName),
  .identifierRole(StructDeclSyntax.layout[.name], .declarationName),
  .identifierRole(TypeAliasDeclSyntax.layout[.name], .declarationName),
  .identifierRole(EnumCaseElementSyntax.layout[.name], .declarationName),
  .identifierRole(GenericParameterSyntax.layout[.name], .declarationName),
  .identifierRole(PrimaryAssociatedTypeSyntax.layout[.name], .declarationName),
  .identifierRole(AccessorParametersSyntax.layout[.name], .declarationName),
  .identifierRole(ClosureShorthandParameterSyntax.layout[.name], .declarationName),
  .identifierRole(ClosureParameterSyntax.layout[.firstName], .declarationName),
  .identifierRole(ClosureParameterSyntax.layout[.secondName], .declarationName),
  .identifierRole(EnumCaseParameterSyntax.layout[.firstName], .declarationName),
  .identifierRole(EnumCaseParameterSyntax.layout[.secondName], .declarationName),
  .identifierRole(FunctionParameterSyntax.layout[.firstName], .declarationName),
  .identifierRole(FunctionParameterSyntax.layout[.secondName], .declarationName),
  .identifierRole(TupleTypeElementSyntax.layout[.firstName], .declarationName),
  .identifierRole(TupleTypeElementSyntax.layout[.secondName], .declarationName),
  .identifierRole(TuplePatternElementSyntax.layout[.label], .declarationName),
  .identifierRole(LabeledStmtSyntax.layout[.label], .declarationName),
  .identifierRole(IdentifierPatternSyntax.layout[.identifier], .declarationName),
]
