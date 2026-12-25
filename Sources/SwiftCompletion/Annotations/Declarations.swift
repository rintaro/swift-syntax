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

// Annotations for declarations, checked with swift-parser-cli:
//
// - `DeclModifierSyntax.name` allows `actor`, `reasync`, `sending` and
//   `yielding`, but the parser doesn't take them as declaration modifiers
//   anywhere. It takes the other modifiers on any declaration, in a type, a
//   function body and at the top level alike; which declarations a modifier
//   applies to is decided later.
// - The modifiers of an accessor are only those changing how it accesses
//   `self`: `mutating`, `nonmutating`, `consuming`, `borrowing`,
//   `__consuming`, and `yielding`.
// - The binding specifiers `_mutating` and `_consuming` of a variable
//   declaration and of a binding pattern aren't parsed, nor the accessors
//   `read` and `modify`, which are behind an experimental feature in the
//   parser but not in the grammar. `_borrowing` and `borrowing` bind only in
//   a matching pattern, and an optional binding is introduced by `let` or
//   `var`.

@_spi(Compiler) @_spi(ExperimentalLanguageFeatures) @_spi(RawSyntax) import SwiftSyntax

private let modifierName = RestrictedSlot(DeclModifierSyntax.layout[.name])

let declarationAnnotations: [Annotation] = [
  // 'actor', 'reasync', 'sending' and 'yielding' are choices of the grammar,
  // but never declaration modifiers in the parser. The other modifiers are
  // parsed on any declaration, in any context.
  .restrictedStarters(
    modifierName,
    heldBy: nil,
    .excluding([.keyword(.actor), .keyword(.reasync), .keyword(.sending), .keyword(.yielding)])
  ),
  // An accessor only has the modifiers about how it accesses 'self', and
  // 'yielding', which is behind an experimental feature in the compiler.
  .restrictedStarters(
    modifierName,
    heldBy: AccessorDeclSyntax.layout[.modifiers],
    .only([
      .keyword(.mutating), .keyword(.nonmutating), .keyword(.consuming), .keyword(.borrowing),
      .keyword(.__consuming), .keyword(.yielding),
    ])
  ),
  .policy([
    .restrictedStarters(modifierName, heldBy: AccessorDeclSyntax.layout[.modifiers], .excluding([.keyword(.yielding)]))
  ]),
  // A parameter's modifiers are '_const' and 'isolated', which the parser
  // takes before the name of a function, closure or enum case parameter.
  .restrictedStarters(
    modifierName,
    heldBy: FunctionParameterSyntax.layout[.modifiers],
    .only([.keyword(._const), .keyword(.isolated)])
  ),
  .restrictedStarters(
    modifierName,
    heldBy: ClosureParameterSyntax.layout[.modifiers],
    .only([.keyword(._const), .keyword(.isolated)])
  ),
  .restrictedStarters(
    modifierName,
    heldBy: EnumCaseParameterSyntax.layout[.modifiers],
    .only([.keyword(._const), .keyword(.isolated)])
  ),
  // The 'read' and 'modify' accessors are behind an experimental feature in
  // the parser, not in the grammar.
  .restrictedStarters(
    RestrictedSlot(AccessorDeclSyntax.layout[.accessorSpecifier]),
    heldBy: nil,
    .excluding([.keyword(.read), .keyword(.modify)])
  ),
  // The 'borrow' and 'mutate' accessors are behind experimental features in
  // the compiler, and the address accessors are internal, like the
  // underscored ones.
  .policy([
    .restrictedStarters(
      RestrictedSlot(AccessorDeclSyntax.layout[.accessorSpecifier]),
      heldBy: nil,
      .excluding([
        .keyword(.mutate), .keyword(.borrow), .keyword(.unsafeAddress), .keyword(.unsafeMutableAddress),
        .keyword(.addressWithOwner), .keyword(.addressWithNativeOwner), .keyword(.mutableAddressWithOwner),
        .keyword(.mutableAddressWithNativeOwner),
      ])
    )
  ]),
  // The parser makes the name of an operator function a binary operator
  // token, whether it's a prefix, postfix or infix operator.
  .restrictedStarters(
    RestrictedSlot(FunctionDeclSyntax.layout[.name]),
    heldBy: nil,
    .excluding([.token(.prefixOperator), .token(.postfixOperator)])
  ),
  // An import path component is a name. An operator is only the declaration
  // of a scoped import, 'import func Swift::==': after '.', the operator is
  // written together with the '.'.
  .restrictedStarters(
    RestrictedSlot(ImportPathComponentSyntax.layout[.name]),
    heldBy: nil,
    .excluding([.token(.binaryOperator), .token(.prefixOperator), .token(.postfixOperator)]),
    unless: .scopedImportDeclaration
  ),
  .restrictedStarters(
    RestrictedSlot(ImportPathComponentSyntax.layout[.name]),
    heldBy: nil,
    .excluding([.token(.prefixOperator), .token(.postfixOperator)]),
    when: .scopedImportDeclaration
  ),
  // '::' only separates the module of a scoped import from the declaration,
  // 'import func Foo::bar'.
  .restrictedStarters(
    RestrictedSlot(ImportPathComponentSyntax.layout[.trailingPeriod]),
    heldBy: nil,
    .excluding([.token(.colonColon)]),
    unless: .scopedImportModule
  ),
  // The declarations that the compiler takes only at the file scope aren't
  // members: imports, extensions, precedence groups, operators, macros and
  // file defaults. 'infix' declares an operator; 'prefix' and 'postfix' are
  // also modifiers of an operator function.
  .policy([
    .restrictedStarters(
      RestrictedSlot(MemberBlockItemSyntax.layout[.decl]),
      heldBy: nil,
      .excluding([
        .keyword(.import), .keyword(.extension), .keyword(.precedencegroup), .keyword(.macro), .keyword(.default),
        .keyword(.infix),
      ])
    )
  ]),
  // After attributes or modifiers, an item is a declaration, and not a
  // directive, which takes neither.
  .restrictedStarters(
    RestrictedSlot(MemberBlockItemSyntax.layout[.decl]),
    heldBy: nil,
    .excluding([.token(.poundSourceLocation)]),
    when: .missingDeclarationAfterAttributesOrModifiers
  ),
  .restrictedStarters(
    RestrictedSlot(CodeBlockItemSyntax.layout[.item], choice: .base(.decl)),
    heldBy: nil,
    .excluding([.token(.poundSourceLocation)]),
    when: .missingDeclarationAfterAttributesOrModifiers
  ),
  .restrictedStarters(
    RestrictedSlot(CodeBlockItemSyntax.layout[.item], choice: .base(.stmt)),
    heldBy: nil,
    .only([]),
    when: .missingDeclarationAfterAttributesOrModifiers
  ),
  .restrictedStarters(
    RestrictedSlot(CodeBlockItemSyntax.layout[.item], choice: .base(.expr)),
    heldBy: nil,
    .only([]),
    when: .missingDeclarationAfterAttributesOrModifiers
  ),
  // After modifiers, there are no attributes, which come before them, nor
  // '#if', which only holds attributes there.
  .restrictedStarters(
    RestrictedSlot(MemberBlockItemSyntax.layout[.decl]),
    heldBy: nil,
    .excluding([.token(.atSign), .token(.poundIf)]),
    when: .missingDeclarationAfterModifiers
  ),
  .restrictedStarters(
    RestrictedSlot(CodeBlockItemSyntax.layout[.item], choice: .base(.decl)),
    heldBy: nil,
    .excluding([.token(.atSign), .token(.poundIf)]),
    when: .missingDeclarationAfterModifiers
  ),
  // The binding specifiers '_mutating' and '_consuming' aren't parsed.
  .restrictedStarters(
    RestrictedSlot(VariableDeclSyntax.layout[.bindingSpecifier]),
    heldBy: nil,
    .excluding([.keyword(._mutating), .keyword(._consuming)])
  ),
  // 'inout' binds a reference with an experimental feature in the compiler.
  .policy([
    .restrictedStarters(
      RestrictedSlot(VariableDeclSyntax.layout[.bindingSpecifier]),
      heldBy: nil,
      .excluding([.keyword(.inout)])
    )
  ]),
  // The pattern of a binding doesn't bind again: the compiler rejects
  // 'var let x' and 'var (let x, y)'.
  .policy([
    .restrictedStarters(
      RestrictedSlot(PatternBindingSyntax.layout[.pattern]),
      heldBy: nil,
      .excluding([.keyword(.let), .keyword(.var), .keyword(.inout)])
    )
  ]),
  // Nor in a binding pattern.
  .restrictedStarters(
    RestrictedSlot(ValueBindingPatternSyntax.layout[.bindingSpecifier]),
    heldBy: nil,
    .excluding([.keyword(._mutating), .keyword(._consuming)])
  ),
  // '_borrowing' and 'borrowing' bind only in a matching pattern,
  // 'case _borrowing x': in 'let (borrowing x)' and 'for borrowing x', they
  // are names.
  .restrictedStarters(
    RestrictedSlot(ValueBindingPatternSyntax.layout[.bindingSpecifier]),
    heldBy: nil,
    .excluding([.keyword(._borrowing), .keyword(.borrowing)]),
    in: [.general, .localStatements, .coroutineAccessorStatements]
  ),
  // An optional binding is introduced by 'let' or 'var': in 'if inout x = y',
  // the parser expects a 'let' before 'inout x', and the underscored
  // specifiers are names.
  .restrictedStarters(
    RestrictedSlot(OptionalBindingConditionSyntax.layout[.bindingSpecifier]),
    heldBy: nil,
    .excluding([.keyword(.inout), .keyword(._mutating), .keyword(._borrowing), .keyword(._consuming)])
  ),
]
