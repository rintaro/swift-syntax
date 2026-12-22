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
//   parser but not in the grammar.
// - An editor placeholder is spelled `<#x#>`, though it's an identifier
//   token.

import SyntaxSupport

private let modifierName = SlotName(.declModifier, "name")

public let declarationAnnotations: [Annotation] = [
  .restrictedStarters(
    modifierName,
    heldBy: nil,
    .excluding([.keyword("actor"), .keyword("reasync"), .keyword("sending"), .keyword("yielding")])
  ),
  .restrictedStarters(
    modifierName,
    heldBy: SlotName(.accessorDecl, "modifiers"),
    .only([
      .keyword("mutating"), .keyword("nonmutating"), .keyword("consuming"), .keyword("borrowing"),
      .keyword("__consuming"), .keyword("yielding"),
    ])
  ),
  .restrictedStarters(
    SlotName(.accessorDecl, "accessorSpecifier"),
    heldBy: nil,
    .excluding([.keyword("read"), .keyword("modify")])
  ),
  .witness(
    .editorPlaceholderDecl,
    .identifier(owner: .editorPlaceholderDecl, child: "placeholder"),
    ["<#x#>"]
  ),
  .witness(
    .editorPlaceholderExpr,
    .identifier(owner: .editorPlaceholderExpr, child: "placeholder"),
    ["<#x#>"]
  ),
  .restrictedStarters(
    SlotName(.variableDecl, "bindingSpecifier"),
    heldBy: nil,
    .excluding([.keyword("_mutating"), .keyword("_consuming")])
  ),
  .restrictedStarters(
    SlotName(.valueBindingPattern, "bindingSpecifier"),
    heldBy: nil,
    .excluding([.keyword("_mutating"), .keyword("_consuming")])
  ),
]
