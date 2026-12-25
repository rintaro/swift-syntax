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

// Checks of the annotations against the grammar: the parts that the types of
// the annotations don't check, e.g. that an excluded starter is one the slot
// has, or that every identifier slot has a role.

@_spi(Compiler) @_spi(ExperimentalLanguageFeatures) @_spi(RawSyntax) import SwiftSyntax

extension CompletionGrammar {
  /// The problems of the annotations, empty if there are none.
  func validate(_ annotations: [Annotation] = allAnnotations) -> [String] {
    let annotations = annotations.flattened(appliesPolicy: true)
    var problems: [String] = []

    func slot(_ property: AnySyntaxProperty) -> GrammarSlot? {
      guard let position = position(of: property) else {
        return nil
      }
      return layout(of: position.kind)?[position.index]
    }
    func check(_ property: AnySyntaxProperty) {
      if slot(property) == nil {
        problems.append("\(property) isn't a slot of the grammar")
      }
    }
    func checkCollection(_ kind: SyntaxKind) {
      if !isCollection(kind) {
        problems.append("\(kind.syntaxNodeType) isn't a collection")
      }
    }
    func hasIdentifier(_ kind: GrammarChildKind) -> Bool {
      switch kind {
      case .token(let choices): return choices.contains(.token(.identifier))
      case .choices(let choices): return choices.contains(where: hasIdentifier)
      default: return false
      }
    }

    var classes: [SyntaxKind: KindClass] = [:]
    var defaultRoles: Set<AnySyntaxProperty> = []
    for annotation in annotations {
      switch annotation {
      case .kinds(let kinds, let kindClass):
        for kind in kinds {
          if let existing = classes[kind], existing != kindClass {
            problems.append("\(kind.syntaxNodeType) is in two kind classes")
          }
          classes[kind] = kindClass
        }
      case .restrictedStarters(let restricted, let heldBy, let restriction, _, _, _):
        heldBy.map(check)
        guard let slot = slot(restricted.property), let position = position(of: restricted.property) else {
          problems.append("\(restricted.property) isn't a slot of the grammar")
          continue
        }
        var slotKind = slot.kind
        if let choice = restricted.choice {
          guard case .choices(let choices) = slot.kind, let chosen = choices.first(where: { $0.choiceKind == choice })
          else {
            problems.append("\(describe(restricted.property)) has no choice \(choice)")
            continue
          }
          slotKind = chosen
        }
        let site = Site(heldBy: nil, conditions: [], appliesRestrictions: false)
        let all = CompletionContext.allCases.reduce(into: Set<CompletionStarter>()) {
          $0.formUnion(
            starters(of: GrammarSlot(restricted.property, slotKind), owner: position.kind, in: $1, at: site)
          )
        }
        let starters: Set<CompletionStarter>
        switch restriction {
        case .excluding(let excluded): starters = excluded
        case .only(let allowed): starters = allowed
        }
        for starter in starters.subtracting(all) {
          problems.append("\(describe(restricted.property)) has no starter \(starter)")
        }
      case .choiceByEnclosing(let property, let enclosing, let choices):
        guard case .choices(let slotChoices) = slot(property)?.kind else {
          problems.append("\(describe(property)) has no node choices")
          continue
        }
        if !contains(enclosing) {
          problems.append("\(enclosing.syntaxNodeType) isn't a node kind of the grammar")
        }
        for choice in choices.values where !slotChoices.contains(where: { $0.choiceKind == choice }) {
          problems.append("\(describe(property)) has no choice \(choice)")
        }
      case .identifierRole(let property, _, let heldBy, let condition):
        heldBy.map(check)
        guard let slot = slot(property), hasIdentifier(slot.kind) else {
          problems.append("\(describe(property)) isn't an identifier slot")
          continue
        }
        if heldBy == nil && condition == nil {
          defaultRoles.insert(property)
        }
      case .readAs(let kind, let other, let after):
        if !contains(kind) {
          problems.append("\(kind.syntaxNodeType) isn't a node kind of the grammar")
        }
        if position(of: after)?.kind != other {
          problems.append("\(describe(after)) isn't a slot of \(other.syntaxNodeType)")
        }
      case .wraps(let wrapper, let only, _):
        for kind in [wrapper] + Array(only) where !contains(kind) {
          problems.append("\(kind.syntaxNodeType) isn't a node kind of the grammar")
        }
      case .wrappedStarters(let wrapper, _, let wrapping, _):
        for kind in [wrapper].compactMap({ $0 }) + Array(wrapping ?? []) where !contains(kind) {
          problems.append("\(kind.syntaxNodeType) isn't a node kind of the grammar")
        }
      case .additionalStarters(let property, _):
        check(property)
      case .elementStarters(let kind, _, _):
        checkCollection(kind)
      case .requires(let property, let earlier):
        guard let slotPosition = position(of: property), let earlierPosition = position(of: earlier),
          slotPosition.kind == earlierPosition.kind, earlierPosition.index < slotPosition.index
        else {
          problems.append("\(describe(earlier)) isn't before \(describe(property)) in the same node")
          continue
        }
      case .nonEmpty(let kinds), .layout(.newlineSeparated(let kinds)):
        kinds.forEach(checkCollection)
      case .layout(.notAfterBlankLine(let slots)), .layout(.lineEnd(let slots)),
        .layout(.notAfterNewline(let slots, _)):
        slots.forEach(check)
      case .layout(.wrappersNotAfterBlankLine(let wrappers)), .layout(.wrappersNotAfterNewline(let wrappers)):
        for kind in wrappers where !contains(kind) {
          problems.append("\(kind.syntaxNodeType) isn't a node kind of the grammar")
        }
      case .layout(.noTriviaBefore), .layout(.noNewlineBefore), .layout(.lineStart):
        break
      case .contextSlots(_, let slots, _):
        slots.map(\.0).forEach(check)
      case .policy:
        preconditionFailure("the annotations of a policy are flattened before")
      }
    }

    // Every identifier slot has a role for any holder.
    for kind in kinds {
      for slot in layout(of: kind) ?? [] where !slot.isExperimental {
        if let property = slot.property, hasIdentifier(slot.kind), !defaultRoles.contains(property) {
          problems.append("\(describe(property)) has no identifier role")
        }
      }
    }
    return problems
  }
}
