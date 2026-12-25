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

// Contributions: what completion offers at a position, consolidated from the
// expectations independently of the grammar positions they come from. Each
// semantic contribution has an anchor, where the compiler puts a hole to
// answer it, e.g. a hole whose base is 'foo.bar()' for its members after it.
// Keywords from all expectations merge into one set.

@_spi(Compiler) @_spi(ExperimentalLanguageFeatures) @_spi(RawSyntax) import SwiftSyntax

/// Where in the tree text written at the position goes, and how the compiler
/// puts a hole there.
@_spi(Experimental) public enum CompletionAnchor: Hashable, CustomStringConvertible {
  /// Fill the empty slots of the node at the position, e.g. the arguments of
  /// the call in 'foo(|)'.
  case fill(Syntax)
  /// Replace a missing node, e.g. the missing expression of 'let x = |'.
  case replace(Syntax)
  /// Insert a node before the node, e.g. a statement before the next one.
  case insertBefore(Syntax)
  /// Insert an element of a collection after the element, e.g. a statement
  /// after the one before the position.
  case insertAfter(Syntax)
  /// A hole whose base is the node, in place of the node, e.g. 'foo.bar()'
  /// for its members after it.
  case wrap(Syntax)

  /// The node of the anchor.
  public var node: Syntax {
    switch self {
    case .fill(let node), .replace(let node), .insertBefore(let node), .insertAfter(let node), .wrap(let node):
      return node
    }
  }

  public var description: String {
    let node = "\(node.kind.syntaxNodeType)@\(node.positionAfterSkippingLeadingTrivia.utf8Offset)"
    switch self {
    case .fill: return "fill \(node)"
    case .replace: return "replace \(node)"
    case .insertBefore: return "insert before \(node)"
    case .insertAfter: return "insert after \(node)"
    case .wrap: return "wrap \(node)"
    }
  }
}

/// A semantic contribution: what it looks up, and where.
@_spi(Experimental) public struct Contribution: Hashable, CustomStringConvertible {
  public enum Kind: Hashable, CustomStringConvertible {
    /// Declarations found by unqualified lookup of a reference role: values,
    /// types, macros, attributes, modules, precedence groups, statement
    /// labels, parameters, platforms.
    case lookup(IdentifierRole)
    /// Members of the type of `base`, after a '.' or as a member name. As a
    /// member name, they include the keywords spelling one, e.g. `self`, and
    /// `init` of a metatype, which the type decides.
    case members(base: Syntax)
    /// Members of the contextual type, e.g. after '.' without a base,
    /// including the keywords spelling one, e.g. `.init`.
    case implicitMembers
    /// Members of the root or value type of a key path, including the
    /// keywords spelling one, e.g. `\.self`.
    case keyPathMembers
    /// Member types of the type `base`.
    case memberTypes(base: Syntax)
    /// Operators continuing the expression `base`.
    case operators(base: Syntax)
    /// Argument and trailing closure labels of the call, inside its argument
    /// list or after it: a function call, a subscript, a macro expansion, an
    /// attribute or an interpolation.
    case callArguments(call: Syntax)
    /// Call patterns of `callee`, e.g. '(x: Int)' after 'foo'.
    case callPattern(callee: Syntax)
    /// Subscript patterns of `base`, e.g. '[index]' after 'array'.
    case subscriptPattern(base: Syntax)
    /// Overrides and conformances of the members of the type `decl`.
    case overrides(decl: Syntax)
    /// Contextual words that the grammar spells as identifiers.
    case words(Set<String>)

    /// The position of the kind in the order of the contributions of one
    /// expectation: the order the kinds are declared in, and lookups by the
    /// order the roles are declared in.
    var rank: Int {
      switch self {
      case .lookup(let role): return Self.lookupRoles.firstIndex(of: role) ?? Self.lookupRoles.count
      case .members: return 100
      case .implicitMembers: return 101
      case .keyPathMembers: return 102
      case .memberTypes: return 103
      case .operators: return 104
      case .callArguments: return 105
      case .callPattern: return 106
      case .subscriptPattern: return 107
      case .overrides: return 108
      case .words: return 109
      }
    }

    /// The roles of lookups, in the order they're declared in.
    private static let lookupRoles: [IdentifierRole] = [
      .valueReference, .typeReference, .attributeName, .macroReference, .moduleReference, .moduleSelectorReference,
      .statementLabelReference,
      .precedenceGroupReference, .parameterReference, .platformName,
    ]

    public var description: String {
      func describe(_ node: Syntax) -> String {
        "\(node.kind.syntaxNodeType)@\(node.positionAfterSkippingLeadingTrivia.utf8Offset)"
      }
      switch self {
      case .lookup(let role): return "lookup \(role)"
      case .members(let base): return "members of \(describe(base))"
      case .implicitMembers: return "implicit members"
      case .keyPathMembers: return "key path members"
      case .memberTypes(let base): return "member types of \(describe(base))"
      case .operators(let base): return "operators after \(describe(base))"
      case .callArguments(let call): return "arguments of \(describe(call))"
      case .callPattern(let callee): return "call patterns of \(describe(callee))"
      case .subscriptPattern(let base): return "subscript patterns of \(describe(base))"
      case .overrides(let decl): return "overrides in \(describe(decl))"
      case .words(let words): return "words \(words.sorted().joined(separator: ", "))"
      }
    }
  }

  public let kind: Kind
  public let anchor: CompletionAnchor
  /// The text before the position that a result replaces, e.g. whitespace
  /// before a postfix '!'; `nil` if it's inserted at the position.
  public let replacedRange: Range<AbsolutePosition>?

  public var description: String { "\(kind) at \(anchor)\(describeReplacement(replacedRange))" }
}

/// A keyword or token to offer, and the text before the position it replaces.
@_spi(RawSyntax)
@_spi(Experimental) public struct PlannedStarter: Hashable, CustomStringConvertible {
  public let starter: CompletionStarter
  /// The text before the position the starter replaces, e.g. '#' for '#if';
  /// `nil` if it's inserted at the position.
  public let replacedRange: Range<AbsolutePosition>?

  public var description: String { "\(starter)\(describeReplacement(replacedRange))" }
}

private func describeReplacement(_ range: Range<AbsolutePosition>?) -> String {
  range.map { " (replace \($0.upperBound.utf8Offset - $0.lowerBound.utf8Offset))" } ?? ""
}

/// A role looked up, and the text before the position that its results
/// replace.
private struct LookedUpRole: Hashable {
  let role: IdentifierRole
  let replacedRange: Range<AbsolutePosition>?
}

/// What completion offers at a position: the keywords, the other tokens worth
/// offering, and the semantic contributions with their anchors.
@_spi(Experimental) public struct CompletionPlan {
  /// Keywords and directives, e.g. `func` and `#if`.
  public var keywords: Set<PlannedStarter> = []
  /// Other tokens that continue the expression before the position, e.g. '!'
  /// and '?'.
  public var tokens: Set<PlannedStarter> = []
  /// The semantic contributions, with one lookup of each role.
  public var contributions: [Contribution] = []
}

extension ExpectationWalker {
  /// The completion plan at a position.
  public func plan(at boundary: Boundary) -> CompletionPlan {
    plan(for: expectations(at: boundary))
  }

  /// The completion plan of expectations.
  ///
  /// The contributions are in the order of the expectations they come from,
  /// and those of one expectation in the order of their kinds (see
  /// `Contribution.Kind.rank`), so the order doesn't depend on the order of
  /// the starters in a set.
  ///
  /// A lookup finds the declarations of its role at the position, whatever
  /// its anchor, so the plan has one lookup of each role, with the anchor of
  /// the first expectation that has it. Expectations of different readings
  /// can have the same role at different anchors, e.g. at 'where |', filling
  /// the missing type of the same-type requirement the parser recovered, and
  /// replacing the requirement with a conformance requirement.
  public func plan(for expectations: [Expectation]) -> CompletionPlan {
    var plan = CompletionPlan()
    var seen = Set<Contribution>()
    var lookedUp = Set<LookedUpRole>()
    var replacedRange: Range<AbsolutePosition>? = nil
    // The contributions of the expectation being planned.
    var contributions: [Contribution] = []
    func add(_ kind: Contribution.Kind, _ anchor: CompletionAnchor) {
      if case .lookup(let role) = kind,
        !lookedUp.insert(LookedUpRole(role: role, replacedRange: replacedRange)).inserted
      {
        return
      }
      let contribution = Contribution(kind: kind, anchor: anchor, replacedRange: replacedRange)
      if seen.insert(contribution).inserted {
        contributions.append(contribution)
      }
    }
    for expectation in expectations {
      defer {
        plan.contributions += contributions.sorted { ($0.kind.rank, $0.description) < ($1.kind.rank, $1.description) }
        contributions = []
      }
      let anchor = expectation.anchor
      replacedRange = expectation.replacedRange
      // A member name: the keywords spelling one, e.g. 'self' of 'x.self',
      // are members, which the member contribution offers for the type.
      let isMemberName = expectation.starters.contains { starter in
        switch role(of: starter, in: expectation) {
        case .memberReference, .implicitMemberReference, .keyPathMemberReference: return true
        default: return false
        }
      }
      for starter in expectation.starters {
        switch starter {
        case .keyword(let keyword) where isMemberName && grammar.isMemberNameKeyword(keyword):
          continue
        case .keyword(let keyword):
          // Underscored keywords are legacy or internal spellings.
          if !String(syntaxText: keyword.defaultText).hasPrefix("_") {
            plan.keywords.insert(PlannedStarter(starter: starter, replacedRange: replacedRange))
          }
          // Members can start with an override of a member of a supertype.
          if keyword == .func, let decl = memberDeclGroup(of: anchor) {
            add(.overrides(decl: decl), anchor)
          }
        case .token(let kind):
          switch (kind, expectation.kind) {
          case (.period, _) where isInImport(anchor.node), (.colonColon, _) where isInImport(anchor.node):
            // The separators of an import path, not a member access.
            plan.tokens.insert(PlannedStarter(starter: starter, replacedRange: replacedRange))
          case (.period, .extend):
            add(.members(base: anchor.node), anchor)
          case (.period, _):
            // At the start of a clause of a postfix '#if', a member of its base.
            if let base = postfixIfConfigBase(of: anchor.node) {
              add(.members(base: Syntax(base)), anchor)
            } else {
              add(.implicitMembers, anchor)
            }
          case (.leftParen, .extend):
            add(.callPattern(callee: anchor.node), anchor)
          case (.leftSquare, .extend):
            add(.subscriptPattern(base: anchor.node), anchor)
          case (.binaryOperator, .extend):
            add(.operators(base: anchor.node), anchor)
          case (_, _) where starter.description.hasPrefix("#") && starter.description.count > 1:
            // Directives, which are written like keywords.
            plan.keywords.insert(PlannedStarter(starter: starter, replacedRange: replacedRange))
          case (_, .extend):
            plan.tokens.insert(PlannedStarter(starter: starter, replacedRange: replacedRange))
          default:
            break
          }
        case .identifier:
          guard let role = role(of: starter, in: expectation) else {
            continue
          }
          switch role {
          case .valueReference, .typeReference, .attributeName, .macroReference, .moduleReference,
            .moduleSelectorReference,
            .precedenceGroupReference, .statementLabelReference, .parameterReference, .platformName:
            add(.lookup(role), anchor)
          case .memberReference:
            if let base = memberAccessBase(at: anchor) {
              add(.members(base: base), anchor)
            }
          case .implicitMemberReference:
            add(.implicitMembers, anchor)
          case .importedDeclarationReference:
            if let module = importedModule(at: anchor) {
              add(.members(base: module), anchor)
            }
          case .keyPathMemberReference:
            add(.keyPathMembers, anchor)
          case .memberTypeReference:
            if let base = anchor.node.ancestorOrSelf(mapping: { $0.as(MemberTypeSyntax.self) })?.baseType {
              add(.memberTypes(base: Syntax(base)), anchor)
            }
          case .argumentLabel, .trailingClosureLabel:
            if let call = enclosingCall(of: anchor.node) {
              add(.callArguments(call: call), anchor)
            }
          case .declarationName:
            if let decl = memberDeclGroup(of: anchor) {
              add(.overrides(decl: decl), anchor)
            }
          case .word(let words):
            add(.words(words), anchor)
          case .none:
            break
          }
        }
      }
    }
    return plan
  }

  /// The base of the member access whose member name the anchor is in.
  /// Without a base, at the start of a clause of a postfix '#if', the base of
  /// the postfix '#if'.
  private func memberAccessBase(at anchor: CompletionAnchor) -> Syntax? {
    guard let access = anchor.node.ancestorOrSelf(mapping: { $0.as(MemberAccessExprSyntax.self) }) else {
      return nil
    }
    return (access.base ?? postfixIfConfigBase(of: Syntax(access))).map(Syntax.init)
  }

  /// The call whose arguments or trailing closures the node is in: a function
  /// call, a subscript, a macro expansion, an attribute, or an interpolation,
  /// which calls 'appendInterpolation'.
  /// The path component before the one at the anchor, the module whose
  /// declaration an import names, e.g. 'Foo' in 'import func Foo.bar'.
  private func importedModule(at anchor: CompletionAnchor) -> Syntax? {
    guard let component = anchor.node.ancestorOrSelf(mapping: { $0.as(ImportPathComponentSyntax.self) }),
      let list = component.parent?.as(ImportPathComponentListSyntax.self),
      let index = list.firstIndex(where: { $0.id == component.id }), index != list.startIndex
    else {
      return nil
    }
    return Syntax(list[list.index(before: index)])
  }

  /// Whether `node` is in an import declaration.
  private func isInImport(_ node: Syntax) -> Bool {
    return node.ancestorOrSelf(mapping: { $0.as(ImportDeclSyntax.self) }) != nil
  }

  private func enclosingCall(of node: Syntax) -> Syntax? {
    node.ancestorOrSelf { node in
      switch node.kind {
      case .functionCallExpr, .subscriptCallExpr, .macroExpansionExpr, .macroExpansionDecl, .attribute,
        .expressionSegment:
        return node
      default: return nil
      }
    }
  }

  /// The type or extension whose member the anchor is a declaration of: the
  /// nearest member block around it, unless a code block is nearer.
  private func memberDeclGroup(of anchor: CompletionAnchor) -> Syntax? {
    var current: Syntax? = anchor.node
    while let node = current {
      switch node.kind {
      case .memberBlock:
        return node.parent
      case .codeBlock, .closureExpr, .accessorBlock:
        return nil
      // The name of a parameter or a generic parameter, not of the member.
      case .functionParameterClause, .enumCaseParameterClause, .genericParameterClause, .accessorParameters:
        return nil
      default:
        current = node.parent
      }
    }
    return nil
  }
}

extension CompletionGrammar {
  /// Whether the keyword can spell the name of a name reference, e.g. `self`
  /// and `init`.
  func isMemberNameKeyword(_ keyword: Keyword) -> Bool {
    let baseName = DeclReferenceExprSyntax.layout[.baseName]
    guard let slot = layout(of: .declReferenceExpr)?.first(where: { $0.property == baseName }),
      case .token(let choices) = slot.kind
    else {
      return false
    }
    return choices.contains(.keyword(keyword))
  }
}
