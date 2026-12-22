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

import SwiftSyntax
import SwiftSyntaxBuilder
import SyntaxSupport
import Utils

/// The nodes of the grammar completion derives from: experimental nodes
/// aren't part of it.
private let completionNodes = NON_BASE_SYNTAX_NODES.filter { $0.experimentalFeature == nil }

/// A `GrammarNodeKind` value for `kind`: a base kind, e.g. `.base(.expr)`, or
/// a node kind, e.g. `.kind(.functionCallExpr)`.
private func grammarNodeKind(_ kind: SyntaxNodeKind) -> ExprSyntax {
  kind.isBase ? ".base(.\(kind.enumCaseCallName))" : ".kind(.\(kind.enumCaseCallName))"
}

/// A `GrammarChildKind` value for what `child` accepts.
private func grammarChildKind(_ child: Child) -> ExprSyntax {
  switch child.kind {
  case .node(let kind):
    return ".node(\(grammarNodeKind(kind)))"
  case .nodeChoices(let choices, _):
    let array = ArrayExprSyntax {
      for choice in choices {
        ArrayElementSyntax(expression: grammarChildKind(choice))
      }
    }
    return ".choices(\(array))"
  case .collection(let kind, _, let defaultsToEmpty, _, _):
    return ".collection(.\(kind.enumCaseCallName), defaultsToEmpty: \(literal: defaultsToEmpty))"
  case .token(let choices, _, _):
    let array = ArrayExprSyntax {
      for choice in choices {
        switch choice {
        case .keyword(let keyword):
          ArrayElementSyntax(expression: ExprSyntax(".keyword(.\(keyword.spec.enumCaseCallName))"))
        case .token(let token):
          ArrayElementSyntax(expression: ExprSyntax(".token(.\(token.spec.enumCaseCallName))"))
        }
      }
    }
    return ".token(\(array))"
  }
}

/// A `GrammarSlot` value for `child` of `node`.
private func grammarSlot(_ child: Child, of node: Node) -> ExprSyntax {
  if child.isUnexpectedNodes {
    return ".unexpected"
  }
  let call = FunctionCallExprSyntax(callee: ExprSyntax("GrammarSlot")) {
    LabeledExprSyntax(expression: ExprSyntax("\(node.kind.syntaxType).layout[.\(child.memberCallName)]"))
    LabeledExprSyntax(expression: grammarChildKind(child))
    if child.isOptional {
      LabeledExprSyntax(label: "optional", expression: BooleanLiteralExprSyntax(true))
    }
    if child.experimentalFeature != nil {
      LabeledExprSyntax(label: "experimental", expression: BooleanLiteralExprSyntax(true))
    }
  }
  return ExprSyntax(call)
}

/// The grammar of the syntax nodes, in the terms of the SwiftSyntax runtime,
/// for the SwiftCompletion module: the slots of each layout node in layout
/// order, with the node kinds and tokens each accepts, the elements of each
/// collection, and the base kind of each node. Completion derives what can be
/// written at a position from it, with its annotations applied.
let grammarLayoutsFile = SourceFileSyntax(leadingTrivia: copyrightHeader) {
  DeclSyntax(
    "@_spi(Compiler) @_spi(ExperimentalLanguageFeatures) @_spi(RawSyntax) import SwiftSyntax"
  )

  try! ExtensionDeclSyntax("extension CompletionGrammar") {
    try! FunctionDeclSyntax(
      """
      /// The slots of a layout node, in layout order.
      static func generatedLayout(of kind: SyntaxKind) -> [GrammarSlot]?
      """
    ) {
      try! SwitchExprSyntax("switch kind") {
        for node in completionNodes {
          if let layout = node.layoutNode {
            let slots = ArrayExprSyntax {
              for child in layout.children {
                ArrayElementSyntax(leadingTrivia: .newline, expression: grammarSlot(child, of: node))
              }
            }
            SwitchCaseSyntax(
              """
              case .\(node.kind.enumCaseCallName):
                return \(slots)
              """
            )
          }
        }
        SwitchCaseSyntax("default: return nil")
      }
    }

    try! FunctionDeclSyntax(
      """
      /// The kinds of the elements of a collection.
      static func generatedElements(of kind: SyntaxKind) -> [GrammarNodeKind]?
      """
    ) {
      try! SwitchExprSyntax("switch kind") {
        for node in completionNodes {
          if let collection = node.collectionNode {
            let elements = ArrayExprSyntax {
              for element in collection.elementChoices {
                ArrayElementSyntax(expression: grammarNodeKind(element))
              }
            }
            SwitchCaseSyntax(
              """
              case .\(node.kind.enumCaseCallName):
                return \(elements)
              """
            )
          }
        }
        SwitchCaseSyntax("default: return nil")
      }
    }

    try! FunctionDeclSyntax(
      """
      /// The base kind of a node kind, e.g. expressions for a function call.
      static func generatedBase(of kind: SyntaxKind) -> GrammarBase?
      """
    ) {
      try! SwitchExprSyntax("switch kind") {
        for base in SyntaxNodeKind.allCases where base.isBase {
          let kinds = completionNodes.filter { $0.base == base }
          if !kinds.isEmpty {
            let items = SwitchCaseItemListSyntax {
              for node in kinds {
                SwitchCaseItemSyntax(
                  pattern: ExpressionPatternSyntax(expression: ExprSyntax(".\(node.kind.enumCaseCallName)"))
                )
              }
            }
            SwitchCaseSyntax(
              """
              case \(items):
                return .\(base.enumCaseCallName)
              """
            )
          }
        }
        SwitchCaseSyntax("default: return nil")
      }
    }

    let kinds = ArrayExprSyntax {
      for node in completionNodes {
        ArrayElementSyntax(leadingTrivia: .newline, expression: ExprSyntax(".\(node.kind.enumCaseCallName)"))
      }
    }
    DeclSyntax(
      """
      /// The node kinds of the grammar.
      static let generatedKinds: [SyntaxKind] = \(kinds)
      """
    )
  }
}
