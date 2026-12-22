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

// The evaluation of the conditions of annotations on nodes in a tree.

import CompletionRules
import SwiftSyntax

extension Condition {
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

/// The conditions of the annotations that hold on a node.
func conditionsHolding(on node: Syntax) -> Set<Condition> {
  Set(Condition.allCases.filter { $0.holds(on: node) })
}
