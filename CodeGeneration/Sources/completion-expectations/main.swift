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

// Prints the code completion expectations at the position marked with '#^^#'
// in a Swift file, derived from the grammar.
//
//   completion-expectations <file.swift>

import CompletionRules
import Foundation
import SwiftParser
@_spi(RawSyntax) import SwiftSyntax

func run() throws {
  let arguments = CommandLine.arguments
  if arguments.count == 3, arguments[1] == "--why" {
    // Debugging: the concrete kinds of each base kind whose FIRST contains a
    // starter.
    let grammar = Grammar()
    for (base, kinds) in grammar.allConcreteKinds(in: .general).sorted(by: { "\($0.key)" < "\($1.key)" })
    where base != .syntax {
      let matching = kinds.filter { grammar.first(of: $0, in: .general).contains { $0.description == arguments[2] } }
      if !matching.isEmpty {
        print("\(base): \(matching.map { "\($0)" }.sorted().joined(separator: " "))")
      }
    }
    return
  }
  if arguments.count == 2, arguments[1] == "--check-annotations" {
    // The annotations are validated when the grammar is created. List the
    // slots holding a name reference that use the choices for any slot.
    let grammar = Grammar()
    print("Slots holding DeclReferenceExprSyntax with the choices for any slot:")
    for slot in grammar.holdersWithoutAnnotations(of: .declReferenceExpr) {
      print("  \(slot)")
    }
    return
  }
  // The tool reads layouts from SyntaxSupport and matches them against trees
  // from the SwiftSyntax it links. Both have to describe the same grammar.
  let declReference = Parser.parse(source: "x").statements.first!.item
  let runtimeLayoutCount = declReference.raw.layoutView?.children.count ?? 0
  let grammarLayoutCount = Grammar().nodes[.declReferenceExpr]?.layoutNode?.children.count ?? 0
  guard runtimeLayoutCount == grammarLayoutCount else {
    print(
      """
      error: the linked SwiftSyntax doesn't match the grammar in SyntaxSupport \
      (DeclReferenceExprSyntax has \(runtimeLayoutCount) children instead of \(grammarLayoutCount)). \
      Build with SWIFTCI_USE_LOCAL_DEPS=1 to use the local swift-syntax.
      """
    )
    exit(1)
  }

  if arguments.count >= 3, arguments[1] == "--compare-runtime" {
    try runCompareRuntime(files: Array(arguments.dropFirst(2)))
    return
  }
  if arguments.count >= 3, arguments[1] == "--check-tests" {
    try runTestExpectations(files: Array(arguments.dropFirst(2)))
    return
  }
  if arguments.count >= 3, arguments[1] == "--recall" {
    try runRecall(files: Array(arguments.dropFirst(2)))
    return
  }
  if arguments.count >= 3, arguments[1] == "--corpus" {
    try runCorpus(files: Array(arguments.dropFirst(2)))
    return
  }

  let isOracle = arguments.count == 3 && arguments[1] == "--oracle"
  guard arguments.count == 2 || isOracle else {
    print(
      "usage: completion-expectations [--oracle] <file.swift> | --corpus <file.swift>... | --recall <file.swift>... | --check-tests <file.swift>... | --check-annotations"
    )
    exit(1)
  }
  let marked = try String(contentsOfFile: arguments.last!, encoding: .utf8)
  guard let markerRange = marked.range(of: "#^^#") else {
    print("error: no '#^^#' marker")
    exit(1)
  }
  let offset = marked.utf8.distance(from: marked.startIndex, to: markerRange.lowerBound)
  var source = marked
  source.removeSubrange(markerRange)
  let bytes = Array(source.utf8)

  let tree = Parser.parse(source: source)
  guard let boundary = Boundary(tree: tree, offset: AbsolutePosition(utf8Offset: offset), source: bytes) else {
    print("no boundary: the position is in the middle of a token")
    return
  }
  let grammar = Grammar()
  let walker = ExpectationWalker(grammar: grammar)
  let expectations = walker.expectations(at: boundary)
  if isOracle {
    runOracle(expectations: expectations, grammar: grammar, source: source, offset: offset)
    return
  }

  print("previous: \(boundary.previous.map { "\($0.tokenKind)" } ?? "none")")
  print("next: \(boundary.next.tokenKind)")
  print("trivia before: \(boundary.hasTriviaBefore), newline before: \(boundary.hasNewlineBefore)")
  print("")
  print("Expectations:")
  for expectation in expectations {
    print("  \(expectation.kind.rawValue): \(expectation.source)")
    print("    \(expectation.starters.map(\.description).sorted().joined(separator: " "))")
  }

  // Consolidate.
  var keywords = Set<String>()
  var tokens = Set<String>()
  var roles: [String: Set<String>] = [:]
  var unassigned = Set<String>()
  for expectation in expectations {
    for starter in expectation.starters {
      switch starter {
      case .keyword(let name):
        // Underscored keywords are legacy or internal spellings.
        if !name.hasPrefix("_") {
          keywords.insert(name)
        }
      case .token(let name):
        tokens.insert("\(name) (\(expectation.kind.rawValue))")
      case .identifier(let owner, let child):
        let slot = "\(owner.syntaxType).\(child)"
        if let role = walker.role(of: starter, in: expectation) {
          roles["\(role)", default: []].insert("\(slot) (\(expectation.kind.rawValue))")
        } else {
          unassigned.insert(slot)
        }
      }
    }
  }
  print("")
  print("Contributions:")
  print("  keywords: \(keywords.sorted().joined(separator: " "))")
  print("  tokens: \(tokens.sorted().joined(separator: ", "))")
  for (role, slots) in roles.sorted(by: { $0.key < $1.key }) {
    print("  \(role): \(slots.sorted().joined(separator: ", "))")
  }
  if !unassigned.isEmpty {
    print("  identifier slots without a role: \(unassigned.sorted().joined(separator: ", "))")
  }
}

try run()
