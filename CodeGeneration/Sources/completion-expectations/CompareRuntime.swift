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

// Compares the walk of this tool with the one of the SwiftCompletion module,
// which runs on the tables generated from the same rules, at every position of
// a set of files: the expectations have to be the same.

import CompletionRules
import Foundation
import SwiftCompletion
import SwiftParser
@_spi(RawSyntax) import SwiftSyntax

func runCompareRuntime(files: [String]) throws {
  let walker = ExpectationWalker(grammar: Grammar())
  let runtimeWalker = SwiftCompletion.ExpectationWalker()
  var positions = 0
  var differences = 0
  for path in files {
    let (source, markers) = removeMarkers(try String(contentsOfFile: path, encoding: .utf8))
    let tree = Parser.parse(source: source)
    let file = (path as NSString).lastPathComponent
    for marker in markers {
      var snippet = source
      var offset = marker.offset
      if let item = tree.statements.first(where: {
        $0.position.utf8Offset <= marker.offset && marker.offset <= $0.endPosition.utf8Offset
      }) {
        snippet = item.description
        offset = marker.offset - item.position.utf8Offset
      }
      let snippetTree = Parser.parse(source: snippet)
      let bytes = Array(snippet.utf8)
      let position = AbsolutePosition(utf8Offset: offset)
      guard let boundary = Boundary(tree: snippetTree, offset: position, source: bytes),
        let runtimeBoundary = SwiftCompletion.Boundary(tree: snippetTree, offset: position, source: bytes)
      else {
        continue
      }
      positions += 1
      let expected = walker.expectations(at: boundary).map { expectation in
        let roles = expectation.starters.compactMap { starter in
          walker.role(of: starter, in: expectation).map { "\(starter): \($0)" }
        }.sorted()
        return
          "\(expectation.kind.rawValue) \(expectation.source) \(expectation.nodeKind.syntaxType)@\(expectation.nodeStart.utf8Offset): \(expectation.starters.map(\.description).sorted()) \(roles)"
      }
      let actual = runtimeWalker.expectations(at: runtimeBoundary).map { expectation in
        let roles = expectation.starters.compactMap { starter in
          runtimeWalker.role(of: starter, in: expectation).map { "\(starter): \($0)" }
        }.sorted()
        return
          "\(expectation.kind.rawValue) \(expectation.source) \(CompletionGrammar.shared.name(of: expectation.nodeKind))@\(expectation.nodeStart.utf8Offset): \(expectation.starters.map(\.description).sorted()) \(roles)"
      }
      if expected != actual {
        differences += 1
        if differences <= 5 {
          print("\(file):\(marker.name)")
          for line in expected where !actual.contains(line) {
            print("  - \(line.prefix(400))")
          }
          for line in actual where !expected.contains(line) {
            print("  + \(line.prefix(400))")
          }
        }
      }
    }
  }
  print("positions: \(positions), different: \(differences)")
}
