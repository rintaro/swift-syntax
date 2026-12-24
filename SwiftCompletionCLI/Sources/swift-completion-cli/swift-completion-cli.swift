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

// Validates the expectations of SwiftCompletion: what it offers at the
// completion positions ('#^NAME^#') of test files, checked against the parser
// and against the results the tests expect.

import ArgumentParser
import Foundation
@_spi(Experimental) @_spi(Testing) import SwiftCompletion
import SwiftParser
import SwiftSyntax

@main
struct SwiftCompletionCLI: ParsableCommand {
  static let configuration = CommandConfiguration(
    commandName: "swift-completion-cli",
    abstract: "Validate the completion expectations of SwiftCompletion.",
    subcommands: [Expectations.self, Oracle.self, Corpus.self, Recall.self, CheckTests.self]
  )
}

/// The source of a file with one '#^^#' marker, without it, and the marker's
/// offset.
private func markedSource(_ path: String) throws -> (source: String, offset: Int) {
  let marked = try String(contentsOfFile: path, encoding: .utf8)
  guard let range = marked.range(of: "#^^#") else {
    throw ValidationError("no '#^^#' marker in \(path)")
  }
  let offset = marked.utf8.distance(from: marked.utf8.startIndex, to: range.lowerBound.samePosition(in: marked.utf8)!)
  return (marked.replacingCharacters(in: range, with: ""), offset)
}

private func expectations(_ source: String, offset: Int) throws -> (ExpectationWalker, [Expectation]) {
  let parsed = Parser.parseIncrementally(source: source, parseTransition: nil)
  guard
    let boundary = Boundary(parsed: parsed, offset: AbsolutePosition(utf8Offset: offset))
  else {
    throw ValidationError("the position is in the middle of a token")
  }
  let walker = ExpectationWalker()
  return (walker, walker.expectations(at: boundary))
}

struct Expectations: ParsableCommand {
  static let configuration = CommandConfiguration(
    abstract: "Print the expectations at the '#^^#' marker of a file, and the contributions by role."
  )

  @Argument(help: "A Swift file with a '#^^#' marker.")
  var file: String

  func run() throws {
    let (source, offset) = try markedSource(file)
    let (walker, expectations) = try expectations(source, offset: offset)
    print("Expectations:")
    for expectation in expectations {
      let replacing = expectation.replacedRange.map { range in
        let start = range.lowerBound.utf8Offset
        let end = range.upperBound.utf8Offset
        return " (replacing '\(String(decoding: Array(source.utf8)[start..<end], as: UTF8.self))')"
      }
      print("  \(expectation.kind.rawValue): \(expectation.source)\(replacing ?? "")")
      print("    \(expectation.starters.map(\.description).sorted().joined(separator: " "))")
    }
    let plan = walker.plan(for: expectations)
    print("")
    print("Plan:")
    print("  keywords: \(plan.keywords.map(\.description).sorted().joined(separator: ", "))")
    if !plan.tokens.isEmpty {
      print("  tokens: \(plan.tokens.map(\.description).sorted().joined(separator: ", "))")
    }
    for contribution in plan.contributions {
      print("  \(contribution)")
    }
  }
}

struct Oracle: ParsableCommand {
  static let configuration = CommandConfiguration(
    abstract: "Check each starter at the '#^^#' marker of a file by writing its witness there and parsing."
  )

  @Argument(help: "A Swift file with a '#^^#' marker.")
  var file: String

  func run() throws {
    let (source, offset) = try markedSource(file)
    let (_, expectations) = try expectations(source, offset: offset)
    runOracle(expectations: expectations, source: source, offset: offset)
  }
}

struct Corpus: ParsableCommand {
  static let configuration = CommandConfiguration(
    abstract: "Check the starters at every completion position of the files against the parser, and group the failures."
  )

  @Argument(help: "Swift files with '#^NAME^#' completion positions.")
  var files: [String]

  func run() throws {
    try runCorpus(files: files.sorted())
  }
}

struct Recall: ParsableCommand {
  static let configuration = CommandConfiguration(
    abstract: "Find the starters that are valid at the completion positions of the files but not offered."
  )

  @Argument(help: "Swift files with '#^NAME^#' completion positions.")
  var files: [String]

  func run() throws {
    try runRecall(files: files.sorted())
  }
}

struct CheckTests: ParsableCommand {
  static let configuration = CommandConfiguration(
    abstract: "Compare the contributions at the completion positions of the files with the results their checks expect."
  )

  @Argument(help: "Swift files with '#^NAME^#' completion positions and check lines.")
  var files: [String]

  func run() throws {
    try runTestExpectations(files: files.sorted())
  }
}
