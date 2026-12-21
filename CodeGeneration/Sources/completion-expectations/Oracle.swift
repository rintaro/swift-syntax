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

// Checks the expectations against the parser: for each starter, write a
// representative token at the position in a copy of the source, parse it, and
// check that the token ends up in the expected node.

import SwiftParser
@_spi(RawSyntax) import SwiftSyntax
import SyntaxSupport

enum OracleVerdict {
  /// The token is part of the expected node.
  case accepted
  /// The token is part of other nodes.
  case misplaced(String)
  /// The parser put the token in unexpected nodes.
  case unexpected(String)
  /// The representative didn't lex as a token starting at the position.
  case notAToken(String)
  /// There is no representative spelling for the starter.
  case skipped
}

/// A spelling of `starter` that lexes as the intended token when written at a
/// position.
func representative(of starter: Starter) -> String? {
  switch starter {
  case .keyword(let name):
    return name
  case .identifier:
    return "x"
  case .token(let name):
    switch name {
    case "binaryOperator": return "+ x"
    case "prefixOperator": return "-x"
    case "postfixOperator": return nil
    case "integerLiteral": return "1"
    case "floatLiteral": return "1.0"
    case "dollarIdentifier": return "$0"
    case "\"": return "\"a\""
    case "\"\"\"": return "\"\"\"\na\n\"\"\""
    case "/": return "/a/"
    case "#": return "#m"
    case "rawStringPoundDelimiter": return "#\"a\"#"
    case "regexPoundDelimiter": return "#/a/#"
    case "'", "": return nil
    default: return name
    }
  }
}

func check(
  _ starter: Starter,
  of expectation: Expectation,
  witness: [String]?,
  source: String,
  offset: Int
) -> OracleVerdict {
  guard let text = witness.map(joinTokens) ?? representative(of: starter) else {
    return .skipped
  }
  var bytes = Array(source.utf8)
  bytes.insert(contentsOf: Array(text.utf8), at: offset)
  let modified = String(decoding: bytes, as: UTF8.self)
  let tree = Parser.parse(source: modified)
  let position = AbsolutePosition(utf8Offset: offset)

  guard let token = tree.token(at: position),
    token.positionAfterSkippingLeadingTrivia == position, token.presence == .present
  else {
    return .notAToken(tree.token(at: position).map { "\($0.tokenKind)" } ?? "no token")
  }

  var ancestors: [Syntax] = []
  var current = token.parent
  while let node = current {
    ancestors.append(node)
    current = node.parent
  }
  let chain = ancestors.prefix(4).map { "\($0.kind)" }.joined(separator: " < ")
  if ancestors.contains(where: { $0.kind == .unexpectedNodes }) {
    return .unexpected(chain)
  }
  let expectedName = "\(expectation.nodeKind)"
  if ancestors.contains(where: { "\($0.kind)" == expectedName && $0.position == expectation.nodeStart }) {
    return .accepted
  }
  return .misplaced(chain)
}

func runOracle(expectations: [Expectation], grammar: Grammar, source: String, offset: Int) {
  let generator = WitnessGenerator(grammar: grammar)
  for expectation in expectations {
    var accepted = 0
    var failures: [String] = []
    var skipped: [String] = []
    for starter in expectation.starters.sorted(by: { $0.description < $1.description }) {
      let witness = generator.witness(for: starter, of: expectation)
      let written = witness.map { "'\(joinTokens($0))'" } ?? "no witness"
      switch check(starter, of: expectation, witness: witness, source: source, offset: offset) {
      case .accepted:
        accepted += 1
      case .misplaced(let chain):
        failures.append("\(starter) as \(written): misplaced in \(chain)")
      case .unexpected(let chain):
        failures.append("\(starter) as \(written): unexpected in \(chain)")
      case .notAToken(let found):
        failures.append("\(starter) as \(written): not a token at the position (found \(found))")
      case .skipped:
        skipped.append(starter.description)
      }
    }
    print("\(expectation.kind.rawValue): \(expectation.source)")
    print("  accepted: \(accepted), failed: \(failures.count), skipped: \(skipped.count)")
    for failure in failures {
      print("    \(failure)")
    }
  }
}
