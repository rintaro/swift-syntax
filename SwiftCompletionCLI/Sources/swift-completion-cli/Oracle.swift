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

import Foundation
@_spi(Experimental) @_spi(Testing) import SwiftCompletion
import SwiftParser
@_spi(RawSyntax) import SwiftSyntax

enum OracleVerdict {
  /// The token is part of the expected node.
  case accepted
  /// The token is part of other nodes.
  case misplaced(String)
  /// The parser put the token in unexpected nodes.
  case unexpected(String)
  /// The representative didn't lex as a token starting at the position.
  case notAToken(String)
  /// The parser took the token as another kind, e.g. a keyword after '.' as
  /// an identifier.
  case takenAs(String)
  /// There is no representative spelling for the starter.
  case skipped
}

func check(
  _ starter: CompletionStarter,
  of expectation: Expectation,
  witness: [String]?,
  source: String,
  offset: Int
) -> OracleVerdict {
  guard var text = witness.map(joinTokens) ?? representative(of: starter) else {
    return .skipped
  }
  var bytes = Array(source.utf8)
  // The text is written in place of the text it replaces, if any.
  let replaced =
    expectation.replacedRange.map { $0.lowerBound.utf8Offset..<$0.upperBound.utf8Offset } ?? offset..<offset
  let offset = replaced.lowerBound
  let isWord = { (c: UInt8) in
    (c >= UInt8(ascii: "a") && c <= UInt8(ascii: "z")) || (c >= UInt8(ascii: "A") && c <= UInt8(ascii: "Z"))
      || (c >= UInt8(ascii: "0") && c <= UInt8(ascii: "9")) || c == UInt8(ascii: "_") || c == UInt8(ascii: "$")
  }
  // When the position touches the previous token, a word would merge with it,
  // and an operator continuing a sequence needs whitespace on both sides.
  if offset > 0, let first = text.utf8.first {
    let previous = bytes[offset - 1]
    let isSpace = previous == UInt8(ascii: " ") || previous == UInt8(ascii: "\n") || previous == UInt8(ascii: "\t")
    let isSequenceContinuation = expectation.continuesSequence
    if !isSpace && ((isWord(first) && isWord(previous)) || isSequenceContinuation) {
      text = " " + text
    }
  }
  // Likewise with the next token, e.g. 'self' written before 'x' in 'f(|x)'.
  if replaced.upperBound < bytes.count, let last = text.utf8.last, isWord(last), isWord(bytes[replaced.upperBound]) {
    text += " "
  }
  bytes.replaceSubrange(replaced, with: Array(text.utf8))
  let modified = String(decoding: bytes, as: UTF8.self)
  let tree = Parser.parse(source: modified)
  // The token written, after the space added before it, if any.
  let position = AbsolutePosition(utf8Offset: offset + (text.hasPrefix(" ") ? 1 : 0))

  guard let token = tree.token(at: position),
    token.positionAfterSkippingLeadingTrivia == position, token.presence == .present
  else {
    return .notAToken(tree.token(at: position).map { "\($0.tokenKind)" } ?? "no token")
  }

  guard isTaken(token, as: starter) else {
    return .takenAs("\(token.tokenKind)")
  }

  var ancestors: [Syntax] = []
  var current = token.parent
  while let node = current {
    ancestors.append(node)
    current = node.parent
  }
  let chain =
    ancestors.prefix(4).map { "\($0.kind)@\($0.position.utf8Offset)" }.joined(separator: " < ")
    + " (expected \(expectation.nodeKind)@\(expectation.nodeStart.utf8Offset))"
  if ancestors.contains(where: { $0.kind == .unexpectedNodes }) {
    return .unexpected(chain)
  }
  let expectedName = "\(expectation.nodeKind)"
  if ancestors.contains(where: { "\($0.kind)" == expectedName && $0.position == expectation.nodeStart }) {
    return .accepted
  }
  return .misplaced(chain)
}

/// Whether the parser took `token` as the starter: a keyword as a keyword, not
/// as an identifier, and an identifier as an identifier.
func isTaken(_ token: TokenSyntax, as starter: CompletionStarter) -> Bool {
  switch (starter, token.tokenKind) {
  case (.keyword, .keyword), (.identifier, .identifier):
    return true
  case (.keyword, _), (.identifier, _), (.token, .keyword), (.token, .identifier):
    return false
  case (.token, let kind):
    let name = starter.description
    // A token without a fixed spelling as that kind, e.g. a float literal not
    // as the integer literal of 'x.1.0', and punctuation as itself, not as an
    // operator, e.g. '&' of an in-out expression not in 'x&y'.
    if name.first?.isLetter ?? false {
      return "\(kind)".hasPrefix(name)
    }
    switch kind {
    case .binaryOperator, .prefixOperator, .postfixOperator: return false
    default: return token.text == name
    }
  }
}

/// The witness generators for each variant of the alternative witnesses.
func witnessGenerators() -> [WitnessGenerator] {
  (0..<WitnessGenerator.variantCount).map { WitnessGenerator(variant: $0) }
}

/// Check a starter with the witness of each variant, until one is accepted.
/// Returns the verdict of the accepted witness or of the first one, and the
/// witness.
func check(
  _ starter: CompletionStarter,
  of expectation: Expectation,
  generators: [WitnessGenerator],
  source: String,
  offset: Int
) -> (OracleVerdict, [String]?) {
  var first: (OracleVerdict, [String]?)?
  var tried: [[String]?] = []
  for generator in generators {
    let witness = generator.witness(for: starter, of: expectation)
    if tried.contains(where: { $0 == witness }) {
      continue
    }
    tried.append(witness)
    let verdict = check(starter, of: expectation, witness: witness, source: source, offset: offset)
    if case .accepted = verdict {
      return (verdict, witness)
    }
    first = first ?? (verdict, witness)
  }
  return first!
}

func runOracle(expectations: [Expectation], source: String, offset: Int) {
  let generators = witnessGenerators()
  for expectation in expectations {
    var accepted = 0
    var failures: [String] = []
    var skipped: [String] = []
    for starter in expectation.starters.sorted(by: { $0.description < $1.description }) {
      let (verdict, witness) = check(starter, of: expectation, generators: generators, source: source, offset: offset)
      let written = witness.map { "'\(joinTokens($0))'" } ?? "no witness"
      switch verdict {
      case .accepted:
        accepted += 1
      case .misplaced(let chain):
        failures.append("\(starter) as \(written): misplaced in \(chain)")
      case .unexpected(let chain):
        failures.append("\(starter) as \(written): unexpected in \(chain)")
      case .takenAs(let found):
        failures.append("\(starter) as \(written): taken as \(found)")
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
