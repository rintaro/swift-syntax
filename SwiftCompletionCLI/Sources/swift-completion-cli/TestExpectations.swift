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

// Compares the contributions at the positions of test files with the results
// that the tests' check lines expect, in coarse families:
//
// - a keyword (`Keyword[x]` or `Keyword/...: x`), which the walk offers as a
//   keyword starter or a contextual word;
// - a module (`Decl[Module]`), a module reference;
// - a member with a leading '.' (`.foo`), the '.' of a member access
//   extending the expression before the position;
// - a call pattern or an argument label (`Pattern/.../Flair[ArgLabels]`), an
//   argument label;
// - any other declaration or literal, some reference role.
//
// Check lines with '-NOT' and positions whose check prefixes have no result
// lines are skipped. The families are coarse: they find positions to look at,
// not a score.

import Foundation
@_spi(Experimental) @_spi(Testing) import SwiftCompletion
import SwiftParser
@_spi(RawSyntax) import SwiftSyntax

private enum Family: Hashable, CustomStringConvertible {
  case keyword(String)
  case module
  case dotMember
  /// A postfix suffix or an operator continuing the expression, e.g. '[', '(',
  /// '?', '!' or a binary operator.
  case postfix(String)
  case argument
  /// An attribute or a platform name, which the tests list as a keyword.
  case attribute
  /// Override and conformance completion at the start of a member.
  case override
  case reference

  var description: String {
    switch self {
    case .keyword(let name): return "keyword \(name)"
    case .module: return "module"
    case .dotMember: return "'.' member"
    case .postfix(let token): return "postfix \(token)"
    case .attribute: return "attribute or platform name"
    case .override: return "override"
    case .argument: return "argument label"
    case .reference: return "reference"
    }
  }
}

/// The result lines of each check prefix in a test file, and the check
/// prefix of each completion token of RUN lines.
private func checkLines(_ text: String) -> (results: [String: [String]], prefixes: [String: [String]]) {
  var results: [String: [String]] = [:]
  var prefixes: [String: [String]] = [:]
  let resultLine = try! NSRegularExpression(pattern: #"^\s*//\s?([A-Za-z0-9_]+?)(-DAG|-NEXT|-SAME|-LABEL)?:\s+(.*)$"#)
  let runLine = try! NSRegularExpression(pattern: #"-code-completion-token[= ](\w+).*?-check-prefix[= ](\w+)"#)
  for line in text.split(separator: "\n", omittingEmptySubsequences: false).map(String.init) {
    let range = NSRange(line.startIndex..., in: line)
    if let match = runLine.firstMatch(in: line, range: range) {
      let token = String(line[Range(match.range(at: 1), in: line)!])
      let prefix = String(line[Range(match.range(at: 2), in: line)!])
      prefixes[token, default: []].append(prefix)
      continue
    }
    if let match = resultLine.firstMatch(in: line, range: range) {
      let prefix = String(line[Range(match.range(at: 1), in: line)!])
      results[prefix, default: []].append(String(line[Range(match.range(at: 3), in: line)!]))
    }
  }
  return (results, prefixes)
}

/// The family of a result line, if it's a result.
private func family(of result: String) -> Family? {
  guard let colon = result.range(of: ":") else {
    return nil
  }
  let kind = result[..<colon.lowerBound]
  let text = result[colon.upperBound...].trimmingCharacters(in: .whitespaces)
  // What the result inserts after the expression before the position.
  if text.hasPrefix(".") || text.hasPrefix("?.") {
    return .dotMember
  }
  if !kind.hasPrefix("Literal"), text.hasPrefix("[") && !text.hasPrefix("['") {
    return .postfix("[")
  }
  // The arguments of a call, after the '(' or with it.
  if kind.contains("ArgLabels") {
    return .argument
  }
  if !kind.hasPrefix("Literal"), text.hasPrefix("(") || text.hasPrefix("['(']") {
    return .postfix("(")
  }
  if kind.contains("OperatorFunction") || text.hasPrefix("!") {
    return .postfix(text.hasPrefix("!") ? "!" : "binaryOperator")
  }
  if kind.hasPrefix("Keyword") {
    if kind.hasPrefix("Keyword["), let close = kind.firstIndex(of: "]") {
      return .keyword(String(kind[kind.index(kind.startIndex, offsetBy: 8)..<close]))
    }
    let name = text.prefix { $0.isLetter || $0 == "_" || $0 == "#" || $0 == "@" }
    return name.isEmpty ? nil : .keyword(String(name))
  }
  if kind.hasPrefix("Decl[Module]") {
    return .module
  }
  if kind.hasPrefix("Decl") || kind.hasPrefix("Literal") || kind.hasPrefix("Pattern") {
    return .reference
  }
  return nil
}

private struct Mismatch {
  var count = 0
  var examples: [String] = []
}

func runTestExpectations(files: [String]) throws {
  let walker = ExpectationWalker()
  var compared = 0
  var expectedCount: [String: Int] = [:]
  var missed: [String: Mismatch] = [:]

  for path in files {
    let text = try String(contentsOfFile: path, encoding: .utf8)
    let (results, runPrefixes) = checkLines(text)
    let (source, markers) = removeMarkers(text)
    let tree = Parser.parse(source: source)
    let file = (path as NSString).lastPathComponent
    for marker in markers {
      let prefixes = !marker.checks.isEmpty ? marker.checks : (runPrefixes[marker.name] ?? [marker.name])
      let expected = Set(prefixes.flatMap { results[$0] ?? [] }.compactMap(family(of:)))
      if expected.isEmpty {
        continue
      }
      var snippet = source
      var offset = marker.offset
      if let item = tree.statements.first(where: {
        $0.position.utf8Offset <= marker.offset && marker.offset <= $0.endPosition.utf8Offset
      }) {
        snippet = item.description
        offset = marker.offset - item.position.utf8Offset
      }
      let parsed = Parser.parseIncrementally(source: snippet, parseTransition: nil)
      guard let boundary = Boundary(parsed: parsed, offset: AbsolutePosition(utf8Offset: offset)) else {
        continue
      }
      compared += 1

      // The families the plan offers.
      var offered = Set<Family>()
      let plan = walker.plan(at: boundary)
      for keyword in plan.keywords {
        let name = keyword.starter.description
        offered.insert(.keyword(name.hasPrefix("#") ? String(name.dropFirst()) : name))
      }
      for token in plan.tokens where ["?", "!"].contains(token.starter.description) {
        offered.insert(.postfix(token.starter.description))
      }
      let memberKeywords: [Family] = ["Type", "Protocol", "self", "init"].map { .keyword($0) }
      for contribution in plan.contributions {
        switch contribution.kind {
        case .lookup(.moduleReference), .lookup(.moduleSelectorReference):
          offered.formUnion([.module, .reference])
        case .lookup(.attributeName), .lookup(.platformName):
          offered.formUnion([.attribute, .reference])
        case .lookup:
          offered.insert(.reference)
        case .members:
          if case .wrap = contribution.anchor {
            offered.insert(.dotMember)
          } else {
            // A member name: 'Type' and 'Protocol' of a metatype, 'self' and
            // 'init' are members.
            offered.formUnion(memberKeywords + [.reference])
          }
        case .implicitMembers:
          offered.formUnion(memberKeywords + [.dotMember, .reference])
        case .memberTypes:
          offered.formUnion([.reference, .keyword("Type"), .keyword("Protocol")])
        case .keyPathMembers:
          offered.formUnion(memberKeywords + [.reference])
        case .operators:
          offered.insert(.postfix("binaryOperator"))
        case .callPattern:
          // The tests list the arguments of a call with its '('.
          offered.formUnion([.postfix("("), .argument])
        case .subscriptPattern:
          offered.insert(.postfix("["))
        case .callArguments:
          offered.insert(.argument)
        case .overrides:
          offered.insert(.override)
        case .words(let words):
          for word in words {
            offered.insert(.keyword(word))
          }
        }
      }
      for var family in expected {
        // An attribute or platform name, which the tests list as a keyword.
        if case .keyword = family, offered.contains(.attribute), !offered.contains(family) {
          family = .attribute
        }
        // A declaration of a supertype at the start of a member: an override.
        if family == .reference, offered.contains(.override), !offered.contains(.reference) {
          family = .override
        }
        let key = "\(family)"
        expectedCount[key, default: 0] += 1
        if !offered.contains(family) {
          var mismatch = missed[key, default: Mismatch()]
          mismatch.count += 1
          if mismatch.examples.count < (ProcessInfo.processInfo.environment["CORPUS_ALL"] != nil ? 1000 : 3) {
            mismatch.examples.append("\(file):\(marker.name)")
          }
          missed[key] = mismatch
        }
      }
    }
  }

  print("positions compared: \(compared)")
  for name in [
    "module", "'.' member", "postfix [", "postfix (", "postfix !", "postfix binaryOperator", "argument label",
    "attribute or platform name", "override", "reference",
  ] {
    print("  \(name): expected at \(expectedCount[name, default: 0]), not offered at \(missed[name]?.count ?? 0)")
  }
  let keywordExpected = expectedCount.filter { $0.key.hasPrefix("keyword") }.values.reduce(0, +)
  let keywordMissed = missed.filter { $0.key.hasPrefix("keyword") }.values.map(\.count).reduce(0, +)
  print("  keywords: expected \(keywordExpected) times, not offered \(keywordMissed) times")
  print("")
  print("Not offered:")
  for (key, mismatch) in missed.sorted(by: { ($0.value.count, $1.key) > ($1.value.count, $0.key) }).prefix(60) {
    print("  \(mismatch.count)  \(key)  e.g. \(mismatch.examples.joined(separator: ", "))")
  }
}
