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

@_spi(Experimental) import SwiftCompletion
import SwiftParser
import SwiftSyntax
import XCTest
import _SwiftSyntaxTestSupport

/// The plan at the position marked `1️⃣`, and the source without the marker.
private func plan(_ markedSource: String, grammar: CompletionGrammar = .shared) throws -> CompletionPlan {
  let (markers, source) = extractMarkers(markedSource)
  let tree = Parser.parse(source: source)
  let boundary = try XCTUnwrap(Boundary(tree: tree, offset: AbsolutePosition(utf8Offset: markers["1️⃣"]!)))
  return ExpectationWalker(grammar: grammar).plan(at: boundary)
}

/// The source text of a node, without trivia.
private func text(_ node: Syntax) -> String {
  node.trimmedDescription
}

final class ContributionTests: XCTestCase {
  /// After an expression and a newline: the labels of its additional trailing
  /// closures, and the statements after it, which look up values; not the
  /// members and the operators continuing the expression.
  func testAfterACallOnTheNextLine() throws {
    let plan = try plan(
      """
      func f() {
        foo.bar() { 1 }
        1️⃣
      }
      """
    )
    let members = plan.contributions.compactMap { contribution -> String? in
      guard case .members(let base) = contribution.kind, case .wrap = contribution.anchor else { return nil }
      return text(base)
    }
    XCTAssertEqual(members, [])
    XCTAssertFalse(
      plan.contributions.contains {
        if case .operators = $0.kind { return true }
        return false
      }
    )
    XCTAssertTrue(
      plan.contributions.contains {
        if case .callArguments(let call) = $0.kind { return text(call) == "foo.bar() { 1 }" }
        return false
      }
    )
    XCTAssertTrue(plan.contributions.contains { $0.kind == .lookup(.valueReference) })
    XCTAssertTrue(plan.keywords.contains { $0.starter == .keyword(.func) && $0.replacedRange == nil })
  }

  /// A member name: the members of the base.
  func testMemberName() throws {
    let plan = try plan("x.y.1️⃣")
    let bases = plan.contributions.compactMap { contribution -> String? in
      if case .members(let base) = contribution.kind { return text(base) }
      return nil
    }
    XCTAssertEqual(bases, ["x.y"])
    XCTAssertFalse(plan.contributions.contains { $0.kind == .lookup(.valueReference) })
  }

  /// Before the name of a member access, also after a '.' followed by
  /// whitespace, the members of the base replace the name, and no '.' is
  /// offered: the '.' is written.
  func testMemberBeforeName() throws {
    for source in ["items.1️⃣map {}", "items.1️⃣ map {}", "items. 1️⃣map {}", "guard y.1️⃣ else {}"] {
      let plan = try plan(source)
      let members = plan.contributions.filter {
        if case .members = $0.kind { return true }
        return false
      }
      XCTAssertEqual(members.count, 1, source)
      guard case .replace(let name)? = members.first?.anchor else {
        XCTFail("\(source): \(members)")
        continue
      }
      XCTAssertEqual(name.parent?.as(MemberAccessExprSyntax.self)?.declName.id, name.id, source)
      XCTAssertFalse(plan.contributions.contains { $0.kind == .implicitMembers }, source)
    }
  }

  /// Where the variant reads the token before the position as the start of
  /// what's written, and the tree as ending a node of another kind, the value
  /// lookup is anchored on the variant's placeholder; the continuations of the
  /// node before the position stay the tree's.
  func testVariantReadingOfTokenBefore() throws {
    func valueAnchor(_ source: String) throws -> String? {
      try plan(source).contributions.first { $0.kind == .lookup(.valueReference) }.map { text($0.anchor.node) }
    }
    let placeholder = ExpectationWalker.variantPlaceholder
    for source in [
      "func f() {\n  copy 1️⃣\n}",
      "func f() {\n  takesInout(&1️⃣)\n}",
      "var x: Int {\n  _modify { yield &1️⃣ }\n}",
      "var x: Int {\n  _modify {\n    yield &1️⃣\n    foo()\n  }\n}",
    ] {
      XCTAssertEqual(try valueAnchor(source), placeholder, source)
    }
    XCTAssertNotEqual(try valueAnchor("func f() -> Int {\n  return 1️⃣\n}"), placeholder)
    // An operator before the position, which the tree reads as a postfix
    // operator and the variant as an infix one, whose right operand the
    // placeholder is; not generic arguments, which the variant would read as
    // comparisons.
    XCTAssertEqual(try valueAnchor("func f() {\n  _ = 1+1️⃣\n}"), placeholder)
    XCTAssertEqual(try valueAnchor("func f() {\n  for i in 1...1️⃣\n}"), placeholder)
    XCTAssertNotEqual(try valueAnchor("func f() {\n  _ = Foo<Int>1️⃣\n}"), placeholder)
    // The call of the name 'copy' is the tree's.
    let copy = try plan("func f() {\n  copy 1️⃣\n}")
    XCTAssertTrue(copy.contributions.contains { if case .callPattern = $0.kind { return true } else { return false } })
  }

  /// Before a token that the variant reads otherwise, the contributions are
  /// the variant's: at the end of a line before a token that the tree reads
  /// as another kind, e.g. the keyword 'case' as the member name of '.case',
  /// which the variant reads as the start of the next case label, and before
  /// a '{' that the tree reads as a closure and the variant as a body.
  func testVariantReadingOfTokenAfter() throws {
    func implicitMembersAnchor(_ source: String) throws -> String? {
      try plan(source).contributions.first { $0.kind == .implicitMembers }.map { text($0.anchor.node) }
    }
    let placeholder = ExpectationWalker.variantPlaceholder
    XCTAssertEqual(
      try implicitMembersAnchor("switch x {\ncase true:\n  .1️⃣\ncase false:\n  .b\n}"),
      placeholder
    )
    XCTAssertEqual(try implicitMembersAnchor("let v: E = .1️⃣\nfoo()"), "foo")
    // Before a '{' that the tree reads as a closure, an operand or the
    // condition, and the variant as the loop's body; not before a '(' that
    // the variant reads as a call of what's written.
    func valueAnchor(_ source: String) throws -> String? {
      try plan(source).contributions.first { $0.kind == .lookup(.valueReference) }.map { text($0.anchor.node) }
    }
    XCTAssertEqual(try valueAnchor("for i in 1 ... 1️⃣ {\n}"), placeholder)
    XCTAssertEqual(try valueAnchor("for x in xs where 1️⃣ {\n}"), placeholder)
    XCTAssertEqual(try valueAnchor("let v = 1️⃣(x)"), "(x)")
  }

  /// Before a name on the line of the position, a word written there merges
  /// with the name, so the value lookup replaces the name, not the expression
  /// it starts; across a newline, and before a key path component, it
  /// replaces the node of the slot.
  func testValueLookupBeforeName() throws {
    func valueAnchor(_ source: String) throws -> String? {
      try plan(source).contributions.first { $0.kind == .lookup(.valueReference) }.map { text($0.anchor.node) }
    }
    XCTAssertEqual(try valueAnchor("let v = 1️⃣b + 1"), "b")
    XCTAssertEqual(try valueAnchor("let v = 1️⃣b.c"), "b")
    XCTAssertEqual(try valueAnchor("foo(a: 1️⃣b)"), "b")
    XCTAssertEqual(try valueAnchor("foo(a:1️⃣\nfoo(a: x))"), "foo(a: x)")
    XCTAssertEqual(try valueAnchor("let v = 1️⃣(x)"), "(x)")
    XCTAssertEqual(try valueAnchor("foo(a: 1️⃣nil)"), "nil")
    let keyPath = try plan("let k = \\A.1️⃣b")
    XCTAssertTrue(keyPath.contributions.contains { $0.kind == .keyPathMembers && text($0.anchor.node) == "b" })
  }

  /// The keywords spelling a member name, e.g. 'self' and 'init', are members
  /// of the base, not keywords; 'deinit' and 'subscript' after '.' are
  /// identifiers, which the members cover.
  func testKeywordsAsMemberNames() throws {
    for source in ["sa.1️⃣", "let x: P = .1️⃣", "let k = \\A.1️⃣"] {
      let plan = try plan(source)
      XCTAssertTrue(plan.keywords.isEmpty, "\(source): \(plan.keywords)")
    }
    let walker = ExpectationWalker()
    let (markers, source) = extractMarkers("sa.1️⃣")
    let boundary = try XCTUnwrap(
      Boundary(tree: Parser.parse(source: source), offset: AbsolutePosition(utf8Offset: markers["1️⃣"]!))
    )
    let starters = walker.expectations(at: boundary).flatMap(\.starters)
    XCTAssertFalse(starters.contains(.keyword(.deinit)))
    XCTAssertFalse(starters.contains(.keyword(.subscript)))
  }

  /// Before a missing closing delimiter, what's before it is still open: the
  /// argument of 'foo(bar()' can be extended or followed by another, and
  /// the call is closed first.
  func testBeforeMissingClosingDelimiter() throws {
    let plan = try plan("func f() {\n  foo(bar()1️⃣\n}")
    let starters = Set(plan.tokens.map(\.starter.description))
    XCTAssertTrue(starters.isSuperset(of: ["!", "?"]), "\(starters)")
    let members = plan.contributions.compactMap { contribution -> String? in
      if case .members(let base) = contribution.kind { return base.trimmedDescription }
      return nil
    }
    XCTAssertEqual(members, ["bar()"])
    XCTAssertTrue(
      plan.contributions.contains {
        if case .operators(let base) = $0.kind { return base.trimmedDescription == "bar()" }
        return false
      }
    )
    XCTAssertTrue(
      plan.contributions.contains {
        if case .subscriptPattern(let base) = $0.kind { return base.trimmedDescription == "bar()" }
        return false
      }
    )
  }

  /// Before the trailing closure of a call, the call can be extended, and the
  /// closure attaches to what extends it, e.g. 'foo().bar {}'.
  func testBeforeTrailingClosure() throws {
    let plan = try plan("func f() {\n  foo()1️⃣ {}\n}")
    let members = plan.contributions.compactMap { contribution -> String? in
      if case .members(let base) = contribution.kind { return base.kind == .functionCallExpr ? "call" : "other" }
      return nil
    }
    XCTAssertEqual(members, ["call"])
  }

  /// After the colon of a compound name, which the parser reads as one only
  /// with nothing written after the colon, e.g. 'f(foo:)': the argument of
  /// the call that writing there makes.
  func testArgumentAfterCompoundNameColon() throws {
    for source in ["f(foo:1️⃣)", "f(foo: 1️⃣)"] {
      let plan = try plan(source)
      XCTAssertTrue(plan.contributions.contains { $0.kind == .lookup(.valueReference) }, source)
      XCTAssertTrue(plan.contributions.contains { $0.kind == .implicitMembers }, source)
      // The hole replaces the placeholder of the variant.
      let lookup = try XCTUnwrap(plan.contributions.first { $0.kind == .lookup(.valueReference) })
      guard case .replace(let node) = lookup.anchor else {
        XCTFail("\(lookup.anchor)")
        continue
      }
      XCTAssertEqual(node.trimmedDescription, "<#_#>", source)
    }
  }

  /// What's written before the node of a slot that holds one node replaces
  /// it, as the C++ parser's completion token takes the identifier after it.
  func testSlotAtNextTokenReplacesItsNode() throws {
    for (source, replaced) in [("let x = 1️⃣b", "b"), ("x.1️⃣foo", "foo")] {
      let lookup = try XCTUnwrap(
        try plan(source).contributions.first {
          switch $0.kind {
          case .lookup(.valueReference), .members: return true
          default: return false
          }
        },
        source
      )
      guard case .replace(let node) = lookup.anchor else {
        XCTFail("\(source): \(lookup.anchor)")
        continue
      }
      XCTAssertEqual(node.trimmedDescription, replaced, source)
    }
  }

  /// No reading of the parser's recovery, e.g. 'async x' as a misspelled
  /// 'await x' in a closure signature.
  func testNoRecoveryReading() throws {
    XCTAssertFalse(
      try plan("_ = { arg async 1️⃣ in }").contributions.contains { $0.kind == .lookup(.valueReference) }
    )
  }

  /// The token after the position isn't offered again, e.g. not '}' before
  /// the '}' of a closure.
  func testNoTokenBeforeItself() throws {
    let walker = ExpectationWalker()
    for source in ["foo { 1 1️⃣}", "let fn: (1️⃣) -> Void"] {
      let (markers, text) = extractMarkers(source)
      let boundary = try XCTUnwrap(
        Boundary(tree: Parser.parse(source: text), offset: AbsolutePosition(utf8Offset: markers["1️⃣"]!))
      )
      let starters = walker.expectations(at: boundary).flatMap(\.starters).map(\.description)
      XCTAssertFalse(starters.contains(boundary.next.text), source)
    }
  }

  /// Completion continues an expression with a member or an operator on its
  /// line, but not after a newline or a blank line, unless a '.' is written
  /// there.
  func testContinuationOnTheNextLine() throws {
    func wrapKinds(_ source: String) throws -> [Contribution.Kind] {
      try plan(source).contributions.filter {
        if case .wrap = $0.anchor { return true }
        return false
      }.map(\.kind)
    }
    let sameLine = try wrapKinds("func f() {\n  foo() 1️⃣\n}")
    XCTAssertTrue(sameLine.contains { if case .members = $0 { return true } else { return false } })
    XCTAssertTrue(sameLine.contains { if case .operators = $0 { return true } else { return false } })

    XCTAssertEqual(try wrapKinds("func f() {\n  foo()\n  1️⃣\n}"), [])
    XCTAssertEqual(try wrapKinds("func f() {\n  foo()\n\n  1️⃣\n}"), [])

    let afterPeriod = try plan("func f() {\n  foo()\n  .1️⃣\n}").contributions.map(\.kind)
    XCTAssertTrue(afterPeriod.contains { if case .members = $0 { return true } else { return false } })
  }

  /// A trailing closure attaches to a call, but not to a literal, a key path,
  /// or a call formed by a trailing closure without an argument list.
  func testTrailingClosureAfter() throws {
    func offersTrailingClosure(_ source: String) throws -> Bool {
      try plan(source).tokens.contains { $0.starter.description == "{" }
    }
    XCTAssertTrue(try offersTrailingClosure("foo1️⃣"))
    XCTAssertTrue(try offersTrailingClosure("foo() {1} 1️⃣"))
    XCTAssertFalse(try offersTrailingClosure("x == \"\"1️⃣"))
    XCTAssertFalse(try offersTrailingClosure("func f() {\n  123\n  1️⃣\n}"))
    XCTAssertFalse(try offersTrailingClosure("let _ = \\Person1️⃣"))
    XCTAssertFalse(try offersTrailingClosure("foo {1} 1️⃣"))
  }

  /// An expression that is a statement isn't extended, e.g. 'if true {}'.
  func testStatementIsNotExtended() throws {
    let plan = try plan("func f() {\n  if true {}\n  1️⃣\n}")
    XCTAssertFalse(
      plan.contributions.contains {
        if case .members = $0.kind { return true }
        return false
      }
    )
  }

  /// The argument the parser adds to 'foo(' and the slot holding it are one
  /// position: each contribution once, anchored at the missing argument.
  func testNoDuplicateBeforeMissingDelimiter() throws {
    let kinds = try plan("func f() {\n  foo(1️⃣\n}").contributions.map(\.kind)
    XCTAssertEqual(kinds.filter { $0 == .lookup(.valueReference) }.count, 1, "\(kinds)")
    XCTAssertEqual(kinds.filter { $0 == .implicitMembers }.count, 1, "\(kinds)")
  }

  /// A postfix suffix after 'try x' binds to 'x', 'try x.y', and a sequence
  /// continues 'try x', of which it's an element: the same for 'await',
  /// 'consume' and a prefix operator.
  func testExtensionsOfAnOperand() throws {
    for (source, operand, outer) in [
      ("try x1️⃣", "x", "try x"), ("consume x1️⃣", "x", "consume x"), ("-x1️⃣", "x", "-x"),
    ] {
      let contributions = try plan(source).contributions
      let members = contributions.compactMap { contribution -> String? in
        if case .members(let base) = contribution.kind { return base.trimmedDescription }
        return nil
      }
      let operators = contributions.compactMap { contribution -> String? in
        if case .operators(let base) = contribution.kind { return base.trimmedDescription }
        return nil
      }
      XCTAssertEqual(members, [operand], source)
      XCTAssertEqual(operators, [outer], source)
    }
  }

  /// The contributions of one expectation are in the order of their kinds,
  /// and lookups in the order of their roles.
  func testContributionOrder() throws {
    let kinds = try plan("func f() {\n  1️⃣\n}").contributions.map(\.kind)
    XCTAssertEqual(
      kinds,
      [.lookup(.valueReference), .lookup(.moduleSelectorReference), .implicitMembers]
    )
  }

  /// A member access at the start of a clause of a postfix '#if' is a member
  /// of the base of the postfix '#if'.
  func testMemberInPostfixIfConfig() throws {
    for source in [
      "p.distance(to: p)\n  #if true\n    .1️⃣aaa\n  #endif",
      // With the member name not written yet.
      "p.distance(to: p)\n  #if true\n    .1️⃣\n  #endif",
      // In a postfix '#if' nested in the '#else' of another.
      "p.distance(to: p)\n#if X\n  .foo\n#else\n  #if Y\n    .1️⃣bar\n  #endif\n#endif",
    ] {
      let plan = try plan(source)
      let bases = plan.contributions.compactMap { contribution -> String? in
        if case .members(let base) = contribution.kind { return base.trimmedDescription }
        return nil
      }
      XCTAssertEqual(bases, ["p.distance(to: p)"], source)
      XCTAssertFalse(plan.contributions.contains { $0.kind == .implicitMembers }, source)
    }
  }

  /// A member name without a base: the members of the contextual type.
  func testImplicitMember() throws {
    let plan = try plan("let x: E = .1️⃣")
    XCTAssertTrue(plan.contributions.contains { $0.kind == .implicitMembers })
  }

  /// The patterns of a catch clause are matching patterns, also before the
  /// clause has an item, and after an item: values and members of the
  /// contextual type, as after 'case'.
  func testMatchingPatterns() throws {
    for source in ["do {} catch 1️⃣ {}", "do {} catch E.a, 1️⃣ {}", "switch x {\ncase 1️⃣\n}"] {
      let plan = try plan(source)
      XCTAssertTrue(plan.contributions.contains { $0.kind == .lookup(.valueReference) }, source)
      XCTAssertTrue(plan.contributions.contains { $0.kind == .implicitMembers }, source)
    }
  }

  /// Before the operand of an operator in a sequence: values after '=' and
  /// '+', types after 'as' and 'is'.
  func testOperandAfterOperator() throws {
    for (source, role) in [
      ("a = 1️⃣b", IdentifierRole.valueReference), ("a + b * 1️⃣c", .valueReference), ("a as 1️⃣B", .typeReference),
    ] {
      let plan = try plan(source)
      XCTAssertTrue(plan.contributions.contains { $0.kind == .lookup(role) }, source)
    }
    XCTAssertFalse(try plan("a as 1️⃣B").contributions.contains { $0.kind == .lookup(.valueReference) })
  }

  /// The start of a member: overrides in the type.
  func testMemberStart() throws {
    let plan = try plan(
      """
      class C: B {
        1️⃣
      }
      """
    )
    let decls = plan.contributions.compactMap { contribution -> String? in
      if case .overrides(let decl) = contribution.kind { return text(decl).components(separatedBy: " ").first }
      return nil
    }
    XCTAssertEqual(decls, ["class"])
    XCTAssertTrue(plan.keywords.contains { $0.starter == .keyword(.func) && $0.replacedRange == nil })
  }

  /// No overrides in a function body.
  func testNoOverridesInAFunctionBody() throws {
    let plan = try plan(
      """
      class C {
        func f() {
          1️⃣
        }
      }
      """
    )
    XCTAssertFalse(
      plan.contributions.contains {
        if case .overrides = $0.kind { return true }
        return false
      }
    )
  }

  /// The arguments of a call, attribute and interpolation.
  func testArguments() throws {
    for source in ["foo(1️⃣)", "@Wrapper(1️⃣) var x: Int", "\"\\(1️⃣)\""] {
      let plan = try plan(source)
      XCTAssertTrue(
        plan.contributions.contains {
          if case .callArguments = $0.kind { return true }
          return false
        },
        source
      )
    }
  }

  /// References by role: attribute names and modules.
  func testReferences() throws {
    XCTAssertTrue(
      try plan("struct S {\n  @1️⃣\n  func f() {}\n}").contributions.contains { $0.kind == .lookup(.attributeName) }
    )
    XCTAssertTrue(try plan("import 1️⃣").contributions.contains { $0.kind == .lookup(.moduleReference) })
  }

  /// A lookup finds the declarations of its role at the position, so a plan
  /// has one lookup of each role, even where readings of the parser's
  /// recovery have the role at different anchors.
  func testOneLookupOfEachRole() throws {
    for source in ["func f<T>() where 1️⃣ {}", "func f() {\n  if #available(1️⃣) {}\n}"] {
      var roles: [IdentifierRole] = []
      for contribution in try plan(source).contributions {
        if case .lookup(let role) = contribution.kind {
          roles.append(role)
        }
      }
      XCTAssertFalse(roles.isEmpty, source)
      XCTAssertEqual(roles.count, Set(roles).count, source)
    }
  }

  /// After the body of an 'if', 'else' continues it, and an 'else' body only
  /// follows 'else'.
  func testAfterIfBody() throws {
    let plan = try plan("func f() {\n  if a { b() } 1️⃣\n}")
    XCTAssertTrue(plan.keywords.contains { $0.starter == .keyword(.else) })
    XCTAssertFalse(plan.keywords.contains { $0.starter == .keyword(.if) })
    XCTAssertFalse(plan.tokens.contains { $0.starter.description == "{" })
  }

  /// The type of a closure parameter or the constraint of a generic
  /// parameter follows ':'.
  func testTypeAfterColonOnly() throws {
    for source in ["func f() {\n  _ = { (x 1️⃣) in }\n}", "func f<T 1️⃣>() {}"] {
      let plan = try plan(source)
      XCTAssertFalse(plan.contributions.contains { $0.kind == .lookup(.typeReference) }, source)
      XCTAssertFalse(plan.keywords.contains { $0.starter == .keyword(.some) }, source)
    }
    for source in ["func f() {\n  _ = { (x: 1️⃣) in }\n}", "func f<T: 1️⃣>() {}"] {
      XCTAssertTrue(try plan(source).contributions.contains { $0.kind == .lookup(.typeReference) }, source)
    }
  }

  /// A parameter takes the modifiers that the parser takes before its name,
  /// and its name offers no overrides, which are for the member's own name.
  func testParameterModifiersAndNames() throws {
    for source in ["struct S {\n  func f(1️⃣) {}\n}", "enum E {\n  case c(1️⃣)\n}"] {
      let plan = try plan(source)
      XCTAssertFalse(plan.keywords.contains { $0.starter == .keyword(.final) }, source)
      XCTAssertTrue(plan.keywords.contains { $0.starter == .keyword(.isolated) }, source)
      XCTAssertFalse(
        plan.contributions.contains {
          if case .overrides = $0.kind { return true }
          return false
        },
        source
      )
    }
    // A member's own name still offers them.
    XCTAssertTrue(
      try plan("class C: B {\n  func 1️⃣\n}").contributions.contains {
        if case .overrides = $0.kind { return true }
        return false
      }
    )
  }

  /// At the start of a statement or a member, the declarations that the
  /// parser takes there: none that only a type has in a statement, and none
  /// that only the file has in a local scope or a type.
  func testDeclarationKeywordsAtStatementStart() throws {
    func keywords(_ source: String) throws -> Set<String> {
      Set(try plan(source).keywords.map { $0.starter.description })
    }
    let local = try keywords("func f() {\n  1️⃣\n}")
    for keyword in ["func", "struct", "let", "final", "prefix"] {
      XCTAssertTrue(local.contains(keyword), keyword)
    }
    for keyword in ["deinit", "init", "subscript", "static", "import", "precedencegroup", "private", "infix"] {
      XCTAssertFalse(local.contains(keyword), keyword)
    }
    let file = try keywords("let x = 1\n1️⃣")
    for keyword in ["import", "precedencegroup", "private", "infix", "func"] {
      XCTAssertTrue(file.contains(keyword), keyword)
    }
    for keyword in ["deinit", "init", "subscript", "static"] {
      XCTAssertFalse(file.contains(keyword), keyword)
    }
    let member = try keywords("struct S {\n  1️⃣\n}")
    for keyword in ["func", "init", "static", "private", "prefix"] {
      XCTAssertTrue(member.contains(keyword), keyword)
    }
    for keyword in ["import", "extension", "precedencegroup", "infix"] {
      XCTAssertFalse(member.contains(keyword), keyword)
    }
  }

  /// The keywords offered: what makes sense at the position, beyond what the
  /// parser takes.
  func testKeywordPolicy() throws {
    func keywords(_ source: String) throws -> Set<String> {
      Set(try plan(source).keywords.map { $0.starter.description })
    }
    func check(
      _ source: String,
      offers: [String],
      not: [String],
      file: StaticString = #filePath,
      line: UInt = #line
    )
      throws
    {
      let offered = try keywords(source)
      for keyword in offers {
        XCTAssertTrue(offered.contains(keyword), "\(keyword) in \(source)", file: file, line: line)
      }
      for keyword in not {
        XCTAssertFalse(offered.contains(keyword), "\(keyword) in \(source)", file: file, line: line)
      }
    }
    // An expression: no types, packs, 'inout', 'init' or 'borrow'.
    try check(
      "func f() {\n  let x = 1️⃣\n}",
      offers: ["if", "switch", "unsafe", "try", "true"],
      not: ["any", "some", "each", "repeat", "inout", "init", "borrow"]
    )
    // After an expression: casts, not a function type.
    try check("func f() {\n  x 1️⃣\n}", offers: ["as", "is"], not: ["async", "throws"])
    // A statement: 'yield' only in a coroutine accessor.
    try check(
      "func f() {\n  1️⃣\n}",
      offers: ["#if", "#sourceLocation", "discard", "repeat"],
      not: ["yield", "macro", "default"]
    )
    try check("struct S {\n  var x: Int {\n    _modify {\n      1️⃣\n    }\n  }\n}", offers: ["yield"], not: [])
    // A member: no macros or file defaults; an accessor: no internal or
    // experimental accessors.
    try check("struct S {\n  1️⃣\n}", offers: ["func"], not: ["macro", "default"])
    try check(
      "struct S {\n  var x: Int {\n    1️⃣\n  }\n}",
      offers: ["get", "set"],
      not: ["unsafeAddress", "addressWithOwner", "mutate", "yielding"]
    )
  }

  /// The grammar without the policy offers what the parser takes, including
  /// what the policy leaves out.
  func testGrammarWithoutPolicy() throws {
    func keywords(_ source: String) throws -> Set<String> {
      Set(try plan(source, grammar: .withoutPolicy).keywords.map { $0.starter.description })
    }
    let expression = try keywords("func f() {\n  let x = 1️⃣\n}")
    XCTAssertTrue(expression.isSuperset(of: ["some", "any", "each", "repeat", "inout", "init"]))
    let statement = try keywords("func f() {\n  1️⃣\n}")
    XCTAssertTrue(statement.isSuperset(of: ["deinit", "import", "yield", "macro", "public"]))
    let member = try keywords("struct S {\n  1️⃣\n}")
    XCTAssertTrue(member.isSuperset(of: ["import", "extension", "precedencegroup"]))
    XCTAssertTrue(try keywords("func f() {\n  x 1️⃣\n}").isSuperset(of: ["async", "throws"]))
  }

  /// A name at the start of an expression is a value, possibly after a module
  /// selector, while after 'as' it's a type.
  func testNameRoleInExpressionAndTypeOperand() throws {
    let expression = try plan("func f() {\n  _ = 1️⃣\n}").contributions.map(\.kind)
    XCTAssertTrue(expression.contains(.lookup(.valueReference)))
    XCTAssertTrue(expression.contains(.lookup(.moduleSelectorReference)))
    XCTAssertFalse(expression.contains(.lookup(.typeReference)))
    XCTAssertFalse(expression.contains(.lookup(.moduleReference)))

    let typeOperand = try plan("func f() {\n  _ = x as 1️⃣\n}").contributions.map(\.kind)
    XCTAssertTrue(typeOperand.contains(.lookup(.typeReference)))
    XCTAssertFalse(typeOperand.contains(.lookup(.valueReference)))
  }
}
