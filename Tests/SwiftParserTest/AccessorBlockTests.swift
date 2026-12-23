//===----------------------------------------------------------------------===//
//
// This source file is part of the Swift.org open source project
//
// Copyright (c) 2014 - 2026 Apple Inc. and the Swift project authors
// Licensed under Apache License v2.0 with Runtime Library Exception
//
// See https://swift.org/LICENSE.txt for license information
// See https://swift.org/CONTRIBUTORS.txt for the list of Swift project authors
//
//===----------------------------------------------------------------------===//

import SwiftSyntax
import XCTest

final class AccessorBlockTests: ParserTestCase {
  func testAccessorBlockDisambiguationMarker() {
    assertParse(
      """
      var value = initialValue { @_accessorBlock
        get
      }
      """,
      substructure: VariableDeclSyntax(
        bindingSpecifier: .keyword(.var),
        bindings: [
          PatternBindingSyntax(
            pattern: IdentifierPatternSyntax(identifier: .identifier("value")),
            initializer: InitializerClauseSyntax(
              value: DeclReferenceExprSyntax(baseName: .identifier("initialValue"))
            ),
            accessorBlock: AccessorBlockSyntax(
              leftBrace: .leftBraceToken(),
              accessors: .accessors([
                AccessorDeclSyntax(
                  attributes: [
                    .attribute(
                      AttributeSyntax(
                        atSign: .atSignToken(),
                        attributeName: IdentifierTypeSyntax(name: .identifier("_accessorBlock"))
                      )
                    )
                  ],
                  accessorSpecifier: .keyword(.get)
                )
              ])
            )
          )
        ]
      )
    )
  }

  func testAccessorBlockAfterPatternBindingDeclWithAttribute() {
    assertParse(
      """
      var x: Int = foo()
      {
        @available(*, deprecated)
        didSet {}
      }
      """
    )
  }

  func testAttributeWithoutAccessorSpecifier() {
    assertParse(
      """
      var x: Int {
        get { 1 }
        2️⃣@available(*, unavailable)1️⃣
      }
      """,
      substructure: AccessorDeclSyntax(
        attributes: [
          .attribute(
            AttributeSyntax(
              attributeName: IdentifierTypeSyntax(name: .identifier("available")),
              leftParen: .leftParenToken(),
              arguments: .availability([
                AvailabilityArgumentSyntax(argument: .token(.binaryOperator("*")), trailingComma: .commaToken()),
                AvailabilityArgumentSyntax(argument: .token(.keyword(.unavailable))),
              ]),
              rightParen: .rightParenToken()
            )
          )
        ],
        accessorSpecifier: .keyword(.get, presence: .missing)
      ),
      substructureAfterMarker: "2️⃣",
      diagnostics: [
        DiagnosticSpec(
          locationMarker: "1️⃣",
          message: "expected 'get', 'set', 'willSet', or 'didSet' keyword to start an accessor definition"
        )
      ]
    )
  }

  func testAttributeWithoutNameOrAccessorSpecifier() {
    assertParse(
      """
      var x: Int {
        set {}
        @1️⃣
      }
      """,
      diagnostics: [
        DiagnosticSpec(message: "expected name in attribute", fixIts: ["insert name"]),
        DiagnosticSpec(
          message: "expected 'get', 'set', 'willSet', or 'didSet' keyword to start an accessor definition"
        ),
      ],
      fixedSource: """
        var x: Int {
          set {}
          @<#type#>
        }
        """
    )
  }

  func testModifierWithoutAccessorSpecifier() {
    assertParse(
      """
      var x: Int {
        get { 1 }
        2️⃣mutating1️⃣
      }
      """,
      substructure: AccessorDeclSyntax(
        modifiers: [DeclModifierSyntax(name: .keyword(.mutating))],
        accessorSpecifier: .keyword(.get, presence: .missing)
      ),
      substructureAfterMarker: "2️⃣",
      diagnostics: [
        DiagnosticSpec(
          locationMarker: "1️⃣",
          message: "expected 'get', 'set', 'willSet', or 'didSet' keyword to start an accessor definition"
        )
      ]
    )
  }

  func testAttributeBeforeFirstAccessorIsInImplicitGetter() {
    // Before any accessor, the block is the body of an implicit getter.
    assertParse(
      """
      var x: Int {
        @available(*, unavailable)1️⃣
      }
      """,
      diagnostics: [
        DiagnosticSpec(message: "expected declaration after attribute", fixIts: ["insert declaration"])
      ],
      fixedSource: """
        var x: Int {
          @available(*, unavailable) <#declaration#>
        }
        """
    )
  }
}
