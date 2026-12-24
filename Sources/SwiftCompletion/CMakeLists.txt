# This source file is part of the Swift.org open source project
#
# Copyright (c) 2026 Apple Inc. and the Swift project authors
# Licensed under Apache License v2.0 with Runtime Library Exception
#
# See http://swift.org/LICENSE.txt for license information
# See http://swift.org/CONTRIBUTORS.txt for Swift project authors

add_swift_syntax_library(SwiftCompletion
  Annotations/Annotation.swift
  Annotations/ConditionalCompilation.swift
  Annotations/Declarations.swift
  Annotations/Expressions.swift
  Annotations/IdentifierRoles.swift
  Annotations/NameReferences.swift
  Annotations/Patterns.swift
  Annotations/Statements.swift
  CompletionGrammar.swift
  Contributions.swift
  ExpectationWalker.swift
  Validation.swift
  Witnesses.swift

  generated/GrammarLayouts.swift
)

target_link_swift_syntax_libraries(SwiftCompletion PUBLIC
  SwiftParser
  SwiftSyntax)
