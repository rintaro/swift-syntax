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

// Annotations for statements, checked with swift-parser-cli:
//
// - `return` has no expression before a token that starts a declaration:
//   `return init` is a return statement followed by an initializer, and
//   `return inout x` one followed by a variable declaration, while
//   `let f = init` is valid. The expressions starting with other declaration
//   keywords, e.g. `let`, aren't expressions there already.

import SyntaxSupport

let statementAnnotations: [Annotation] = [
  .restrictedStarters(
    SlotName(.returnStmt, "expression"),
    heldBy: nil,
    .excluding([.keyword("init"), .keyword("inout")])
  )
]
