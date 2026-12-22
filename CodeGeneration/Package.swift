// swift-tools-version:5.7

import Foundation
import PackageDescription

let package = Package(
  name: "CodeGeneration",
  platforms: [
    .macOS(.v10_15)
  ],
  products: [
    .executable(name: "generate-swift-syntax", targets: ["generate-swift-syntax"])
  ],
  targets: [
    .executableTarget(
      name: "generate-swift-syntax",
      dependencies: [
        .product(name: "SwiftSyntax", package: "swift-syntax"),
        .product(name: "SwiftSyntaxBuilder", package: "swift-syntax"),
        .product(name: "SwiftBasicFormat", package: "swift-syntax"),
        .product(name: "ArgumentParser", package: "swift-argument-parser"),
        "CompletionRules",
        "SyntaxSupport",
        "Utils",
      ],
      exclude: [
        "templates/swiftsyntax/SwiftSyntaxDoccIndexTemplate.md"
      ]
    ),
    .executableTarget(
      name: "completion-expectations",
      dependencies: [
        .product(name: "SwiftParser", package: "swift-syntax"),
        .product(name: "SwiftSyntax", package: "swift-syntax"),
        "CompletionRules",
        "SyntaxSupport",
      ]
    ),
    .target(
      name: "CompletionRules",
      dependencies: [
        "SyntaxSupport"
      ]
    ),
    .target(
      name: "SyntaxSupport",
      dependencies: [
        .product(name: "SwiftSyntax", package: "swift-syntax"),
        .product(name: "SwiftSyntaxBuilder", package: "swift-syntax"),
      ]
    ),
    .target(
      name: "Utils",
      dependencies: [
        .product(name: "SwiftBasicFormat", package: "swift-syntax"),
        .product(name: "SwiftSyntax", package: "swift-syntax"),
        .product(name: "SwiftSyntaxBuilder", package: "swift-syntax"),
        "SyntaxSupport",
      ]
    ),
    .testTarget(
      name: "ValidateSyntaxNodes",
      dependencies: [
        "SyntaxSupport"
      ]
    ),
  ]
)

// The completion tool compares its walk with the one of the SwiftCompletion
// module, which only the local swift-syntax has.
if ProcessInfo.processInfo.environment["SWIFTCI_USE_LOCAL_DEPS"] != nil {
  package.targets.first { $0.name == "completion-expectations" }?.dependencies.append(
    .product(name: "SwiftCompletion", package: "swift-syntax")
  )
}

if ProcessInfo.processInfo.environment["SWIFTCI_USE_LOCAL_DEPS"] == nil {
  // Building standalone.
  package.dependencies += [
    .package(url: "https://github.com/swiftlang/swift-syntax", from: "510.0.0"),
    .package(url: "https://github.com/apple/swift-argument-parser.git", from: "1.2.2"),
  ]
} else {
  package.dependencies += [
    .package(path: ".."),
    .package(path: "../../swift-argument-parser"),
  ]
}
