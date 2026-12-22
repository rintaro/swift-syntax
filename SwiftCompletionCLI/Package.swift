// swift-tools-version:5.7

import Foundation
import PackageDescription

let package = Package(
  name: "SwiftCompletionCLI",
  platforms: [
    .macOS(.v13)
  ],
  products: [
    .executable(name: "swift-completion-cli", targets: ["swift-completion-cli"])
  ],
  dependencies: [
    .package(path: "..")
  ],
  targets: [
    .executableTarget(
      name: "swift-completion-cli",
      dependencies: [
        .product(name: "SwiftCompletion", package: "swift-syntax"),
        .product(name: "SwiftParser", package: "swift-syntax"),
        .product(name: "SwiftSyntax", package: "swift-syntax"),
        .product(name: "ArgumentParser", package: "swift-argument-parser"),
      ]
    )
  ]
)

if ProcessInfo.processInfo.environment["SWIFTCI_USE_LOCAL_DEPS"] == nil {
  // Building standalone.
  package.dependencies += [
    .package(url: "https://github.com/apple/swift-argument-parser.git", from: "1.2.2")
  ]
} else {
  package.dependencies += [
    .package(path: "../../swift-argument-parser")
  ]
}
