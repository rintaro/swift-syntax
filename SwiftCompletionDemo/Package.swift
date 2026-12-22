// swift-tools-version:5.9

import PackageDescription

let package = Package(
  name: "SwiftCompletionDemo",
  platforms: [
    .macOS(.v14)
  ],
  products: [
    .executable(name: "swift-completion-demo", targets: ["swift-completion-demo"])
  ],
  dependencies: [
    .package(path: "..")
  ],
  targets: [
    .executableTarget(
      name: "swift-completion-demo",
      dependencies: [
        .product(name: "SwiftCompletion", package: "swift-syntax"),
        .product(name: "SwiftParser", package: "swift-syntax"),
        .product(name: "SwiftSyntax", package: "swift-syntax"),
      ]
    )
  ]
)
