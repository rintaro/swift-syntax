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

// A demo of the completion plan: a code editor, and an inspector showing the
// plan at the cursor as the code and the cursor change. Hovering a row
// highlights its anchor node in yellow and the text it replaces in red.

import AppKit
import SwiftUI

final class DemoModel: ObservableObject {
  private(set) var text: String
  private(set) var cursor: Int
  @Published private(set) var analysis: Analysis
  @Published var hovered: InspectorRow? = nil
  @Published private(set) var hasSelection = false

  init() {
    let text = """
      struct Point {
        var x: Int
        var y: Int?

        func distance(to other: Point) -> Int {
          let dx = x - other.x
          return dx
        }
      }

      func test(p: Point) {
        p.distance(to: p) { 1 }

        #
      }

      """
    self.text = text
    // After 'return dx '.
    let cursor = (text as NSString).range(of: "return dx ").upperBound
    self.cursor = cursor
    self.analysis = analyze(text: text, cursor: cursor)
  }

  func update(text: String, cursor: Int, hasSelection: Bool) {
    self.hasSelection = hasSelection
    guard text != self.text || cursor != self.cursor else {
      return
    }
    self.text = text
    self.cursor = cursor
    hovered = nil
    analysis = analyze(text: text, cursor: cursor)
  }
}

struct InspectorView: View {
  @ObservedObject var model: DemoModel

  var body: some View {
    let analysis = model.analysis
    List {
      Section("Cursor (UTF-8 offset \(analysis.offset))") {
        rows(analysis.boundary)
        if let note = analysis.note {
          Text(note).foregroundStyle(.secondary)
        }
      }
      if !analysis.contributions.isEmpty {
        Section("Contributions") {
          rows(analysis.contributions)
        }
      }
      if !analysis.keywords.isEmpty {
        Section("Keywords (\(analysis.keywords.count))") {
          chips(analysis.keywords)
        }
      }
      if !analysis.tokens.isEmpty {
        Section("Tokens continuing the expression") {
          chips(analysis.tokens)
        }
      }
      if !analysis.expectations.isEmpty {
        Section("Expectations") {
          rows(analysis.expectations, monospacedDetail: true)
        }
      }
    }
    .listStyle(.sidebar)
  }

  private func rows(_ rows: [InspectorRow], monospacedDetail: Bool = false) -> some View {
    ForEach(rows) { row in
      VStack(alignment: .leading, spacing: 2) {
        Text(row.title).font(.body.weight(.medium))
        if !row.detail.isEmpty {
          Text(row.detail)
            .font(monospacedDetail ? .caption.monospaced() : .callout)
            .foregroundStyle(.secondary)
            .textSelection(.enabled)
        }
      }
      .padding(.vertical, 2)
      .frame(maxWidth: .infinity, alignment: .leading)
      .contentShape(Rectangle())
      .background(model.hovered?.id == row.id ? Color.accentColor.opacity(0.15) : .clear)
      .onHover { inside in
        if inside {
          model.hovered = row
        } else if model.hovered?.id == row.id {
          model.hovered = nil
        }
      }
    }
  }

  /// Keywords and tokens as a wrapping list of chips; one replacing text
  /// before the cursor is red.
  private func chips(_ rows: [InspectorRow]) -> some View {
    FlowLayout(spacing: 4) {
      ForEach(rows) { row in
        Text(row.title)
          .font(.callout.monospaced())
          .padding(.horizontal, 6)
          .padding(.vertical, 2)
          .background(
            RoundedRectangle(cornerRadius: 4)
              .fill(row.replaced == nil ? Color.secondary.opacity(0.15) : Color.red.opacity(0.25))
          )
          .help(row.detail)
          .onHover { inside in
            if inside {
              model.hovered = row
            } else if model.hovered?.id == row.id {
              model.hovered = nil
            }
          }
      }
    }
    .padding(.vertical, 2)
  }
}

/// A layout placing its subviews in rows, wrapping at the proposed width.
struct FlowLayout: Layout {
  var spacing: CGFloat

  func sizeThatFits(proposal: ProposedViewSize, subviews: Subviews, cache: inout ()) -> CGSize {
    let rows = arrange(subviews, width: proposal.width ?? .infinity)
    return CGSize(
      width: proposal.width ?? rows.map(\.width).max() ?? 0,
      height: rows.last.map { $0.y + $0.height } ?? 0
    )
  }

  func placeSubviews(in bounds: CGRect, proposal: ProposedViewSize, subviews: Subviews, cache: inout ()) {
    for row in arrange(subviews, width: bounds.width) {
      var x = bounds.minX
      for index in row.indices {
        let size = subviews[index].sizeThatFits(.unspecified)
        subviews[index].place(at: CGPoint(x: x, y: bounds.minY + row.y), proposal: ProposedViewSize(size))
        x += size.width + spacing
      }
    }
  }

  private struct Row {
    var indices: [Int] = []
    var y: CGFloat = 0
    var width: CGFloat = 0
    var height: CGFloat = 0
  }

  private func arrange(_ subviews: Subviews, width: CGFloat) -> [Row] {
    var rows: [Row] = [Row()]
    for (index, subview) in subviews.enumerated() {
      let size = subview.sizeThatFits(.unspecified)
      if !rows[rows.count - 1].indices.isEmpty, rows[rows.count - 1].width + spacing + size.width > width {
        let last = rows[rows.count - 1]
        rows.append(Row(y: last.y + last.height + spacing))
      }
      var row = rows[rows.count - 1]
      row.width += (row.indices.isEmpty ? 0 : spacing) + size.width
      row.height = max(row.height, size.height)
      row.indices.append(index)
      rows[rows.count - 1] = row
    }
    return rows
  }
}

struct ContentView: View {
  @StateObject private var model = DemoModel()

  var body: some View {
    HSplitView {
      EditorView(model: model)
        .frame(minWidth: 420)
      InspectorView(model: model)
        .frame(minWidth: 360, idealWidth: 440)
    }
    .frame(minWidth: 900, minHeight: 560)
  }
}

@main
struct SwiftCompletionDemoApp: App {
  init() {
    // Run as a regular app with a window when launched from 'swift run'.
    NSApplication.shared.setActivationPolicy(.regular)
    DispatchQueue.main.async {
      NSApplication.shared.activate(ignoringOtherApps: true)
    }
  }

  var body: some Scene {
    WindowGroup("Completion Plan") {
      ContentView()
    }
  }
}
