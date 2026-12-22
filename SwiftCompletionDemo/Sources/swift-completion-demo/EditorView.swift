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

// A plain-text code editor: an `NSTextView` that reports its text and cursor,
// and highlights the ranges of the hovered inspector row.

import AppKit
import SwiftUI

struct EditorView: NSViewRepresentable {
  @ObservedObject var model: DemoModel

  func makeCoordinator() -> Coordinator {
    Coordinator(model: model)
  }

  func makeNSView(context: Context) -> NSScrollView {
    let scrollView = NSTextView.scrollableTextView()
    let textView = scrollView.documentView as! NSTextView
    textView.delegate = context.coordinator
    textView.font = .monospacedSystemFont(ofSize: 14, weight: .regular)
    textView.isRichText = false
    textView.allowsUndo = true
    textView.isAutomaticQuoteSubstitutionEnabled = false
    textView.isAutomaticDashSubstitutionEnabled = false
    textView.isAutomaticTextReplacementEnabled = false
    textView.isAutomaticSpellingCorrectionEnabled = false
    textView.isContinuousSpellCheckingEnabled = false
    textView.textContainerInset = NSSize(width: 8, height: 8)
    textView.string = model.text
    textView.setSelectedRange(NSRange(location: model.cursor, length: 0))
    DispatchQueue.main.async {
      textView.window?.makeFirstResponder(textView)
    }
    return scrollView
  }

  func updateNSView(_ scrollView: NSScrollView, context: Context) {
    guard let textView = scrollView.documentView as? NSTextView, let layoutManager = textView.layoutManager else {
      return
    }
    let whole = NSRange(location: 0, length: (textView.string as NSString).length)
    layoutManager.removeTemporaryAttribute(.backgroundColor, forCharacterRange: whole)
    func highlight(_ range: NSRange?, _ color: NSColor) {
      guard let range, NSMaxRange(range) <= whole.length else {
        return
      }
      // An empty range: mark the character after it, or before it at the end.
      var marked = range
      if marked.length == 0 {
        marked = marked.location < whole.length ? NSRange(location: marked.location, length: 1) : marked
      }
      layoutManager.addTemporaryAttribute(.backgroundColor, value: color, forCharacterRange: marked)
    }
    highlight(model.hovered?.anchor, NSColor.systemYellow.withAlphaComponent(0.35))
    highlight(model.hovered?.replaced, NSColor.systemRed.withAlphaComponent(0.45))
  }

  final class Coordinator: NSObject, NSTextViewDelegate {
    let model: DemoModel

    init(model: DemoModel) {
      self.model = model
    }

    func textDidChange(_ notification: Notification) {
      report(notification)
    }

    func textViewDidChangeSelection(_ notification: Notification) {
      report(notification)
    }

    private func report(_ notification: Notification) {
      guard let textView = notification.object as? NSTextView else {
        return
      }
      let selection = textView.selectedRange()
      model.update(text: textView.string, cursor: selection.location, hasSelection: selection.length > 0)
    }
  }
}
