# Paste target, Tab focus order, text caret and the text field menu

Issue: https://github.com/danbri/factoidal-core/issues/1578 (desktop: paste goes to the address
bar, no Tab focus order, no text caret). Open part: https://github.com/danbri/factoidal-core/issues/1580
(the caret is drawn at the end of the value, not at the control's selection).

Owner, 2026-12-09, verbatim, on the macOS desktop build 82b74d3a5f: "https://foafos-xmpp.fly.dev:8443/
pastes into URL address bar even when the pod address field has focus for typing. This is made
harder by lack of support for tabbing between text input areas. in page (and/or browser ie url
address bar). AND harder still because no input flashing | or similar symbol is used to show where
input is focussed."

Rule that applies: CLAUDE.md, "Cross-platform behaviour is written in Lean" (2026-12-08). Every
decision below is a Lean function; the hosts pass facts and carry out OS operations.

## 1. The fact: a text control of the page has the focus

Every script turn has `textEntry` while the focused element is a mutable text control or an
editing host (`WebScripts.textEntryFields`). The hosts keep the last value:

- desktop: `ScriptPresentation::text_entry` (native-core `presentation.rs`), set by `observe`;
- iOS and Android: `FrameLoop::page_text` (`tools/ios/view-host/src/frame_loop.rs`).

Both copy it into `Browser::page_text_entry` (native-core `navigation.rs`), which sends it to the
engine as `pageTextEntry` (op `command`) and `textEntry` (op `shellNativeMenu`).

## 2. Paste and Select All

Cause of the defect: op `command` gave paste the target "address" always ("paste always does,
since the bar is the only text field"; issue 1268). That was true before pages had text controls.

Now `WebShell.editTarget action addressFocused pageText`:

- the focused address bar takes every edit command ("address");
- else, with `pageText`, Paste and Select All go to the page control ("control");
- else paste goes to the address bar, and Copy, Cut, Undo, Redo act on the page selection.

Theorems: `editTarget_address`, `editTarget_paste_control`. For target "control" `address_input`
answers `ChromeOutcome::page_text_edit` ("paste" or "selectAll"). The desktop types the clipboard's
text into the control (script action `key` with `text`) or sends Command-A (`key` "a", modifiers 2;
`DOM.Editing.isSelectAllKey`). The iOS host already does the same for `page_text_edit` (issue 1518).

Copy and Cut of a page control's selection are not offered: the control's selection is held by the
page's glue, not by Lean (https://github.com/danbri/factoidal-core/issues/1518).

## 3. Tab between the address bar and the page

HTML §6.6.5 (sequential focus navigation) lets the user agent move the focus out of the document to
its own controls. Firefox puts the browser's chrome first in the order. The engine does this:

- Tab in the focused address bar: `WebShell.tabFromAddress code modifiers` (Tab, Shift-Tab; not with
  Command, Option or Control). Op `shellKey` answers `focusPage` "forward" or "backward". The host
  takes the focus from the bar and calls script action `sequentialFocus` with `backward`, which runs
  `PageEvents.sequentialFocusFrom s none backward`: the first focusable area of the document, or the
  last for Shift-Tab.
- Tab in the page: `PageEvents.key` runs `sequentialFocus` (unchanged order: `DOM.Focus.sequentialCandidates`).
  When no further area exists, the key is left to the host (`keyDefault` true). Before this change a
  Tab always had `keyDefault` false. The desktop host then gives the focus to the address bar
  (`Browser::focus_address`).

Not yet wired: the iOS and Android hosts do not handle `focusPage` and the Tab `keyDefault` yet (a
hardware keyboard Tab moves the focus inside the page only).

## 4. The caret

Lean decides when the caret shows: `WebShell.caretBlink platform periodMs elapsedMs windowKey`
(op `caretBlink`). `elapsedMs` counts from the last input or focus change.

- Shown at once after an input; then phases of `periodMs` (host rate), else 530 ms on macOS and
  600 ms elsewhere (GTK `gtk-cursor-blink-time` 1,200 ms for a cycle).
- Stop: 10 s on hosts other than macOS (GTK `gtk-cursor-blink-timeout`), then shown with no more
  frames. macOS has no stop, as AppKit text fields.
- Hidden, with no frames, when the window is not the key window.

Theorems: `caretBlink_shown_at_input`, `caretBlink_rest`, `caretBlink_not_key`.

The host (native-core `caret.rs`) asks Lean only when the next change is due, and the frame loop's
wait is cut to that time. So a focused field at rest costs one frame per phase (about two a second on
macOS) and none after the stop time elsewhere; no other work wakes for it.

Drawing: a render request with `caret: true` adds `WebDocument.caretMark` to the marks drawn over the
page (with the selection and find marks): a bar 1 px wide, the control's text colour (`caret-color:
auto`), after the control's last glyph; in an empty control at the start of its content box, as high
as its font. The desktop redraws the whole frame for a blink: it has no partial redraw of the page
picture yet.

The `:focus-visible` ring: the user agent sheet already has `:focus-visible{outline:auto}` (issue
1545). The engine does not paint `outline` yet, so the ring does not show; that is not part of this
change.

## 5. The text field context menu on the desktop

A right click or Control-click on the page while a text control has the focus, with no link under
the press, gives the phones' edit menu rows for a page control (`WebShell.pageEditRows`: Select All,
Paste), through `WebShell.nativePageEditItems` (op `shellNativeMenu`, action `pageTextEdit`). Theorem:
`nativePageEditItems_rows`.

## 6. Tests

- Lean: `#guard`s in `WebShell.lean` (blink) and `WebDocumentTests.lean` (command target).
- Rust: `cargo test caret` in native-core (the host asks Lean only when a change is due).
- Engine: `python3 labs/demos/foafnaut/native-desktop/test_focus_tab_caret.py --lib libweb-render.so`
  (the requests that the hosts send: command target, Tab in and out of the page, paste, blink,
  caret pixels, the text field menu; expected failure for issue 1580).
