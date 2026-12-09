#!/usr/bin/env python3
"""Paste target, Tab focus order, text caret and the text field menu (issue 1578).

    python3 labs/demos/foafnaut/native-desktop/test_focus_tab_caret.py --lib PATH/libweb-render.so

Owner, 2026-12-09, on the macOS desktop build 82b74d3a5f: paste went to the address bar while the
Settings pod field had the focus; Tab did not move between text fields or between the address bar
and the page; no caret showed where the text goes; Control-click on a text field gave only "View
source" (https://github.com/danbri/factoidal-core/issues/1578).

This sends the engine the requests that the hosts send (native-core `navigation.rs` and
`caret.rs`, the desktop `main.rs`; the iOS and Android hosts share native-core):

1. Edit commands (`command`): with `pageTextEntry` (a page text control has the focus) Paste and
   Select All have target "control"; the focused address bar keeps them; with neither, paste goes
   to the address bar (`WebShell.editTarget`).
2. Tab in the focused address bar (`shellKey` 48) answers `focusPage` forward, Shift-Tab backward;
   Control-Tab does not (`WebShell.tabFromAddress`).
3. On a page with two text fields and a link: script action `sequentialFocus` focuses the first
   focusable area (backward: the last); Tab moves on; Tab past the last area leaves the key to the
   host (`keyDefault` true), which gives the focus to the address bar
   (`PageEvents.sequentialFocusFrom`). A Tab that moved the focus has `keyDefault` false.
4. Paste into the control: the host types the clipboard's text (action `key` with `text`).
5. The caret's blink (`caretBlink`): shown at an input, hidden after one period, no more frames
   after the stop time on Linux, hidden in a window that is not the key window.
8. Item 6: ArrowLeft, ArrowRight, Home, End, Shift to extend, Command-A then Backspace in a page
   text control.
6. The caret in the frame: a render with `caret: true` differs from the same render without it
   while a text control has the focus, and does not differ when none has it.
7. Right click on the page with a focused text control: the native menu has Select All and
   Paste with action `pageTextEdit`; without the fact it is the page menu.

Expected failure (https://github.com/danbri/factoidal-core/issues/1580): the caret is drawn at
the end of the value, not at the control's selection, so after ArrowLeft the frame is the same.
"""

import argparse
import importlib.util
import json
from pathlib import Path
import ctypes

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
RESULTS = []
XFAILS = []
ISSUE_1580 = "https://github.com/danbri/factoidal-core/issues/1580"
W, H, ZOOM = 800, 600, 100
PAGE = ("<!doctype html><html><head><title>t</title></head><body>"
        "<p><input id=a value=\"one\"> <input id=b> <a href=\"https://example.test/\">link</a></p>"
        "</body></html>")
URL = "https://example.test/form"


def check(name, ok, detail=""):
    RESULTS.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + name + ("" if ok or not detail else ": " + detail))


def xfail(name, ok, issue):
    if ok:
        RESULTS.append(False)
        print("XPASS " + name + ": it passes now; make it a check and close " + issue)
    else:
        XFAILS.append(name)
        print("XFAIL " + name + " (" + issue + ")")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lib", required=True, help="libweb-render.so")
    args = parser.parse_args()
    spec = importlib.util.spec_from_file_location("replay", ROOT / "tools/ios/replay-frame-loop.py")
    replay = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(replay)
    lib = replay.load(args.lib)
    session = lib.web_session_new()

    def call(html, request, size=(W, H)):
        answer, _ = replay.query(lib, session, html, request, *size)
        if answer is None:
            raise SystemExit("no answer to " + request.get("op", "") + " " + str(request.get("action", "")))
        return answer

    # 1. The target of an edit command.
    def target(number, focused, entry):
        return call(b"", {"op": "command", "command": number, "textScalePercent": 100,
                          "focused": focused, "pageTextEntry": entry}, (1, 1)).get("target")
    check("paste with a focused page text control goes to the control",
          target(14, False, True) == "control")
    check("Select All with a focused page text control goes to the control",
          target(5, False, True) == "control")
    check("paste with the address bar focused goes to the address bar", target(14, True, True) == "address")
    check("paste with no focused text field goes to the address bar", target(14, False, False) == "address")
    check("Copy with a focused page text control acts on the page selection (issue 1518)",
          target(4, False, True) == "page")

    # 2. Tab in the focused address bar.
    shell = {"address": URL, "focused": True, "cursor": 0, "anchor": 0}
    def shell_key(modifiers):
        return call(b"", {"op": "shellKey", "shell": shell, "key": 48, "modifiers": modifiers}, (1, 1))
    check("Tab in the address bar asks the page for its first focusable area",
          shell_key(0).get("focusPage") == "forward")
    check("Shift-Tab in the address bar asks the page for its last focusable area",
          shell_key(1).get("focusPage") == "backward")
    check("Control-Tab in the address bar does not leave it", "focusPage" not in shell_key(8))

    # 3. Sequential focus on the page.
    start = call(PAGE.encode(), {"op": "scriptSession", "action": "start", "engine": "bubblepop",
                                 "url": URL, "width": W, "height": H, "zoomUnit": ZOOM,
                                 "instructionsPerMs": 7000, "layout": {"platform": "other"}})
    script = start.get("session")
    check("the script session starts", isinstance(script, int), json.dumps(start)[:300])
    if not isinstance(script, int):
        return finish()
    commands = start.get("commands")
    first = call(b"", {"op": "scriptSession", "action": "presentation", "session": script, "ms": 0,
                       "full": True, "zoomUnit": ZOOM})
    commands = first.get("commands", commands)

    def act(fields):
        nonlocal commands
        request = {"op": "scriptSession", "session": script}
        request.update(fields)
        turn = call(b"", request)
        commands = turn.get("commands", commands)
        return turn

    def tab(shift=False):
        return act({"action": "key", "key": "Tab", "modifiers": 1 if shift else 0})

    entered = act({"action": "sequentialFocus", "backward": False})
    check("Tab from the address bar focuses the page's first text field",
          entered.get("textEntry") == {"type": "text"}, json.dumps(entered)[:300])
    second = tab()
    check("Tab moves to the second text field and keeps the key (keyDefault false)",
          second.get("textEntry") == {"type": "text"} and second.get("keyDefault") is False,
          json.dumps(second)[:300])
    link = tab()
    check("Tab moves to the link (no text entry)", "textEntry" not in link and link.get("keyDefault") is False,
          json.dumps(link)[:300])
    out = tab()
    check("Tab past the last focusable area leaves the key to the host (keyDefault true)",
          out.get("keyDefault") is True, json.dumps(out)[:300])
    back = act({"action": "sequentialFocus", "backward": True})
    check("Shift-Tab from the address bar focuses the page's last focusable area (the link)",
          "textEntry" not in back, json.dumps(back)[:300])
    up = tab(shift=True)
    check("Shift-Tab moves back to the second text field", up.get("textEntry") == {"type": "text"},
          json.dumps(up)[:300])

    # 4. Paste: the host types the clipboard's text into the focused control.
    pasted = act({"action": "key", "text": "https://foafos-xmpp.fly.dev:8443/"})
    values = [c.get("value") for c in pasted.get("commands") or [] if c.get("op") == "setValue"]
    check("a paste reaches the focused control's value",
          any(v == "https://foafos-xmpp.fly.dev:8443/" for v in values), json.dumps(values)[:300])

    # 5. The blink.
    def blink(platform, elapsed, key=True):
        return call(b"", {"op": "caretBlink", "platform": platform, "elapsedMs": elapsed,
                          "windowKey": key}, (1, 1))
    check("the caret is shown at an input (macOS: next change at 530 ms)",
          blink("mac", 0) == {"shown": True, "nextMs": 530})
    check("the caret is hidden in the second period", blink("mac", 600) == {"shown": False, "nextMs": 1060})
    check("on Linux the blink stops after 10 s with the caret shown and no more frames",
          blink("other", 12000) == {"shown": True, "nextMs": None})
    check("the caret is hidden in a window that is not the key window",
          blink("mac", 0, False) == {"shown": False, "nextMs": None})

    # 6. The caret in the frame.
    def frame(caret, cmds):
        request = {"url": URL, "commands": cmds, "checks": False, "zoomUnit": ZOOM}
        if caret:
            request["caret"] = True
        n = ctypes.c_uint32(0)
        p = lib.web_session_call_bin(session, PAGE.encode(), json.dumps(request).encode(), W, H,
                                     ctypes.byref(n))
        packet = ctypes.string_at(p, n.value)
        lib.web_render_free(p)
        return packet

    focused_commands = commands
    with_caret = frame(True, focused_commands)
    without = frame(False, focused_commands)
    check("a frame with caret: true differs while a text control has the focus", with_caret != without)
    blurred = act({"action": "sequentialFocus", "backward": True})  # the link: no text control
    check("the link has the focus", "textEntry" not in blurred)
    check("with no focused text control caret: true changes nothing",
          frame(True, commands) == frame(False, commands))

    # The expected failure of issue 1580: ArrowLeft moves the control's caret, the bar stays.
    act({"action": "sequentialFocus", "backward": False})
    at_end = frame(True, commands)
    act({"action": "key", "key": "ArrowLeft", "modifiers": 0})
    moved = frame(True, commands)
    xfail("the caret is drawn at the control's selection after ArrowLeft", at_end != moved, ISSUE_1580)

    # 8. Item 6: the caret keys in a page text control (`TextKeys.caretKeyCommand`).
    act({"action": "sequentialFocus", "backward": False})  # field a, value "one"

    def key(name, modifiers=0):
        return act({"action": "key", "key": name, "modifiers": modifiers})

    def typed(text):
        turn = act({"action": "key", "text": text})
        return [c.get("value") for c in turn.get("commands") or [] if c.get("op") == "setValue"]
    key("End")
    check("End, then typing, appends", "oneX" in typed("X"))
    key("ArrowLeft")
    check("ArrowLeft moves the caret one character", "oneYX" in typed("Y"))
    key("Home")
    check("Home moves the caret to the start", "ZoneYX" in typed("Z"))
    key("ArrowRight")
    key("ArrowRight", 1)  # Shift-ArrowRight selects "n"
    check("Shift-ArrowRight selects; typing replaces the selection", "ZoNeYX" in typed("N"))
    key("a", 2)  # Command-A
    key("Backspace")
    check("Command-A then Backspace deletes the whole value", "Q" in typed("Q"))

    # 7. The native context menu on a text field.
    menu_shell = {"address": URL, "scale": 1, "platform": "other"}
    press = {"op": "shellNativeMenu", "shell": menu_shell, "platform": "other", "button": 1, "modifiers": 0,
             "width": W, "height": H, "x": 200, "y": 400, "document": URL, "base": URL, "link": None,
             "selection": False, "tabs": 1, "active": 0, "boringMode": True}
    field_menu = call(b"", dict(press, textEntry=True), (1, 1))
    items = field_menu.get("items") or []
    check("right click with a focused text control: Select All and Paste (the phones' rows)",
          field_menu.get("handled") is True
          and [(i.get("action"), i.get("text")) for i in items] == [("pageTextEdit", "selectAll"),
                                                                     ("pageTextEdit", "paste")],
          json.dumps(field_menu)[:300])
    page_menu = call(b"", dict(press, textEntry=False), (1, 1))
    check("right click with no focused text control: the page menu (View source)",
          any(i.get("action") == "viewSource" for i in page_menu.get("items") or []),
          json.dumps(page_menu)[:300])
    settings_rebuilt(call, lib, session)
    lib.web_session_free(session)
    return finish()


def settings_rebuilt(call, lib, session):
    """Item 5 of issue 1578: after "Save token" the desktop rebuilds Settings
    (`settings::apply`). The old session's commands (a `setValue` for the token field) name
    nodes of the old source; Lean refuses them on the new one, so the host starts the page's
    scripts again (`restart_scripts`), and the new session's frame renders."""
    def settings(token):
        return call(b"", {"op": "desktopSettingsPage", "nativeRustls": True, "profile": True,
                          "storageRootForm": True, "remotePod": "https://foafos-xmpp.fly.dev:8443/",
                          "podToken": token, "podState": "", "podInUse": True, "platform": "other",
                          "boringMode": True}, (1, 1))["source"]
    before, after = settings(False), settings(True)
    check("Settings changes after a token is saved", before != after)

    def start(html):
        turn = call(html.encode(), {"op": "scriptSession", "action": "start", "engine": "bubblepop",
                                    "url": "foafnaut://settings", "width": W, "height": H, "zoomUnit": ZOOM,
                                    "instructionsPerMs": 7000, "layout": {"platform": "other"}})
        return turn.get("session"), turn.get("commands") or []

    script, commands = start(before)
    # Tab through Settings to the token field (a password control), then type into it.
    turn = call(b"", {"op": "scriptSession", "action": "sequentialFocus", "session": script, "backward": False})
    for _ in range(60):
        if turn.get("textEntry") == {"type": "password"}:
            break
        commands = turn.get("commands", commands)
        turn = call(b"", {"op": "scriptSession", "action": "key", "session": script, "key": "Tab", "modifiers": 0})
    commands = turn.get("commands", commands)
    typed = call(b"", {"op": "scriptSession", "action": "key", "session": script, "text": "s3cret"})
    commands = typed.get("commands", commands)
    check("Settings: Tab reaches the token field and typing writes its value",
          any(c.get("op") == "setValue" for c in commands), json.dumps(typed)[:200])

    def frame(html, cmds):
        request = {"url": "foafnaut://settings", "commands": cmds, "checks": False, "zoomUnit": ZOOM}
        n = ctypes.c_uint32(0)
        p = lib.web_session_call_bin(session, html.encode(), json.dumps(request).encode(), W, H, ctypes.byref(n))
        if not p:
            return None
        packet = ctypes.string_at(p, n.value)
        lib.web_render_free(p)
        return packet

    # The refusal that exited the browser: the same tree with the field no longer an input (as
    # when Settings is rebuilt with other content at that node).
    replaced = after.replace("<input", "<span")
    stale = frame(replaced, commands)
    check("old commands whose field is no longer an input are refused (the exit of 2026-12-09)",
          stale is None or b"must be an input or a textarea" in stale)
    _, fresh = start(after)
    good = frame(after, fresh)
    check("after the scripts start again the rebuilt Settings renders",
          good is not None and b"must be an input" not in good and b"refused" not in good[:4096])


def finish():
    passed = sum(RESULTS)
    failed = len(RESULTS) - passed
    print(f"{passed} pass, {failed} fail, {len(XFAILS)} expected-fail (out of {len(RESULTS) + len(XFAILS)})")
    raise SystemExit(0 if failed == 0 else 1)


if __name__ == "__main__":
    main()
