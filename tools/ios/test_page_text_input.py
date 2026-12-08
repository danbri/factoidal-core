#!/usr/bin/env python3
"""Text input in a page control on a phone: the Settings pod form (issue 1473).

    python3 tools/ios/test_page_text_input.py --lib /path/to/libweb-render.so

Owner, 2026-12-08, on the iPhone: "Settings field for Bookmarks Pod is tiny, not selectable,
therefore no way to post/paste/type or save, despite button. Same for token."

This sends the engine the requests that the phone hosts send (`frame_loop.rs`, shared by the iOS
asynchronous host and the Android host) for the Settings page that the view host shows:

1. Settings has a device-width viewport and text controls of at least 44 CSS px (`WebShell`).
2. A touch tap (WebDriver pointer actions, `pointerType` touch) on the pod field gives it the
   focus: the turn has `textEntry` `{"type":"url"}`, the fact on which the host shows the soft
   keyboard. Before the fix a touch tap gave no focus (no compatibility `mousedown`).
3. Typed text (action `key` with `text`, one code point at a time, as UIKit's insertText and
   Android's commitText give it) and a paste (one `text`, as the host gives the pasteboard) reach
   the control's value; Backspace (`mac` 51) removes one character.
4. A tap on "Save pod address" submits the form: the turn's `navigate` is
   `foafnaut://settings?pod=...` with the typed value; the engine's route (`shellRoute` with
   `form`, as `BrowserView::form` sends it) answers the `storageRoot` preference with the address.
5. The token field takes the focus as a password control (`textEntry` `password`), and Enter
   (`mac` 36) submits its form (implicit submission).
6. A tap outside a text control ends the text entry (no `textEntry`).
7. After the viewport height changes as the soft keyboard opens (moto g06: 1517 to 905 pixels),
   the field keeps the focus and typed text reaches its value.
8. The address bar is not a way to change a setting: a typed
   `foafnaut://settings?pod=...` is refused ("this browser has no such page").
9. The moto g06 sequence (issue https://github.com/danbri/factoidal-core/issues/1518): a surface of
   720x1517 pixels at density 1.9125 (zoom unit 191), the engine's chrome above the page
   (`shellInfo` `pageViewport`), the page scrolled so that the pod field is on the screen, and a
   touch down and up at the field in view units, as `PageView.onTouchEvent` and
   `frame_loop.rs` `bpk_loop_touch` send them. The host moves the steps up by the chrome
   (`below_chrome`) and gives the shown scroll (`with_scroll`: the `scroll` of the `actions`
   request). Without the scroll the tap misses the field (the defect on the phone); with it the
   field takes the focus, typed text reaches its value, and a tap on "Save pod address" at its
   place on the screen submits the address.

10. Paste and select in a page control (issue https://github.com/danbri/factoidal-core/issues/1518;
   owner, iPhone, 2026-12-08: "Although I can type in there, I cannot paste or select"): with
   the fact `textEntry` a long press on the page opens the engine's edit menu for the control
   (`shellPopup`, `WebShell.pageEditRows`: Select All, Paste; no title), its rows ask for page edits
   (`shellHit` `popupAction` `pageEdit`), and Select All (Command-A, the key that the row and
   UIKit's `selectAll:` send) then a paste replaces the whole value. Without `textEntry` the press
   opens no menu. Expected failure: Cut and Copy of the control's selection are not offered (the
   shell does not know the control's value or selection; a touch also cannot place the caret or
   drag a selection inside the control's text).

It does not run UIKit or Android code, show a keyboard, or draw a frame.
"""

import argparse
import importlib.util
import json
from html.parser import HTMLParser
from pathlib import Path
import sys
from urllib.parse import parse_qs, urlsplit

HERE = Path(__file__).resolve().parent
RESULTS = []
XFAILS = []
ISSUE_1518 = "https://github.com/danbri/factoidal-core/issues/1518"
POD = "https://foafos-xmpp.fly.dev:8443/"
# iPhone 17 Pro width; a tall window (3,000 CSS px) so that the pod and token forms are in the
# viewport without a scroll (a WebDriver pointer move outside it is refused).
W, H, ZOOM = 402 * 3, 3000 * 3, 300


def xfail(name, ok, issue):
    """An expected failure: a shortfall with an open issue. It turns the run red when it passes."""
    if ok:
        RESULTS.append(False)
        print("XPASS " + name + ": it passes now; make it a check and close " + issue)
    else:
        XFAILS.append(name)
        print("XFAIL " + name + " (" + issue + ")")


def check(name, ok, detail=""):
    RESULTS.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + name + ("" if ok or not detail else ": " + detail))


VOID = {"meta", "input", "br", "img", "hr", "link", "source", "area", "base", "col", "embed",
        "param", "track", "wbr"}
HEAD = {"meta", "title", "style"}


class Tree(HTMLParser):
    """The child indices of the body's elements and text nodes, enough for the WebDriver
    element references `path:1/1/...` (document: doctype 0, html 1; html: head 0, body 1)."""

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.body = ["body", []]
        self.stack = [self.body]
        self.ids = {}
        self.in_head = None

    def handle_starttag(self, tag, attrs):
        if tag == "html":
            return
        if tag in HEAD:
            if tag not in VOID:
                self.in_head = tag
            return
        if tag == "p" and self.stack[-1][0] == "p":
            self.stack.pop()
        node = [tag, []]
        self.stack[-1][1].append(node)
        ident = dict(attrs).get("id")
        if ident:
            self.ids[ident] = node
        if tag not in VOID:
            self.stack.append(node)

    def handle_endtag(self, tag):
        if self.in_head == tag:
            self.in_head = None
            return
        for i in range(len(self.stack) - 1, 0, -1):
            if self.stack[i][0] == tag:
                del self.stack[i:]
                return

    def handle_data(self, data):
        if self.in_head:
            return
        kids = self.stack[-1][1]
        if not (kids and kids[-1][0] == "#text"):
            kids.append(["#text", []])


def element_ref(html, ident):
    tree = Tree()
    tree.feed(html.split("<html", 1)[1].split(">", 1)[1])
    target = tree.ids[ident]

    def find(node, at):
        if node is target:
            return at
        for i, kid in enumerate(node[1]):
            found = find(kid, at + [i])
            if found is not None:
                return found
        return None

    return "path:1/1/" + "/".join(str(i) for i in find(tree.body, []))


def phone_sequence(replay, lib):
    """Case 9: the phone's touch sequence on a scrolled Settings page (moto g06)."""
    density, zoom = 1.9125, 191
    surface = (720, 1517)
    session = lib.web_session_new()

    def call(html, request, size):
        answer, _ = replay.query(lib, session, html, request, *size)
        if answer is None:
            raise SystemExit("no answer to " + request.get("op", "") + " " + str(request.get("action", "")))
        return answer

    html = call(b"", {"op": "desktopSettingsPage", "nativeRustls": True, "profile": True,
                      "storageRootForm": True, "remotePod": "", "podToken": False, "podState": "",
                      "podInUse": True, "platform": "android", "boringMode": True}, (1, 1))["source"]
    # The chrome is drawn at the rounded scale (`chrome.set_scale`), the page below it.
    page = call(b"", {"op": "shellInfo", "shell": {"address": "foafnaut://settings", "platform": "android",
                                                   "scale": round(density)},
                      "width": surface[0], "height": surface[1]}, (1, 1))["pageViewport"]
    chrome_points = page["y"] * 100 / zoom

    def start(size):
        answer = call(html.encode(), {"op": "scriptSession", "action": "start", "engine": "bubblepop",
                                      "url": "foafnaut://settings", "width": size[0], "height": size[1],
                                      "zoomUnit": zoom, "instructionsPerMs": 7000,
                                      "layout": {"platform": "android", "boringMode": True}}, size)
        script = answer["session"]
        call(b"", {"op": "scriptSession", "action": "presentation", "session": script, "ms": 0,
                   "full": True, "zoomUnit": zoom, "compositor": True}, size)
        return script

    def touch(script, size, x, y, phase, scroll=None):
        step = {"type": "pointerDown" if phase == "down" else "pointerUp", "button": 0}
        request = {"op": "scriptSession", "action": "actions", "session": script, "zoomUnit": zoom,
                   "actions": [{"type": "pointer", "id": "touch1", "parameters": {"pointerType": "touch"},
                                "actions": [{"type": "pointerMove", "x": round(x), "y": round(y),
                                             "origin": "viewport"}, step]}]}
        if scroll:
            request["scroll"] = {"x": 0, "y": scroll}
        return call(b"", request, size)

    # Where the pod field and its button are on the page (CSS px from the page top): taps down a
    # column of a session whose viewport holds the whole page.
    tall = (surface[0], 6000)
    scan = start(tall)
    field, button = [], None
    for y in range(0, 3000, 4):
        touch(scan, tall, 187, y, "down")
        answer = touch(scan, tall, 187, y, "up")
        if answer.get("textEntry") == {"type": "url"}:
            field.append(y)
        elif field and button is None and (answer.get("navigate") or {}).get("url", "").startswith(
                "foafnaut://settings?pod="):
            button = y
            break
    check("phone: the pod field and the Save pod address button are found on the page",
          field and button, "field %r, button %r" % (field[:1] + field[-1:], button))
    if not (field and button):
        lib.web_session_free(session)
        return
    middle = (field[0] + field[-1]) / 2

    # The phone: the page shows the field 120 CSS px below the top of the page area, as after the
    # person's swipes (shell scroll in device pixels, as the frame header gives it).
    view = (page["width"], page["height"])
    shell_scroll = round((middle - 120) * zoom / 100)
    scroll = round(shell_scroll * 100 / zoom)
    tap_y = chrome_points + middle - scroll  # view units (dp) from the top of the PageView
    x = 187

    def host_tap(script, y, with_scroll):
        page_y = y - chrome_points  # `below_chrome`
        touch(script, view, x, page_y, "down", scroll if with_scroll else None)
        return touch(script, view, x, page_y, "up", scroll if with_scroll else None)

    old = start(view)
    missed = host_tap(old, tap_y, False)
    check("phone: without the shown scroll the tap misses the field (the defect of 2026-12-08)",
          "textEntry" not in missed, json.dumps(missed)[:300])
    phone = start(view)
    focused = host_tap(phone, tap_y, True)
    check("phone: with the shown scroll the tap on the field gives it the focus (textEntry url)",
          focused.get("textEntry") == {"type": "url"}, json.dumps(focused)[:300])
    small = (view[0], view[1] - (1517 - 905))
    call(b"", {"op": "scriptSession", "action": "presentation", "session": phone, "ms": 16, "full": False,
               "zoomUnit": zoom}, small)
    typed = None
    for ch in POD:
        typed = call(b"", {"op": "scriptSession", "action": "key", "session": phone, "text": ch}, small)
    values = [c.get("value") for c in typed.get("commands") or [] if c.get("op") == "setValue"]
    check("phone: text typed after the keyboard opens reaches the field (setValue)",
          typed.get("textEntry") == {"type": "url"} and values and values[-1] == POD, json.dumps(typed)[:300])
    call(b"", {"op": "scriptSession", "action": "presentation", "session": phone, "ms": 32, "full": False,
               "zoomUnit": zoom}, view)
    saved = host_tap(phone, chrome_points + button - scroll, True)
    nav = saved.get("navigate") or {}
    check("phone: a tap on Save pod address at its place on the screen submits the typed address",
          parse_qs(urlsplit(nav.get("url", "")).query).get("pod") == [POD], json.dumps(saved)[:300])
    lib.web_session_free(session)


def paste_and_select(call, tap, key, html):
    """Case 10: the edit menu of a page control, Select All and Paste (issue 1518)."""
    shell = {"scale": 3, "address": "foafnaut://settings", "platform": "ios", "boringMode": True}
    press = {"op": "shellPopup", "action": "open", "shell": shell, "width": 1206, "height": 2334,
             "x": 300, "y": 1200, "link": None, "boringMode": True}
    none = call(b"", dict(press, textEntry=False), (1, 1))
    check("menu: with no focused page control a press with no link opens no menu",
          none.get("handled") is False, json.dumps(none)[:300])
    menu = call(b"", dict(press, textEntry=True), (1, 1))
    check("menu: with a focused page control the press opens its edit menu",
          menu.get("handled") is True and menu.get("popup") is True and menu.get("popupField") == "page",
          json.dumps(menu)[:300])
    opened = {k: v for k, v in menu.items() if k != "handled"}
    # 44 logical pixels a row; the edit state does not carry the scale (`editJson`), so the hit
    # test of the answer's state is at scale 1.
    row = 44 * max(1, opened.get("scale", 1))

    def hit(i):
        return call(b"", {"op": "shellHit", "shell": opened, "width": 1206,
                          "x": opened.get("popupX", 0) + 20, "y": opened.get("popupY", 0) + i * row + row // 2},
                    (1, 1))
    rows = [hit(i) for i in range(4)]
    check("menu: its rows are Select All and Paste, then nothing",
          [r.get("control") for r in rows] == ["pageSelectAll", "pagePaste", "popupOutside", "popupOutside"],
          json.dumps(rows)[:400])
    check("menu: the rows ask for page edits (the host does them on the focused control)",
          rows[0].get("popupAction") == {"action": "pageEdit", "edit": "selectAll"}
          and rows[1].get("popupAction") == {"action": "pageEdit", "edit": "paste"}, json.dumps(rows[:2]))
    xfail("menu: Cut and Copy of the control's selection are offered",
          any((r.get("popupAction") or {}).get("edit") in ("cut", "copy") for r in rows), ISSUE_1518)

    # Select All in the control (Command-A: `mac` 0 with the Command bit, as `page_key` gives the
    # row's key and UIKit's selectAll:), then the pasteboard's text replaces the value.
    focus = tap(element_ref(html, "pod"))
    key({"text": "https://old.example/"})
    selected = key({"mac": 0, "modifiers": 2})
    pasted = key({"text": POD})
    values = [c.get("value") for c in pasted.get("commands") or [] if c.get("op") == "setValue"]
    check("Select All then Paste replaces the whole value of the control",
          focus.get("textEntry") == {"type": "url"} and selected.get("textEntry") == {"type": "url"}
          and POD in values and not any(v and "old.example" in v for v in values), json.dumps(values)[:400])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lib", required=True, help="libweb-render.so")
    args = parser.parse_args()
    spec = importlib.util.spec_from_file_location("page_text_replay", HERE / "replay-frame-loop.py")
    replay = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(replay)
    lib = replay.load(args.lib)
    session = lib.web_session_new()

    def call(html, request, size=(W, H)):
        answer, _ = replay.query(lib, session, html, request, *size)
        if answer is None:
            raise SystemExit("no answer to " + request.get("op", "") + " " + str(request.get("action", "")))
        return answer

    # The Settings page as the iOS view host asks for it (`BrowserView::settings_source`).
    html = call(b"", {"op": "desktopSettingsPage", "nativeRustls": True, "profile": True,
                      "storageRootForm": True, "remotePod": "", "podToken": False, "podState": "",
                      "podInUse": True, "platform": "ios", "boringMode": True}, (1, 1))["source"]
    check("Settings has a device-width viewport",
          '<meta name="viewport" content="width=device-width, initial-scale=1">' in html)
    check("Settings' text controls are at least 44 CSS px high with 16 px text",
          "min-height:44px;font-size:16px" in html)
    check("Settings has the pod and token forms", 'id="pod"' in html and 'id="token"' in html)

    start = call(html.encode(), {"op": "scriptSession", "action": "start", "engine": "bubblepop",
                                 "url": "foafnaut://settings", "width": W, "height": H,
                                 "zoomUnit": ZOOM, "instructionsPerMs": 7000,
                                 "layout": {"platform": "ios", "boringMode": True}})
    script = start.get("session")
    check("the script session starts", isinstance(script, int), json.dumps(start)[:300])
    if not isinstance(script, int):
        return
    call(b"", {"op": "scriptSession", "action": "presentation", "session": script, "ms": 0,
               "full": True, "zoomUnit": ZOOM, "compositor": True})

    def tap(ref):
        origin = {"element-6066-11e4-a52e-4f735466cecf": ref}
        return call(b"", {"op": "scriptSession", "action": "actions", "session": script,
                          "zoomUnit": ZOOM, "actions": [{
                              "type": "pointer", "id": "touch1", "parameters": {"pointerType": "touch"},
                              "actions": [{"type": "pointerMove", "x": 0, "y": 0, "origin": origin},
                                          {"type": "pointerDown", "button": 0},
                                          {"type": "pointerUp", "button": 0}]}]})

    def key(fields):
        request = {"op": "scriptSession", "action": "key", "session": script}
        request.update(fields)
        return call(b"", request)

    pod = tap(element_ref(html, "pod"))
    check("a touch tap on the pod field gives it the focus (textEntry url)",
          pod.get("textEntry") == {"type": "url"} and not pod.get("inputError"), json.dumps(pod)[:300])

    typed = None
    for ch in POD[:20]:
        typed = key({"text": ch})
    check("each typed character keeps the text entry", typed.get("textEntry") == {"type": "url"},
          json.dumps(typed)[:300])
    key({"text": "X"})
    after = key({"mac": 51, "modifiers": 0})
    check("Backspace keeps the text entry", after.get("textEntry") == {"type": "url"})
    key({"text": POD[20:]})  # the rest as one paste

    save_ref = element_ref(html.replace('<button type="submit">Save pod address</button>',
                                        '<button id="savepod" type="submit">Save pod address</button>'),
                           "savepod")
    saved = tap(save_ref)
    nav = saved.get("navigate") or {}
    query = parse_qs(urlsplit(nav.get("url", "")).query)
    check("a tap on Save pod address submits the typed, edited and pasted value",
          nav.get("method") == "get" and nav.get("url", "").startswith("foafnaut://settings?")
          and query.get("pod") == [POD], json.dumps(saved)[:400])
    check("the button tap ends the text entry", "textEntry" not in saved)

    route = call(b"", {"op": "shellRoute", "document": "foafnaut://settings", "base": "foafnaut://settings",
                       "form": nav, "activated": True, "active": 0, "storageRootForm": True, "tabs": 1},
                 (1, 1))
    check("the engine routes the form to the storageRoot preference with the address",
          route.get("route") == "command" and route.get("preference", {}).get("action") == "storageRoot"
          and route.get("preference", {}).get("argument") == POD, json.dumps(route))

    token = tap(element_ref(html, "token"))
    check("a touch tap on the token field gives a password text entry",
          token.get("textEntry") == {"type": "password"}, json.dumps(token)[:300])
    key({"text": "s3cret"})
    entered = key({"mac": 36, "modifiers": 0})
    tnav = entered.get("navigate") or {}
    check("Enter in the token field submits its form",
          parse_qs(urlsplit(tnav.get("url", "")).query).get("token") == ["s3cret"], json.dumps(entered)[:400])

    # The soft keyboard on the moto g06 (2026-12-08): the surface goes from 720x1517 to 720x905
    # pixels at density 1.9125 while the field has the focus. The engine keeps the focus and the
    # text entry at the new viewport, and text typed after the resize reaches the value.
    small = (720, 905)
    refocus = tap(element_ref(html, "pod"))
    resized = call(b"", {"op": "scriptSession", "action": "presentation", "session": script, "ms": 16,
                         "full": False, "zoomUnit": 191}, small)
    check("the text entry stays after the viewport height changes as the keyboard opens",
          refocus.get("textEntry") == {"type": "url"} and resized.get("textEntry") == {"type": "url"},
          json.dumps(resized)[:300])
    request = {"op": "scriptSession", "action": "key", "session": script, "text": "Z"}
    after_resize = call(b"", request, small)
    # one `setValue` per control: a later value write takes the place of the control's earlier one
    # (`Command.writeKey`), so the list keeps the order of each control's first write, not the last
    values = [c.get("value") for c in after_resize.get("commands") or [] if c.get("op") == "setValue"]
    check("text typed after the resize reaches the control's value (a setValue command)",
          after_resize.get("textEntry") == {"type": "url"} and any(v and v.endswith("Z") for v in values),
          json.dumps(after_resize)[:400])

    pod_again = tap(element_ref(html, "pod"))
    outside = tap("path:1/1/0/0")  # the h1
    check("a tap outside a text control ends the text entry",
          pod_again.get("textEntry") == {"type": "url"} and "textEntry" not in outside, json.dumps(outside)[:300])

    typed_address = call(b"", {"op": "shellRoute", "origin": "", "document": "foafnaut://start",
                               "base": "foafnaut://start", "files": False, "home": "", "nativeProfile": True,
                               "nativeOutside": False, "address": "foafnaut://settings?pod=" + POD}, (1, 1))
    check("a typed foafnaut://settings?pod= address does not change a setting",
          typed_address.get("route") == "refuse", json.dumps(typed_address))

    phone_sequence(replay, lib)
    paste_and_select(call, tap, key, html)

    # The engine time of one typed key at the iPhone 17 Pro's viewport (1206x2622 pixels, zoom
    # unit 300), as the iOS asynchronous host sends it (`bpk_view_page_key`). The `bubblepopText`
    # record's `engineMs` on the phone is this call plus the host's JSON work. A record, not a check.
    tap(element_ref(html, "pod"))
    times = []
    for ch in "abcdefghijklmnopqrstuvwxyz0123":
        _, ms = replay.query(lib, session, b"", {"op": "scriptSession", "action": "key", "session": script,
                                                 "text": ch}, 1206, 2622)
        times.append(ms)
    times.sort()
    print("INFO key turn at 1206x2622: median %.1f ms, max %.1f ms (%d keys)"
          % (times[len(times) // 2], times[-1], len(times)))

    passed = sum(RESULTS)
    print("%d pass, %d fail (out of %d); %d expected failures" % (passed, len(RESULTS) - passed,
                                                                 len(RESULTS), len(XFAILS)))
    sys.exit(0 if passed == len(RESULTS) else 1)


if __name__ == "__main__":
    main()
