#!/usr/bin/env python3
"""test_answer_bytes.py OLD_LIB NEW_LIB: a render request without `layoutSections` gets the same
answer bytes from two engine libraries (issue https://github.com/danbri/factoidal-core/issues/1395,
step 2, commit 3: the plain path gives the layout as sections only when the request asks).

Each page runs 45 frames of 16 ms with the request of the app less `layoutSections`, with one class
change at 600 ms (one more layout). The test compares the SHA-256 of every answer packet. It runs
each library in its own process (two copies of the Lean runtime in one process are not supported).
Then it checks that NEW_LIB, with `layoutSections: true`, names a layout section in the head of
every answer. Exit 0 when every check passes.

With no arguments it skips (exit 0): the check needs a library from before the change."""
import hashlib
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
sys.path.insert(0, str(REPO / "tools"))
PAGES = ["labs/demos/foafnaut/web-render/fixtures/status.html", "tools/ios/fixtures/long-text.html"]
CHANGE = (b'<style>.chg{color:#a00030}</style><script>setTimeout(function(){'
          b'document.querySelectorAll("p")[3].className="chg";},600);</script>')


def frames(lib_path, html, sections):
    """(sha256 of each packet, the head's `layout` member of each packet) of 45 frames."""
    import frame_budget_lib as fb
    replay = fb.replay_module()
    lib = replay.load(lib_path)
    doc = (REPO / html).read_bytes() + CHANGE
    width, height, zoom = 1206, 2334, 300
    session = lib.web_session_new()
    start, _ = replay.query(lib, session, doc, {"op": "scriptSession", "action": "start", "engine": "bubblepop",
                                                "url": "about:blank", "width": width, "height": height,
                                                "zoomUnit": zoom}, width, height)
    start = start or {}
    ss, commands, clock = start.get("session"), start.get("commands"), start.get("clock", 0) or 0
    initial, wake, animated, out = clock, None, None, []
    for i in range(45):
        now = i * 16
        elapsed = now + initial
        if ss is not None and (i == 0 or (wake is not None and elapsed >= wake)):
            turn, _ = replay.query(lib, session, b"", {"op": "scriptSession", "action": "presentation",
                                                       "session": ss, "ms": max(0, elapsed - clock), "full": True,
                                                       "zoomUnit": zoom, "compositor": True}, width, height)
            turn = turn or {}
            wake, clock = turn.get("nextWake"), turn.get("clock", clock)
            if isinstance(turn.get("animated"), list):
                animated = turn["animated"]
            if isinstance(turn.get("commands"), list):
                commands = turn["commands"]
        # the fixed fields of the app's request (tools/ios/BubblePopView.m; test_render_request.py)
        request = {"cpu": False, "nativeAnimation": True, "animationTime": now, "checks": False, "zoomUnit": zoom}
        if sections:
            request["layoutSections"] = True
        if animated is not None:
            request["animated"] = animated
        if commands is not None:
            request["commands"] = commands
        if ss is not None:
            request["timelineMs"] = elapsed
        packet, _ = fb.render_packet(lib, session, doc, request, width, height)
        head, _ = fb.split_packet(packet)
        out.append([hashlib.sha256(packet).hexdigest(), head.get("layout")])
    return out


def child(lib_path, html, sections):
    proc = subprocess.run([sys.executable, __file__, "--child", lib_path, html, "1" if sections else "0"],
                          capture_output=True, text=True, timeout=900)
    if proc.returncode != 0:
        raise RuntimeError("engine run failed (%s, %s): %s" % (lib_path, html, proc.stderr[-400:]))
    return json.loads(proc.stdout)


def main(argv):
    if len(argv) >= 2 and argv[1] == "--child":
        print(json.dumps(frames(argv[2], argv[3], argv[4] == "1")))
        return 0
    if len(argv) != 3:
        print("SKIP test_answer_bytes.py (needs OLD_LIB NEW_LIB)")
        return 0
    old, new = argv[1], argv[2]
    passed = failed = 0

    def check(ok, label):
        nonlocal passed, failed
        print(("PASS " if ok else "FAIL ") + label)
        passed, failed = passed + ok, failed + (not ok)

    for html in PAGES:
        name = Path(html).name
        a, b = child(old, html, False), child(new, html, False)
        same = sum(1 for x, y in zip(a, b) if x[0] == y[0])
        check(len(a) == len(b) == 45 and same == 45, "%s: without the field, %d of 45 answers have the same bytes" % (name, same))
        check(all(x[1] is None for x in b), "%s: without the field, no answer names a layout section" % name)
        c = child(new, html, True)
        named = sum(1 for x in c if isinstance(x[1], dict) and "section" in x[1])
        check(named == 45, "%s: with the field, %d of 45 answers name a layout section" % (name, named))
    # mutation: a packet list with one changed answer is seen
    a = child(old, PAGES[0], False)
    b = [list(x) for x in a]
    b[38][0] = "0" * 64
    check(sum(1 for x, y in zip(a, b) if x[0] == y[0]) == 44, "mutation: one changed answer is seen")
    print("%d pass, %d fail (out of %d)" % (passed, failed, passed + failed))
    return 0 if failed == 0 else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
