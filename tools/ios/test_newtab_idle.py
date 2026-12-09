#!/usr/bin/env python3
"""Linux test: the new tab page reaches idle with the iOS request fields (issue 1553).

    python3 tools/ios/test_newtab_idle.py --lib PATH/libweb-render.so

The engine library makes the new tab page (`stateProfile` `newTabPage`), starts its script
session with the fields of the iOS view host (iPhone 17 Pro viewport at zoom unit 300, real-time
audio permitted as in the app, script network, page GPU replay), and sends presentation turns
with the iOS fields (`compositor`, `textScalePercent`, the compositor layer fields of
`LayerRequest::augment`). It then sends the touch sequence of a drag in the iOS asynchronous host
(down, move, `pointerCancel` when the pan takes the touch, with the shown scroll) and more turns.

Every answer must have no error, `nextWake` null and `quiet` true: the engine asks for no turn,
so the host loop may stop. The host side of the rule (a far or a failed script wake does not keep
the display link on) is tested in `frame_policy.rs` (`script_wake_plan`, `failed_turn_wake`).

Defect: on the iPhone (build cb4f59ee6a, 2026-12-09) the new tab page at rest made about 58
frames a second, each with a presentation turn (CPU about 457 ms a second); the moto g06 went idle.
"""
import argparse
import ctypes
import json
import sys

WIDTH, HEIGHT, ZOOM = 402, 874, 300
results = []


def check(what, ok, detail=""):
    results.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + what + ("" if ok or not detail else "  " + str(detail)[:400]))


class Engine:
    def __init__(self, path):
        lib = ctypes.CDLL(path)
        lib.web_session_new.restype = ctypes.c_void_p
        lib.web_session_call.restype = ctypes.c_void_p
        lib.web_session_call.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p,
                                         ctypes.c_uint32, ctypes.c_uint32]
        lib.web_render_free.argtypes = [ctypes.c_void_p]
        self.lib, self.session = lib, lib.web_session_new()

    def call(self, request, html=b""):
        p = self.lib.web_session_call(self.session, html, json.dumps(request).encode(), WIDTH, HEIGHT)
        try:
            return json.loads(ctypes.string_at(p).decode())
        finally:
            self.lib.web_render_free(p)


# The fields that `LayerRequest::augment` (native-core/src/render.rs) adds to a query with layers on.
LAYER_FIELDS = {"compositeLayers": 1, "compositeCanvas": True, "gpuCanvas": True, "canvasImages": [],
                "canvasShaders": 0, "compositeHave": [], "compositeShaders": 0, "rasterShaderKinds": [],
                "layerLimits": {"layerBytes": 64 << 20, "pageBytes": 256 << 20}}


def idle(answer):
    return answer.get("error") is None and answer.get("nextWake") is None and answer.get("quiet") is True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lib", required=True, help="the engine library (libweb-render.so)")
    args = parser.parse_args()
    engine = Engine(args.lib)

    page = engine.call({"op": "stateProfile", "snapshot": "", "now": 0, "action": "newTabPage"})
    source = page.get("source", "")
    check("the engine makes the new tab page", page.get("url") == "foafnaut://newtab" and "<h2>Feeds</h2>" in source,
          page.get("url"))

    start = engine.call({"op": "scriptSession", "action": "start", "engine": "bubblepop", "url": "foafnaut://newtab",
                         "width": WIDTH, "height": HEIGHT, "zoomUnit": ZOOM, "instructionsPerMs": 7000,
                         "gpuReplay": "commands", "network": True, "nativeWorkerScripts": True,
                         "dangerouslyPermitAudio": True, "layout": {"zoomUnit": ZOOM}}, source.encode())
    session = start.get("session")
    check("the start turn asks for no later turn", session is not None and start.get("nextWake") is None, start.get("error"))

    clock = [0]

    def presentation(full=False):
        clock[0] += 16
        return engine.call(dict({"op": "scriptSession", "action": "presentation", "session": session, "ms": 16,
                                 "full": full, "zoomUnit": ZOOM, "compositor": True, "textScalePercent": 100},
                                **LAYER_FIELDS))

    first = presentation(full=True)
    check("the first presentation turn has the commands and no wake",
          isinstance(first.get("commands"), list) and idle(first), first)
    rest = [presentation() for _ in range(60)]
    check("60 presentation turns at rest: no wake, quiet", all(idle(a) for a in rest),
          next((a for a in rest if not idle(a)), None))

    def touch(steps, scroll=None):
        request = {"op": "scriptSession", "action": "actions", "session": session, "zoomUnit": ZOOM,
                   "actions": [{"type": "pointer", "id": "touch1", "parameters": {"pointerType": "touch"},
                                "actions": steps}]}
        if scroll is not None:
            request["scroll"] = {"x": 0, "y": scroll}
        return engine.call(request)

    def move(y):
        return {"type": "pointerMove", "x": 200, "y": y, "origin": "viewport"}

    for drag in range(5):
        # The drag of the asynchronous host: the touch goes to the page, the pan takes it.
        answers = [touch([move(600), {"type": "pointerDown", "button": 0}], scroll=drag * 40),
                   touch([move(590)], scroll=drag * 40),
                   touch([{"type": "pointerCancel"}], scroll=drag * 40)]
        answers += [presentation() for _ in range(10)]
        check(f"drag {drag + 1}: the touch turns and the turns after it ask for no later turn",
              all(a.get("error") is None and a.get("nextWake") is None for a in answers),
              next((a for a in answers if a.get("error") is not None or a.get("nextWake") is not None), None))
    after = [presentation() for _ in range(120)]
    check("120 presentation turns after the drags: no wake, quiet", all(idle(a) for a in after),
          next((a for a in after if not idle(a)), None))

    failed = results.count(False)
    print(f"{len(results) - failed} pass, {failed} fail (out of {len(results)})")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
