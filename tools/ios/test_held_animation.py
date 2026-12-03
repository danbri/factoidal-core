#!/usr/bin/env python3
"""The finished promise of a CSS animation that a script holds resolves in the frame of its end, on
a page whose host composites (Web Animations 1 §4.4.14); and that of an animation that a script
gets after its end resolves.

The page is tools/ios/fixtures/css-held-animation-finished.html: two animations end at 300 ms. A
script holds `#held`'s from the start (`getAnimations()`, then `finished.then`); at 700 ms a timer
gets `#box`'s and waits for its finished promise; at 1000 ms a timer logs `END`. The engine gets
the calls of the phone host, as in tools/ios/test_delayed_animation_write.py.

Cases:
  held     the log `HELD FINISHED finished` is in a turn before 450 ms (the frame of the end;
           until 2026-12-03 the page was composited with the animation held, no frame ran, and
           the promise resolved at the next task, at 714 ms: `Host.heldWaits` in
           formal/lean4/L4Factoidal/WasmVM/Hosts/Page.lean)
  late     the log `LATE FINISHED` comes before `END` (until 2026-12-03 the acts of an animation
           that no script held were dropped, and the promise of a later script object never
           resolved: `Host.holdAnims`, `adoptActs`)

Usage (from the repository root, after `labs/demos/foafnaut/build-web-render.sh --native`):
    python3 tools/ios/test_held_animation.py --lib labs/demos/foafnaut/.build/web-render/engines/libweb-render.so
Prints one line for each case and "N pass, M fail (out of 2)". Exit code 1 on a fail.
Record: docs/designissues/2026-12-03-css-compositor.md, "Animations that a script holds".
"""
import argparse
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_delayed_animation_write import REPO, run  # noqa: E402

PAGE = REPO / "tools/ios/fixtures/css-held-animation-finished.html"


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--lib", required=True, help="the engine library (libweb-render.so)")
    args = ap.parse_args()
    turns = run(args.lib, PAGE, 1300)
    logs = [(now, line) for now, _, ls in turns for line in ls]
    held = [now for now, line in logs if line == "HELD FINISHED finished"]
    order = [line for _, line in logs if line in ("LATE FINISHED", "END")]
    results = [
        ("held: the finished promise resolves in the frame of the end",
         len(held) == 1 and held[0] < 450, "at %s ms" % held),
        ("late: the finished promise of an ended animation resolves",
         order[:1] == ["LATE FINISHED"] and "END" in order, "order %s" % order),
    ]
    passed = 0
    for name, ok, detail in results:
        print("%s  %s  (%s)" % ("PASS" if ok else "FAIL", name, detail))
        passed += ok
    print("%d pass, %d fail (out of %d)" % (passed, len(results) - passed, len(results)))
    return 0 if passed == len(results) else 1


if __name__ == "__main__":
    sys.exit(main())
