#!/usr/bin/env python3
"""The process that tools/frame-budget.py runs under callgrind to count the instructions of key
turns in a page text control (pages with `keys`; issue
https://github.com/danbri/factoidal-core/issues/1518).

usage: callgrind-keys.py LIB PAGE.json
It makes the session of `frame_budget_lib.key_session` (the control focused), types 3 warm-up
keys, writes the file `ready` (its process id), waits for `go`, sends one `key` request for each
code point of `keys.text`, writes `ran`, and waits for `quit`. The files are in the current
directory (the protocol of tools/ios/perf/callgrind-loop.py)."""
import json
import os
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import frame_budget_lib as fb  # noqa: E402

page = json.loads(Path(sys.argv[2]).read_text())
replay = fb.replay_module()
lib = replay.load(sys.argv[1])
call, script, _ = fb.key_session(replay, lib, page)
for ch in "abc":
    call(b"", {"op": "scriptSession", "action": "key", "session": script, "text": ch})
Path("ready").write_text(str(os.getpid()))
while not Path("go").exists():
    time.sleep(0.05)
for ch in page["keys"]["text"]:
    call(b"", {"op": "scriptSession", "action": "key", "session": script, "text": ch})
Path("ran").write_text("")
while not Path("quit").exists():
    time.sleep(0.05)
