#!/usr/bin/env python3
"""Bookmarks and history in a remote LWS pod, against `factoidal lws-serve`, with the real engine
(issue https://github.com/danbri/factoidal-core/issues/1500).

    python3 tools/ios/test_pod_sync.py --lib labs/demos/foafnaut/.build/web-render/engines/libweb-render.so

Runs the ignored tests of `labs/demos/foafnaut/native-desktop/src/pod_tests.rs`: Lean decides every
request (`WebPod.lean`), the shared host loop (`native-core` `pod.rs`) carries each wire through the
socket and HTTP code that the iOS and Android view host includes (`socket_http1.rs`). The cases: a
bookmark goes to the pod and a second device reads it back; a removal reaches the pod; history goes
in a batch of 10 visits; a pod that is down keeps the change queued, the next try waits, and the
change goes when the pod is back; a pod with authorization on answers 401 and the change stays
queued; the desktop browser's profile (`profile.rs`, its `pod_tick` with the runner of `main.rs`)
writes a bookmark that the phone path reads back, and its Settings page shows the pod section.
Needs node and the npm package's wasm (`tools/fetch-builds.sh --set web`).
The case `xfail_address_bar_search_finds_history_kept_only_in_the_pod` is an expected failure of
https://github.com/danbri/factoidal-core/issues/1515; it passes while search misses pod-only history
and fails when search finds it (unexpected pass).
Prints "N pass, M fail, K expected failures (out of T)" and exits 1 on a failure.
"""
import argparse
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lib", required=True, help="the engine library (libweb-render.so; libweb-render.dylib on macOS)")
args = parser.parse_args()

env = dict(os.environ, FOAFNAUT_TEST_ENGINE=os.path.abspath(args.lib),
           FOAFNAUT_TEST_FACTOIDAL=os.path.join(REPO, "npm", "factoidal", "bin", "factoidal.mjs"))
run = subprocess.run(["cargo", "test", "--offline", "pod_tests", "--", "--ignored", "--test-threads=1"],
                     cwd=os.path.join(REPO, "labs", "demos", "foafnaut", "native-desktop"), env=env,
                     capture_output=True, text=True)
print(run.stdout[-4000:])
if run.returncode != 0:
    print(run.stderr[-4000:])
ok = len(re.findall(r"^test pod_tests::\S+ \.\.\. ok$", run.stdout, re.M))
failed = len(re.findall(r"^test pod_tests::\S+ \.\.\. FAILED$", run.stdout, re.M))
total = 4
if ok + failed != total:
    failed = total - ok
xf = len(re.findall(r"^test pod_tests::xfail_\S+ \.\.\. ok$", run.stdout, re.M))
print(f"{ok - xf} pass, {failed} fail, {xf} expected failures (out of {total})")
sys.exit(0 if ok == total and run.returncode == 0 else 1)
