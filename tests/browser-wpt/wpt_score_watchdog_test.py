"""The runner's limits (issue 1564), end to end with a stand-in for testharness-run.ts.

The stand-in runs a list as the real runner does (a START line on standard error, one JSON
line per name, names already in the results file skipped). Some names misbehave:
`threads` starts threads without end, `files` opens files without end, `children` starts
processes without end, `hang` never answers. `wpt-score.py run` must kill each one's whole
process group, record it, and go on with the list.

  python3 tests/browser-wpt/wpt_score_watchdog_test.py              # the test
  python3 tests/browser-wpt/wpt_score_watchdog_test.py --stand-in   # (the stand-in itself)
"""
import json, os, subprocess, sys, tempfile, threading, time, unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
MARK = "wpt-score-watchdog-test-child"


def stand_in(argv):
    lst = argv[argv.index("--list") + 1]
    jsonl = argv[argv.index("--jsonl") + 1]
    done = set()
    if os.path.exists(jsonl):
        done = {json.loads(l)["file"] for l in open(jsonl) if l.strip()}
    for name in [l.strip().lstrip("/") for l in open(lst) if l.strip()]:
        if name in done:
            continue
        print("START " + name, file=sys.stderr, flush=True)
        if "threads" in name:
            while True:
                threading.Thread(target=time.sleep, args=(3600,), daemon=True).start()
                time.sleep(0.005)
        if "files" in name:
            held = []
            while True:
                held.append(os.pipe())
                time.sleep(0.002)
        if "children" in name:
            while True:
                subprocess.Popen([sys.executable, "-c", "import time; time.sleep(3600)", MARK])
                time.sleep(0.02)
        if "escape" in name:
            # a child in a session of its own (outside the process group), then a hang
            subprocess.Popen([sys.executable, "-c", "import time; time.sleep(3600)", MARK], start_new_session=True)
            time.sleep(3600)
        if "hang" in name:
            time.sleep(3600)
        with open(jsonl, "a") as f:
            f.write(json.dumps({"file": name, "harness": "OK", "subtests": []}) + "\n")
        print("OK " + name, file=sys.stderr, flush=True)


class WatchdogTest(unittest.TestCase):
    @unittest.skipUnless(os.path.isdir("/proc/self/task"), "the limits need /proc (Linux)")
    def test_runner_kills_and_goes_on(self):
        with tempfile.TemporaryDirectory() as d:
            names = ["a/ok1.html", "a/threads.html", "a/files.html", "a/children.html", "a/hang.html", "a/escape.html", "a/ok2.html"]
            Path(d, "names.list").write_text("".join("/" + n + "\n" for n in names))
            env = dict(os.environ, WPT_SCORE_TEST_RUNNER=str(Path(__file__).resolve()) + "-stand-in")
            # the stand-in is this file with --stand-in (WPT_SCORE_TEST_RUNNER names a script)
            shim = Path(d, "stand_in.py")
            shim.write_text(f"import sys; sys.argv[1:1] = ['--stand-in']; exec(open({str(Path(__file__).resolve())!r}).read())\n")
            env["WPT_SCORE_TEST_RUNNER"] = str(shim)
            t0 = time.time()
            r = subprocess.run([sys.executable, str(HERE / "wpt-score.py"), "run", "--files", "--list", str(Path(d, "names.list")),
                                "--dir", str(Path(d, "out")), "--wpt-root", d, "--native-engine", "none", "--jobs", "1",
                                "--stall", "6", "--poll", "0.2", "--max-test-threads", "64", "--max-test-fds", "200",
                                "--max-test-procs", "8", "--max-hours", "0.05"],
                               env=env, capture_output=True, text=True, timeout=170)
            took = time.time() - t0
            lines = [json.loads(l) for l in Path(d, "out", "part0.jsonl").read_text().splitlines() if l.strip()]
            by = {l["file"]: l for l in lines}
            self.assertEqual(set(by), set(names), r.stderr)
            self.assertEqual(by["a/ok1.html"]["harness"], "OK")
            self.assertEqual(by["a/ok2.html"]["harness"], "OK")
            for n, word in (("a/threads.html", "threads"), ("a/files.html", "open files"), ("a/children.html", "processes")):
                self.assertEqual(by[n]["harness"], "CRASH", by[n])
                self.assertIn("runner watchdog", by[n]["message"])
                self.assertIn(word, by[n]["message"])
            self.assertEqual(by["a/hang.html"]["harness"], "STALL")
            self.assertEqual(by["a/escape.html"]["harness"], "STALL")
            self.assertIn("process group", by["a/hang.html"]["message"])
            # each misbehaving name is stopped in seconds, not at --stall
            self.assertLess(took, 60, r.stderr)
            # nothing the stand-in started is left: no process holds the run's list
            time.sleep(0.5)
            left = subprocess.run(["pgrep", "-f", f"{shim}|{MARK}"], capture_output=True, text=True).stdout.split()
            self.assertEqual(left, [])
            peaks = json.loads(Path(d, "out", "watchdog-peaks.json").read_text())
            self.assertEqual(peaks["limits"]["test_threads"], 64)


if __name__ == "__main__":
    if "--stand-in" in sys.argv:
        sys.argv.remove("--stand-in")
        stand_in(sys.argv[1:])
    else:
        unittest.main()
