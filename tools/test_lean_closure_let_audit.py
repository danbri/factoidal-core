#!/usr/bin/env python3
"""Self-test of tools/lean-closure-let-audit.py: the shapes that cost time are listed, the
shapes that do not are not, and the line numbers are right after a block comment."""
import os
import subprocess
import sys
import tempfile

TOOL = os.path.join(os.path.dirname(os.path.abspath(__file__)), "lean-closure-let-audit.py")

SRC = """/-- A doc comment
of two lines. -/
def memoOn (f : String → α) (keys : List String) : String → α :=
  let m := keys.foldl (fun acc _ => acc) []
  fun v => f v

/- a block
comment -/
private def tsAbbreviator (table : List String) : String → String :=
  let ix := table.length
  fun iri => iri ++ toString ix

def fine (n : Nat) : Nat := let y := n; y + 1

def alsoFine (n : Nat) : Nat → Nat := fun x => x + n

def onCycleFn (es : List Nat) : Nat → Bool :=
  let d := es.length
  fun v => v == d
"""

EXPECT_LISTED = {("memoOn", 3), ("tsAbbreviator", 9)}


def main():
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "T.lean")
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(SRC)
        out = subprocess.run([sys.executable, TOOL, d], capture_output=True, text=True)
        listed = set()
        allowed = set()
        for line in out.stdout.splitlines():
            if line.startswith(path) or ":" in line and line.split(":")[0].endswith("T.lean"):
                parts = line.split(":")
                name = parts[2].strip().split(" ")[0]
                (allowed if "(allowed" in line else listed).add((name, int(parts[1])))
        failures = 0
        if listed != EXPECT_LISTED:
            print(f"FAIL listed {sorted(listed)}, expected {sorted(EXPECT_LISTED)}")
            failures += 1
        if {n for n, _ in allowed} != {"onCycleFn"}:
            print(f"FAIL allowed {sorted(allowed)}")
            failures += 1
        gate = subprocess.run([sys.executable, TOOL, "--max", "1", d], capture_output=True, text=True)
        if gate.returncode != 1:
            print(f"FAIL --max 1 gave exit {gate.returncode}, expected 1")
            failures += 1
        gate = subprocess.run([sys.executable, TOOL, "--max", "2", d], capture_output=True, text=True)
        if gate.returncode != 0:
            print(f"FAIL --max 2 gave exit {gate.returncode}, expected 0")
            failures += 1
        empty = subprocess.run([sys.executable, TOOL, os.path.join(d, "none")],
                               capture_output=True, text=True)
        if empty.returncode != 2:
            print(f"FAIL a missing path gave exit {empty.returncode}, expected 2")
            failures += 1
    print(f"test_lean_closure_let_audit: {5 - failures} pass, {failures} fail (out of 5)")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
