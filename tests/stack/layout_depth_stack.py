#!/usr/bin/env python3
"""Stack use of the engine's layout, by element nesting depth (iPhone crash of 2026-12-07).

The engine lays out the document tree by recursion (`Layout.layoutTask`, `flexRow`,
`gridLayoutH`): its stack grows with the nesting depth of the page. On 2026-12-07 the iPhone
host called the engine on the main thread (1 MiB of stack) and the Guardian home page
overflowed it (https://github.com/danbri/factoidal-core/issues/1473). The hosts now call the
engine on a thread with 64 MiB (`tools/ios/view-host/src/engine_thread.rs`); the desktop hosts
use threads with 8 MiB or more.

This test loads the engine library and lays out pages of nested `div` elements (display block,
flex, grid, and flex and grid in turn) in a child process whose thread has a set stack size, so
an overflow ends the child, not the test. Checks:

1. At the stack of the hosts' engine thread (64 MiB) each kind lays out at the deepest depth
   that the engine accepts (`DEPTH_ACCEPTED`).
2. The stack that one nesting level needs, measured between depth 16 and depth 48 by bisection,
   stays under `PER_LEVEL_BUDGET`; and the stack for the deepest accepted page stays under the
   smallest host stack (8 MiB, the desktop main thread). A layout change that makes each level
   use more stack fails here before a page crashes a phone.
3. Expected failure, https://github.com/danbri/factoidal-core/issues/1506: a page nested deeper
   than the engine's limit is refused as a whole ("unsupported HTML nesting depth (maximum
   64)"). Chromium and WebKit lay such a page out: their HTML parser puts an element that would
   be deeper than 512 (`kMaximumHTMLParserDOMTreeDepth` in Chromium's
   `html_construction_site.cc`, `maximumHTMLParserDOMTreeDepth` in WebKit's
   `HTMLConstructionSite`) as a sibling at depth 512. The case turns this test red when it
   passes.

Usage: python3 tests/stack/layout_depth_stack.py --lib PATH/libweb-render.so [--table]
"""
import argparse
import os
import subprocess
import sys
import tempfile

KINDS = ["block", "flex", "grid", "mixed"]
# The deepest page of nested divs (inside body) that the engine lays out, measured 2026-12-07.
DEPTH_ACCEPTED = 56
HOST_STACK_KIB = 64 * 1024
SMALLEST_HOST_STACK_KIB = 8 * 1024
# Measured 2026-12-07, Linux x86-64, -O3 engine: 26 KiB per level (block 943 KiB at depth 32,
# 1,358 KiB at depth 48). The budget is above the spread of the measure (16 KiB steps of the
# bisection), so a change of a few frames does not fail it; a new large frame does.
PER_LEVEL_BUDGET_KIB = 40
DEEP = 100

PROBE = r'''
#define _GNU_SOURCE
#include <dlfcn.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
typedef void *(*new_t)(void);
typedef uint8_t *(*callbin_t)(void *, const char *, const char *, uint32_t, uint32_t, uint32_t *);
static const char *lib_path, *kind; static int depth;
static char *page(int n) {
  char *s = malloc((size_t)n * 64 + 256); size_t at = 0;
  at += sprintf(s + at, "<!doctype html><html><body>");
  for (int i = 0; i < n; i++) {
    const char *d = !strcmp(kind, "block") ? "block" : !strcmp(kind, "flex") ? "flex" :
      !strcmp(kind, "grid") ? "grid" : (i % 2 ? "grid" : "flex");
    at += sprintf(s + at, "<div style=\"display:%s;padding:1px\">", d);
  }
  at += sprintf(s + at, "x");
  for (int i = 0; i < n; i++) at += sprintf(s + at, "</div>");
  sprintf(s + at, "</body></html>");
  return s;
}
static void *run(void *arg) {
  (void)arg;
  void *h = dlopen(lib_path, RTLD_NOW);
  if (!h) { fprintf(stderr, "%s\n", dlerror()); _exit(3); }
  new_t nw = (new_t)dlsym(h, "web_session_new");
  callbin_t cb = (callbin_t)dlsym(h, "web_session_call_bin");
  void *s = nw(); uint32_t len = 0;
  uint8_t *r = cb(s, page(depth), "{\"op\":\"render\",\"checks\":false}", 390, 844, &len);
  /* The packet: three words, the section lengths, then the JSON head. */
  if (len >= 12 && r) {
    uint32_t json_len, count; memcpy(&json_len, r + 4, 4); memcpy(&count, r + 8, 4);
    const char *head = (const char *)r + 12 + 4 * count;
    if (12 + 4 * count + json_len <= len && json_len < 200 && memmem(head, json_len, "\"error\"", 7)) {
      fwrite(head, 1, json_len, stdout); printf("\n"); fflush(stdout); _exit(4);
    }
  }
  printf("laid out %u\n", len); fflush(stdout); _exit(0);
}
int main(int argc, char **argv) {
  if (argc != 5) return 2;
  lib_path = argv[1]; depth = atoi(argv[2]); size_t kib = strtoul(argv[3], 0, 10); kind = argv[4];
  pthread_attr_t a; pthread_attr_init(&a); pthread_attr_setstacksize(&a, kib * 1024);
  pthread_t t; if (pthread_create(&t, &a, run, 0)) return 2;
  pthread_join(t, 0); return 0;
}
'''

results = []


def check(what, ok, detail=""):
    results.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + what + (f" ({detail})" if detail else ""), flush=True)


def outcome(probe, lib, depth, kib, kind):
    """'ok', 'refused' (the engine's depth error) or 'crashed' (stack overflow or other)."""
    run = subprocess.run([probe, lib, str(depth), str(kib), kind], capture_output=True, text=True,
                         timeout=300)
    if run.returncode == 0 and run.stdout.startswith("laid out"):
        return "ok", ""
    if run.returncode == 4:
        return "refused", run.stdout.strip()
    return "crashed", f"rc {run.returncode} {run.stderr.strip()[-120:]}"


def needed_kib(probe, lib, depth, kind):
    """The least stack (KiB, within 16) at which the page lays out."""
    lo, hi = 64, HOST_STACK_KIB
    if outcome(probe, lib, depth, hi, kind)[0] != "ok":
        return None
    while hi - lo > 16:
        mid = (lo + hi) // 2
        if outcome(probe, lib, depth, mid, kind)[0] == "ok":
            hi = mid
        else:
            lo = mid
    return hi


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lib", required=True, help="the engine library (libweb-render.so)")
    parser.add_argument("--table", action="store_true", help="also print the stack needed at "
                        "depths 1, 8, 16, 32, 48 and DEPTH_ACCEPTED for each kind")
    args = parser.parse_args()
    lib = os.path.abspath(args.lib)
    with tempfile.TemporaryDirectory() as tmp:
        source = os.path.join(tmp, "probe.c")
        probe = os.path.join(tmp, "probe")
        with open(source, "w", encoding="utf-8") as out:
            out.write(PROBE)
        subprocess.run(["cc", "-O1", "-o", probe, source, "-ldl", "-lpthread"], check=True)

        for kind in KINDS:
            got, detail = outcome(probe, lib, DEPTH_ACCEPTED, HOST_STACK_KIB, kind)
            check(f"{kind}: depth {DEPTH_ACCEPTED} lays out on the hosts' engine stack "
                  f"({HOST_STACK_KIB // 1024} MiB)", got == "ok", detail)
        for kind in ["block", "mixed"]:
            low = needed_kib(probe, lib, 16, kind)
            high = needed_kib(probe, lib, 48, kind)
            if low is None or high is None:
                check(f"{kind}: stack for each nesting level measured", False, "did not lay out")
                continue
            per_level = (high - low) / 32
            deepest = high + per_level * (DEPTH_ACCEPTED - 48)
            check(f"{kind}: stack for each nesting level at most {PER_LEVEL_BUDGET_KIB} KiB",
                  per_level <= PER_LEVEL_BUDGET_KIB,
                  f"{per_level:.1f} KiB; depth 16 {low} KiB, depth 48 {high} KiB")
            check(f"{kind}: depth {DEPTH_ACCEPTED} needs less than the smallest host stack "
                  f"({SMALLEST_HOST_STACK_KIB // 1024} MiB)", deepest < SMALLEST_HOST_STACK_KIB,
                  f"about {deepest:.0f} KiB")

        # Expected failure: https://github.com/danbri/factoidal-core/issues/1506.
        got, detail = outcome(probe, lib, DEEP, HOST_STACK_KIB, "mixed")
        if got == "ok":
            check(f"XPASS depth {DEEP} lays out: make it a check and close "
                  "https://github.com/danbri/factoidal-core/issues/1506", False)
        else:
            print(f"XFAIL depth {DEEP} is {got} ({detail}): "
                  "https://github.com/danbri/factoidal-core/issues/1506")

        if args.table:
            for kind in KINDS:
                row = [f"d{d}={needed_kib(probe, lib, d, kind)}KiB"
                       for d in (1, 8, 16, 32, 48, DEPTH_ACCEPTED)]
                print(f"{kind}: " + " ".join(row))

    print(f"{sum(results)} pass, {len(results) - sum(results)} fail (out of {len(results)}), "
          "1 expected failure")
    return 0 if all(results) else 1


if __name__ == "__main__":
    sys.exit(main())
