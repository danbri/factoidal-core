#!/usr/bin/env python3
"""Checks of memory by owner in BubblePopView (BubblePopMemory.h), and of the layer pool fields.

On any machine: kBubblePopMiOptionOsTag is mi_option_os_tag of the pinned mimalloc (compiled against
its mimalloc.h when a copy is on this machine); the pin of build_device_lib.py is the version that
the header names; the app tags mimalloc's regions in main before UIApplicationMain; the view reads
-BubblePopMemoryOwners from the launch arguments only and writes memoryOwners and unmappedMb; the
view reads the 14 layer values of layers.rs and writes texturesCreated, poolReuses and poolBytes.
On a Mac (clang with Foundation): compiles and runs test_memory_owners.m.
Prints one line per check and "N pass, M fail (out of T)"; exit 1 when a check fails.
"""
import glob
import os
import platform
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", ".."))
results = []


def check(what, ok):
    results.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + what)


header = open(os.path.join(HERE, "BubblePopMemory.h"), encoding="utf-8").read()
view = open(os.path.join(HERE, "BubblePopView.m"), encoding="utf-8").read()
probe = open(os.path.join(HERE, "Probe.m"), encoding="utf-8").read()
build = open(os.path.join(HERE, "build_device_lib.py"), encoding="utf-8").read()
layers = open(os.path.join(ROOT, "labs", "demos", "foafnaut", "native-desktop", "src", "layers.rs"),
              encoding="utf-8").read()

index = int(re.search(r"kBubblePopMiOptionOsTag = (\d+)", header).group(1))
pin = re.search(r'MIMALLOC_TAG = "(v[\d.]+)"', build).group(1)
check(f"the header names the pinned mimalloc {pin}", f"mimalloc {pin}" in header)

candidates = [os.environ.get("BUBBLEPOP_MIMALLOC_SRC", "")] + sorted(
    glob.glob(os.path.join(ROOT, "labs", "demos", "foafnaut", ".build", "*", "*", f"mimalloc-{pin}")))
src = next((c for c in candidates if c and os.path.isfile(os.path.join(c, "include", "mimalloc.h"))), None)
if src:
    with tempfile.TemporaryDirectory() as tmp:
        prog = os.path.join(tmp, "ostag.c")
        open(prog, "w").write('#include <mimalloc.h>\n#include <stdio.h>\n'
                              'int main(void){printf("%d\\n",(int)mi_option_os_tag);return 0;}\n')
        exe = os.path.join(tmp, "ostag")
        built = subprocess.run(["cc", "-I", os.path.join(src, "include"), prog, "-o", exe])
        value = subprocess.run([exe], capture_output=True, text=True).stdout.strip() if built.returncode == 0 else ""
        check(f"mi_option_os_tag of mimalloc.h is {index} (found {value})", value == str(index))
else:
    print(f"SKIP mi_option_os_tag (no mimalloc-{pin} source here; set BUBBLEPOP_MIMALLOC_SRC)")

# mimalloc tags its regions only where VM_MAKE_TAG is defined (prim.c unix_mmap_fd). prim.c includes
# <mach/vm_statistics.h> only for macOS, so the device build must force that include, or the os_tag
# option has no effect on the phone (phone build 10: no leanHeap group, mimalloc in "other").
defines = re.search(r"MIMALLOC_DEFINES = \[(.*?)\]", build, re.S).group(1)
check("build_device_lib.py compiles mimalloc with -include mach/vm_statistics.h (VM_MAKE_TAG on iOS)",
      re.search(r'"-include",\s*"mach/vm_statistics.h"', defines) is not None)
if src:
    prim = open(os.path.join(src, "src", "prim", "unix", "prim.c"), encoding="utf-8").read()
    guard = re.search(r"#if ([^\n]*)\n\s*#include <mach/vm_statistics.h>", prim)
    check("mimalloc prim.c includes mach/vm_statistics.h only for macOS (so the forced include is needed): "
          + (guard.group(1).strip() if guard else "no guard found"),
          guard is not None and "TARGET_OS_OSX" in guard.group(1))
    check("mimalloc prim.c tags mmap regions with VM_MAKE_TAG(mi_option_os_tag)",
          re.search(r"#if defined\(VM_MAKE_TAG\)[^#]*mi_option_get\(mi_option_os_tag\)", prim, re.S) is not None)

main = probe.split("int main(")[1]
check("main tags mimalloc's regions before UIApplicationMain",
      "BubblePopTagMimallocMemory();" in main
      and main.index("BubblePopTagMimallocMemory();") < main.index("UIApplicationMain("))


def guards_of(text, needle):
    """The preprocessor conditions (#if/#ifdef/#ifndef lines, with #else and #elif marks) that
    hold the first line containing needle, outermost first; None when no line has it."""
    stack = []
    for line in text.splitlines():
        s = line.strip()
        if re.match(r"#\s*if(n?def)?\b", s):
            stack.append(s)
        elif re.match(r"#\s*(else|elif)\b", s) and stack:
            stack[-1] = stack[-1] + " / " + s
        elif re.match(r"#\s*endif\b", s) and stack:
            stack.pop()
        elif needle in s:
            return tuple(stack)
    return None


def same_guard(text):
    imp = guards_of(text, '#import "BubblePopMemory.h"')
    call = guards_of(text, "BubblePopTagMimallocMemory();")
    return imp is not None and call is not None and imp == call, imp, call


ok, imp, call = same_guard(probe)
check(f"Probe.m: the mimalloc tag call and the BubblePopMemory.h import have the same guard "
      f"(import {list(imp or [])}, call {list(call or [])}); the plain probe of build-probe.sh "
      f"has no -DBUBBLEPOP_VIEW_PROBE", ok)
check("Probe.m: the call is under BUBBLEPOP_VIEW_PROBE, the configuration that links mimalloc",
      call is not None and any("BUBBLEPOP_VIEW_PROBE" in g for g in call))
# Mutation: the defect of 39654b52a (import guarded, call not) must fail the same-guard check.
broken = ('#ifdef BUBBLEPOP_VIEW_PROBE\n#import "BubblePopMemory.h"\n#endif\n'
          'int main(void) {\n    BubblePopTagMimallocMemory();\n}\n')
check("the same-guard check fails an unguarded call with a guarded import", not same_guard(broken)[0])
trace_options = view.split("- (void)readTraceOptions")[1].split("\n}\n")[0]
check("-BubblePopMemoryOwners is read from the launch arguments",
      "volatileDomainForName:NSArgumentDomain" in trace_options and "kMemoryOwnersKey" in trace_options)
check("the view writes memoryOwners and unmappedMb",
      'more[@"memoryOwners"]' in view and 'more[@"unmappedMb"]' in view)

count = int(re.search(r"LAYER_STAT_VALUES: usize = (\d+)", layers).group(1))
check(f"the view reads the {count} layer values of layers.rs", f"kLayerStats = {count}," in view)
order = re.search(r"/// In this order: (.*?)\n    pub fn values", layers, re.S).group(1)
names = [n.strip(" .\n/") for n in order.replace("///", "").split(",")]
for key, field, record in (("kLayerTexturesCreated", "texturesCreated", "texturesNew"),
                           ("kLayerPoolReuses", "poolReuses", "poolReuses"),
                           ("kLayerPoolBytes", "poolBytes", "poolMb")):
    at = int(re.search(key + r" = (\d+)", view).group(1))
    check(f"{key} = {at} is {field} in layers.rs, record field {record}",
          names[at] == field and f'fields[@"{record}"]' in view)
check("-BubblePopTexturePoolMiB is read from the launch arguments and goes to bpk_view_set_texture_pool",
      '@"BubblePopTexturePoolMiB"' in view and "bpk_view_set_texture_pool(_host" in view)
check("the pool is off by default (layers.rs POOL_BUDGET_BYTES = 0)",
      re.search(r"pub const POOL_BUDGET_BYTES: u64 = 0;", layers) is not None)

sys.path.insert(0, HERE)
import phone_lib  # noqa: E402

plan = {name: args for name, _, args, _ in phone_lib.parse_run_list(os.path.join(HERE, "perf", "build-10-runs.txt"))}
check("the build 10 run list: the default run has -BubblePopMemoryOwners 1",
      plan.get("b10-default") == ["-BubblePopMemoryOwners", "1"])
check("the build 10 run list: the pool run has a 16 MiB pool and frame stats",
      "-BubblePopTexturePoolMiB" in plan.get("b10-pool16", [])
      and plan["b10-pool16"][plan["b10-pool16"].index("-BubblePopTexturePoolMiB") + 1] == "16"
      and "-BubblePopFrameStats" in plan["b10-pool16"])
plan_text = open(os.path.join(HERE, "perf", "build-10-runs.txt"), encoding="utf-8").read()
groups = set(re.findall(r'return @"(\w+)"', header))
check(f"the run list says what each owner group means ({', '.join(sorted(groups))})",
      all(f"#     {g}" in plan_text for g in groups) and "unmappedMb" in plan_text)

if platform.system() == "Darwin":
    with tempfile.TemporaryDirectory() as tmp:
        exe = os.path.join(tmp, "test_memory_owners")
        built = subprocess.run(["clang", "-fobjc-arc", "-framework", "Foundation", "-I", HERE,
                                os.path.join(HERE, "test_memory_owners.m"), "-o", exe])
        check("test_memory_owners.m compiles", built.returncode == 0)
        if built.returncode == 0:
            check("test_memory_owners.m passes", subprocess.run([exe]).returncode == 0)
else:
    print("SKIP test_memory_owners.m (needs a Mac: clang with Foundation)")

print(f"{sum(results)} pass, {len(results) - sum(results)} fail (out of {len(results)})")
sys.exit(0 if all(results) else 1)
