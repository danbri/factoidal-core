#!/usr/bin/env python3
"""Checks of the thread CPU record of BubblePopView (BubblePopThreads.h, -BubblePopThreadCpu 1).

Source checks (any machine): the option is read from the launch arguments only and is off by
default; the walk gives back every thread port and the thread list on every path after
task_threads succeeds; the record carries the process CPU time beside the groups; the first walk is
made when the option is read. A mutation case (a walk without vm_deallocate) must fail the check.
On a Mac (clang with Foundation): compiles and runs test_thread_cpu.m.
Tracking: https://github.com/danbri/factoidal-core/issues/1381 (frame path).
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
header = open(os.path.join(HERE, "BubblePopThreads.h"), encoding="utf-8").read()
view = open(os.path.join(HERE, "BubblePopView.m"), encoding="utf-8").read()
passed = failed = 0


def check(name, ok):
    global passed, failed
    print(("PASS " if ok else "FAIL ") + name)
    if ok:
        passed += 1
    else:
        failed += 1


def walk_body(text):
    start = text.find("static NSDictionary *BubblePopThreadCpu(")
    if start < 0:
        return ""
    end = text.find("\n}\n", start)
    return text[start:end + 2]


def gives_back(text):
    """True when the walk deallocates each port inside the loop, the list after it, and has no
    return between task_threads and vm_deallocate."""
    body = walk_body(text)
    t = body.find("task_threads(")
    loop = body.find("for (mach_msg_type_number_t i = 0; i < count; i++)", t)
    port = body.find("mach_port_deallocate(mach_task_self(), list[i]);", loop)
    vm = body.find("vm_deallocate(mach_task_self(), (vm_address_t)list,", port)
    if min(t, loop, port, vm) < 0:
        return False
    after_check = body.find("\n", t)  # the `return nil` on failure is on the task_threads line
    return "return" not in body[after_check:vm]


check("BubblePopThreads.h: each thread port and the list are given back", gives_back(header))
mutant = header.replace("vm_deallocate(mach_task_self(), (vm_address_t)list,", "(void)(")
check("mutation: a walk without vm_deallocate fails the check", not gives_back(mutant))
mutant2 = header.replace("        mach_port_deallocate(mach_task_self(), list[i]);",
                         "        if (fresh > 99) return nil;\n        mach_port_deallocate(mach_task_self(), list[i]);", 1)
check("mutation: a return before vm_deallocate fails the check", mutant2 != header and not gives_back(mutant2))
check("the walk reads THREAD_EXTENDED_INFO and THREAD_IDENTIFIER_INFO",
      "THREAD_EXTENDED_INFO," in header and "THREAD_IDENTIFIER_INFO," in header)
check("the record has the process time beside the groups",
      'out[@"process"]' in header and 'out[@"sum"]' in header)
for group in ("main", "sound", "gpu", "unnamed", "named"):
    check(f"group {group} is in the record", f'@"{group}"' in header)
check("-BubblePopThreadCpu is read from the launch arguments only",
      'kThreadCpuKey = @"BubblePopThreadCpu"' in view and "args[kThreadCpuKey]" in view
      and "standardUserDefaults integerForKey:kThreadCpuKey" not in view)
check("off by default: the record walks only when the option is 1",
      re.search(r"if \(_threadCpu\) \{\s*NSDictionary \*threadCpu = BubblePopThreadCpu\(_threadCpuLast, cpuMs\);",
                view) is not None
      and "[threadCpu integerValue] == 1" in view)
check("the first walk is made when the option is read",
      re.search(r"if \(_threadCpu\) \{[^}]*_threadCpuLast = \[NSMutableDictionary dictionary\];\s*"
                r"BubblePopThreadCpu\(_threadCpuLast, 0\);", view) is not None)
check("BubblePopView.m imports BubblePopThreads.h", '#import "BubblePopThreads.h"' in view)
# pthread_main_thread_np is not declared in the public iOS SDK: the Mac precheck of phone build 13
# stopped on it (2026-12-04). The Linux gates do not compile Objective-C, so this is a source check.
check("the main thread id is read with pthread_main_np (public API)",
      "pthread_main_np() != 0" in header and "pthread_main_thread_np()" not in header)

if shutil.which("clang") and sys.platform == "darwin":
    with tempfile.TemporaryDirectory() as tmp:
        exe = os.path.join(tmp, "test_thread_cpu")
        built = subprocess.run(["clang", "-fobjc-arc", "-framework", "Foundation", "-I", HERE,
                                os.path.join(HERE, "test_thread_cpu.m"), "-o", exe])
        check("test_thread_cpu.m compiles", built.returncode == 0)
        if built.returncode == 0:
            check("test_thread_cpu.m passes", subprocess.run([exe]).returncode == 0)
else:
    print("SKIP test_thread_cpu.m (needs a Mac: clang with Foundation)")

print(f"{passed} pass, {failed} fail (out of {passed + failed})")
sys.exit(1 if failed else 0)
