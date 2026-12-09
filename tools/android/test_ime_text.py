#!/usr/bin/env python3
"""Linux test of the Android keyboard path (issue https://github.com/danbri/factoidal-core/issues/1495).

Compiles tools/android/app/.../ImeText.java (no Android class) with tests/ImeTextTest.java and
runs it: the edit sequences of a composing keyboard (Gboard) and of a per-letter keyboard must
give the address field the typed text, and Go must send Return after it. Then checks that
PageView's input connection sends every edit through ImeText (setComposingText,
finishComposingText, ACTION_MULTIPLE) and that showKeyboard calls restartInput.

Defect this test would have found (owner, 2026-12-08, moto g06: "i couldn't type in and visit an
url"): composing text stayed in BaseInputConnection's own buffer and went out as one
ACTION_MULTIPLE key event, which PageView dropped. Needs javac and java (JDK 17 or later).
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
JAVA = os.path.join(HERE, "app", "java", "org", "factoidal", "foafnaut", "android")
results = []


def check(what, ok, detail=""):
    results.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + what + ("" if ok or not detail else "  " + detail))


def main():
    if not shutil.which("javac") or not shutil.which("java"):
        print("FAIL javac and java are needed (apt-get install -y openjdk-17-jdk-headless)")
        return 1
    with tempfile.TemporaryDirectory() as out:
        r = subprocess.run(["javac", "-d", out, os.path.join(JAVA, "ImeText.java"),
                            os.path.join(HERE, "tests", "ImeTextTest.java")], capture_output=True, text=True)
        check("ImeText compiles with no Android class", r.returncode == 0, r.stderr)
        if r.returncode == 0:
            r = subprocess.run(["java", "-cp", out, "org.factoidal.foafnaut.android.ImeTextTest"],
                               capture_output=True, text=True)
            print(r.stdout, end="")
            check("ImeText edit sequences", r.returncode == 0, r.stderr)
    pv = open(os.path.join(JAVA, "PageView.java")).read()
    conn = pv[pv.index("onCreateInputConnection"):pv.index("public boolean onKeyDown")]
    for name, call in [("setComposingText", "ime.compose"), ("commitText", "ime.commit"),
                       ("finishComposingText", "ime.finish"), ("deleteSurroundingText", "ime.delete"),
                       ("performEditorAction", "ime.action")]:
        m = re.search(r"boolean %s\([^)]*\)\s*\{[^}]*%s\(" % (name, re.escape(call)), conn)
        check("the input connection's %s goes to %s" % (name, call), m is not None)
    check("ACTION_MULTIPLE key events go to ImeText", "ACTION_MULTIPLE" in conn and "ime.characters" in conn)
    show = pv[pv.index("void showKeyboard"):pv.index("private final ImeText ime")]
    check("showKeyboard calls restartInput before showSoftInput",
          "imm.restartInput(this)" in show and show.index("imm.restartInput(this)") < show.index("showSoftInput"))
    # Issue 1555: the paste key above the keyboard sends the Command-V key fact; the engine asks
    # for the clipboard (host action paste), and the key shows only with the keyboard.
    act = open(os.path.join(JAVA, "FoafnautActivity.java"), encoding="utf-8").read()
    native = open(os.path.join(JAVA, "BubblePopNative.java"), encoding="utf-8").read()
    check("the paste key sends Command-V as a key fact",
          "BubblePopNative.key(h, BubblePopNative.KEY_DOWN,\n                BubblePopNative.HID_V, BubblePopNative.FLAG_COMMAND)" in act
          and "HID_V = 0x19" in native and "FLAG_COMMAND = 2" in native)
    check("the paste key shows only while the keyboard shows",
          "pasteKey.setVisibility(keyboard ? android.view.View.VISIBLE : android.view.View.GONE);" in act
          and "pasteKey.setVisibility(android.view.View.GONE);" in act)
    n = sum(results)
    print("%d pass, %d fail (out of %d)" % (n, len(results) - n, len(results)))
    return 0 if all(results) else 1


if __name__ == "__main__":
    sys.exit(main())
