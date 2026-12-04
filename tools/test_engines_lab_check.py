#!/usr/bin/env python3
"""Tests of tools/engines-lab-check.py: the check finds what it is for (run: python3 tools/test_engines_lab_check.py)."""
import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("engines_lab_check", os.path.join(HERE, "engines-lab-check.py"))
tool = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tool)
REPO = os.environ.get("ENGINES_CHECK_REPO", os.path.dirname(HERE))
REF = os.environ.get("ENGINES_CHECK_REF")


class Changed(tool.Reader):
    """A reader that changes the text of one file."""

    def __init__(self, path, change):
        super().__init__(REPO, REF)
        self.path, self.change = path, change

    def read(self, path):
        text = super().read(path)
        return self.change(text) if path == self.path and text is not None else text


def count(label, got, wanted):
    ok = wanted(got)
    print(f"{'ok  ' if ok else 'FAIL'} {label}: {got}")
    return ok


results = []
calls, findings = tool.check_imports(tool.Reader(REPO, REF))
results.append(count("lean calls read from the script (at least 100)", len(calls), lambda n: n >= 100))
results.append(count("findings on the tree as it is", len(findings), lambda n: n == 0))

# The case of 2026-11-10: SVG.lean imports a formal module that CORE_MODULES does not have.
_, findings = tool.check_imports(Changed(tool.SCRIPT, lambda t: t.replace("CORE_MODULES=(Prim/FloatOfNat ", "CORE_MODULES=(")))
results.append(count("findings when Prim/FloatOfNat leaves CORE_MODULES", len(findings), lambda n: n >= 1))
results.append(count("  a finding names the module", sum("L4Factoidal.Prim.FloatOfNat" in f for f in findings), lambda n: n >= 1))

# A new import in a lab module that the script compiles.
_, findings = tool.check_imports(Changed("labs/demos/foafnaut/SVG.lean", lambda t: "import L4Factoidal.Not.Compiled\n" + t))
results.append(count("findings for a new import in SVG.lean", len(findings), lambda n: n == 1))

# A lab module that imports a lab module which the script compiles later (order).
_, findings = tool.check_imports(Changed("labs/demos/foafnaut/Graphics.lean", lambda t: "import SVG\n" + t))
results.append(count("findings for an import of a module compiled later", len(findings), lambda n: n == 1))

# Link lists. The case of 2026-12-03: Graphics.lean imports L4Factoidal.Prim.FloatOfNat and a link
# list with Graphics.o has no Core_Prim_FloatOfNat.o.
engines, findings = tool.check_links(tool.Reader(REPO, REF), calls)
results.append(count("link lists read from the script (at least 7)", len(engines), lambda n: n >= 7))
results.append(count("link findings on the tree as it is", len(findings), lambda n: n == 0))
_, findings = tool.check_links(Changed(tool.SCRIPT, lambda t: t.replace(
    'link_engine ui-engine _ui_init,_ui_step,_ui_free "$BUILD/obj/Graphics.o" "$BUILD/obj/Core_Prim_FloatOfNat.o"',
    'link_engine ui-engine _ui_init,_ui_step,_ui_free "$BUILD/obj/Graphics.o"')), calls)
results.append(count("link findings when ui-engine loses Core_Prim_FloatOfNat.o", findings, lambda f: len(f) == 1 and "ui-engine" in f[0] and "Core_Prim_FloatOfNat.o" in f[0]))
_, findings = tool.check_links(Changed("labs/demos/foafnaut/RenderPlan.lean", lambda t: "import L4Factoidal.Rendering.Scene\n" + t), calls)
results.append(count("link findings for a new import in RenderPlan.lean", len(findings), lambda n: n >= 1))
_, findings = tool.check_links(Changed(tool.SCRIPT, lambda t: t.replace('"$BUILD/obj/render_plan_shim.o"', '"$BUILD/obj/render_plan_shim.o" "$BUILD/obj/NoSuchModule.o"')), calls)
results.append(count("link findings for an object that no call compiles", len(findings), lambda n: n == 1))

# Header reader: comments, `module`, `public import`, `import all`, and a stop at the first command.
names = tool.imports_of("/- a\ncomment -/\nmodule\n-- note\npublic import A.B\nimport all C\nmeta import D\n\ndef x := 1\nimport NotAnImport\n")
results.append(count("imports read from a header", names, lambda n: n == ["A.B", "C", "D"]))

print(f"engines-lab-check tests: {sum(results)} pass, {len(results) - sum(results)} fail (out of {len(results)})")
sys.exit(0 if all(results) else 1)
