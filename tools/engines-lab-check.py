#!/usr/bin/env python3
"""Checks of the engines build (labs/demos/foafnaut/build-engines.sh) that need no Emscripten and no Deno.

The job `foafnaut-engines` of danbri/factoidal-builds runs build-engines.sh. A cloud container
cannot run that script (it needs Deno and, for the wasm part, Emscripten), so two kinds of failure
were found only in CI:

  imports  A module that the script compiles, or a test that it runs, imports a module that the
           script has not compiled before it. LEAN_PATH has the script's own .build/olean first,
           so Lean looks there for every L4Factoidal module (2026-11-10, 2026-11-27).
  links    An engine's link list does not have the object of a module that one of its modules
           imports, directly or through another module (2026-12-03 to 2026-12-04: Graphics.lean
           got `import L4Factoidal.Prim.FloatOfNat`; three link lists had no
           Core_Prim_FloatOfNat.o; wasm-ld: undefined symbol l_L4Factoidal_Prim_natToFloat).
  tests    A Lean test file that only build-engines.sh runs is stale after a change of the lab
           module that it tests (2026-12-02 to 2026-12-04: SVGCSSIntegrationTests.lean).

Use:
  python3 tools/engines-lab-check.py                 # imports and links check of the working tree
  python3 tools/engines-lab-check.py --ref origin/main
  python3 tools/engines-lab-check.py --tests         # also run the test files that only
        build-engines.sh runs, against the lab modules of a `build-web-render.sh --native` build
        (default --olean labs/demos/foafnaut/.build/web-render/olean; the formal library must be
        built in formal/lean4/.lake). A test whose imports that build does not have is listed as
        not run, never as a pass.

Exit code: 0 = no finding and no failed test; 1 = a finding or a failed test; 2 = the tool could
not read its inputs (it never reports a pass in that case).
"""
import argparse
import os
import re
import subprocess
import sys
import tempfile

SCRIPT = "labs/demos/foafnaut/build-engines.sh"
WEB_SCRIPT = "labs/demos/foafnaut/build-web-render.sh"
LAB = "labs/demos/foafnaut"
PROJECT = "formal/lean4"
TOOLCHAIN_ROOTS = {"Init", "Std", "Lean", "Lake"}


class Reader:
    """Reads repository files from the working tree, or from a git ref."""

    def __init__(self, repo, ref):
        self.repo, self.ref = repo, ref

    def read(self, path):
        if self.ref is None:
            full = os.path.join(self.repo, path)
            if not os.path.isfile(full):
                return None
            with open(full, encoding="utf-8") as handle:
                return handle.read()
        done = subprocess.run(["git", "-C", self.repo, "show", f"{self.ref}:{path}"],
                              capture_output=True, text=True)
        return done.stdout if done.returncode == 0 else None


def fail(message):
    print(f"engines-lab-check: {message}", file=sys.stderr)
    sys.exit(2)


def join_continuations(text):
    return re.sub(r"\\\n\s*", " ", text)


def arrays(text):
    """NAME=( ... ) assignments, with "${OTHER[@]}" expanded."""
    found = {}
    for match in re.finditer(r"^([A-Z_]+)=\(([^)]*)\)", text, re.M):
        items = []
        for token in match.group(2).split():
            inner = re.fullmatch(r'"\$\{([A-Z_]+)\[@\]\}"', token)
            if inner:
                if inner.group(1) not in found:
                    fail(f"array {inner.group(1)} is used before it is set in {SCRIPT}")
                items.extend(found[inner.group(1)])
            else:
                items.append(token.strip('"'))
        found[match.group(1)] = items
    return found


def lean_calls(text):
    """Every lean call of the script in order: (root, source path, output module or None,
    name of the C file that the call writes or None).

    Paths are relative to the repository root. A call inside a `for VAR in ...; do` loop gives
    one entry for each item of the loop."""
    known = arrays(text)
    calls = []
    lines = join_continuations(text).split("\n")
    index = 0
    while index < len(lines):
        line = lines[index]
        loop = re.match(r'\s*for (\w+) in (.*); do\s*$', line)
        if loop:
            body = []
            index += 1
            while index < len(lines) and lines[index].strip() != "done":
                body.append(lines[index])
                index += 1
            if index == len(lines):
                fail(f"no `done` for the loop `{line.strip()}` in {SCRIPT}")
            items = []
            for token in loop.group(2).split():
                inner = re.fullmatch(r'"\$\{([A-Z_]+)\[@\]\}"', token)
                items.extend(known.get(inner.group(1), []) if inner else [token.strip('"')])
            for item in items:
                local = {loop.group(1): item}
                for raw in body:
                    setting = re.match(r'\s*([A-Z_]+)="([^"]*)"\s*$', raw)
                    if setting:
                        local[setting.group(1)] = substitute(setting.group(2), local)
                        continue
                    call = one_call(raw, local)
                    if call:
                        calls.append(call)
        else:
            call = one_call(line, {})
            if call:
                calls.append(call)
        index += 1
    return calls


def substitute(text, local):
    def value(match):
        if match.group(1):  # ${name//\//_}: the value with each "/" as "_"
            return local[match.group(1)].replace("/", "_") if match.group(1) in local else match.group(0)
        name = match.group(2) or match.group(3)
        if name in local:
            return local[name]
        return match.group(0)
    return re.sub(r"\$\{(\w+)//\\//_\}|\$\{(\w+)\}|\$(\w+)", value, text)


def to_repo_path(text):
    text = text.replace("$PROJECT", PROJECT).replace("$LAB", LAB)
    return text if "$" not in text else None


def one_call(line, local):
    if '"$TOOLCHAIN/bin/lean"' not in line or line.lstrip().startswith("#"):
        return None
    line = substitute(line, local)
    if "--version" in line:
        return None
    root = re.search(r'-R "([^"]+)"', line)
    sources = re.findall(r'"([^"]+\.lean)"', line)
    if not root or not sources:
        fail(f"cannot read this lean call of {SCRIPT}: {line.strip()[:160]}")
    root_path, source = to_repo_path(root.group(1)), to_repo_path(sources[0])
    if root_path is None or source is None:
        fail(f"a variable is not known in this lean call of {SCRIPT}: {line.strip()[:160]}")
    output = re.search(r'-o "\$BUILD/olean/([^"]+)\.olean"', line)
    c_file = re.search(r'-c "\$BUILD/ir/([^"]+)\.c"', line)
    if c_file and "$" in c_file.group(1):
        fail(f"a variable is not known in the C file name of this lean call of {SCRIPT}: {line.strip()[:160]}")
    return (root_path, source, output.group(1).replace("/", ".") if output else None,
            c_file.group(1) if c_file else None)


def imports_of(source_text):
    """Module names of the import lines at the start of a Lean file."""
    names = []
    in_block = False
    for raw in source_text.split("\n"):
        line = raw.strip()
        if in_block:
            if "-/" in line:
                in_block = False
            continue
        if not line or line.startswith("--") or line in ("module", "prelude"):
            continue
        if line.startswith("/-"):
            in_block = "-/" not in line[2:]
            continue
        match = re.match(r"(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.«»]+)", line)
        if not match:
            break
        names.append(match.group(1))
    return names


def check_imports(reader):
    text = reader.read(SCRIPT)
    if text is None:
        fail(f"cannot read {SCRIPT}")
    calls = lean_calls(text)
    if len(calls) < 40:
        fail(f"only {len(calls)} lean calls found in {SCRIPT}: the reader of the script is broken")
    available, findings = set(), []
    for root, source, output, _c_name in calls:
        body = reader.read(source)
        if body is None:
            findings.append(f"{source}: the script compiles or runs this file and it does not exist")
            continue
        for name in imports_of(body):
            if name.split(".")[0] in TOOLCHAIN_ROOTS or name in available:
                continue
            findings.append(f"{source}: imports {name}, which {SCRIPT} has not compiled before "
                            f"this file (add it to CORE_MODULES or to the module list, in "
                            f"dependency order)")
        if output:
            available.add(output)
    return calls, findings


def link_lists(text):
    """Each `link_engine NAME EXPORTS objects...` call: (engine name, object tokens)."""
    known = arrays(text)
    object_arrays = {}
    for match in re.finditer(r'for (\w+) in "\$\{([A-Z_]+)\[@\]\}"; do\s*\n\s*(\w+)\+=\("\$BUILD/obj/Core_\$\{\1//\\//_\}\.o"\)',
                             text):
        if match.group(2) not in known:
            fail(f"array {match.group(2)} is not set in {SCRIPT}")
        object_arrays[match.group(3)] = ["Core_" + item.replace("/", "_") + ".o" for item in known[match.group(2)]]
    engines = []
    for line in join_continuations(text).split("\n"):
        if not line.startswith("link_engine "):
            continue
        parts = line.split()
        tokens = []
        for token in parts[3:]:
            inner = re.fullmatch(r'"\$\{(\w+)\[@\]\}"', token)
            if inner:
                if inner.group(1) not in object_arrays:
                    fail(f"object array {inner.group(1)} of {SCRIPT} is not understood")
                tokens.extend(object_arrays[inner.group(1)])
                continue
            name = re.fullmatch(r'"\$BUILD/obj/"?([\w*]+\.o)"?', token)
            if not name:
                fail(f"cannot read this object of the link list of {parts[1]} in {SCRIPT}: {token}")
            tokens.append(name.group(1))
        engines.append((parts[1], tokens))
    return engines


def check_links(reader, calls):
    """Every module that an engine's modules import, directly or through another module, has its
    object in the engine's link list (a Lean module calls the initializer of each module that it
    imports, so the object is needed at link time)."""
    text = reader.read(SCRIPT)
    by_object = {c_name + ".o": (output, source) for _root, source, output, c_name in calls if c_name and output}
    source_of = {output: source for _root, source, output, _c in calls if output}
    object_of = {output: c_name + ".o" for _root, _source, output, c_name in calls if c_name and output}
    engines = link_lists(text)
    if len(engines) < 5:
        fail(f"only {len(engines)} link_engine calls found in {SCRIPT}: the reader of the script is broken")
    findings = []
    for engine, tokens in engines:
        listed = set()
        for token in tokens:
            if token.endswith("_shim.o"):
                continue
            if "*" in token:
                prefix = token.split("*")[0]
                matched = [name for name in by_object if name.startswith(prefix)]
                if not matched:
                    findings.append(f"link list of {engine}: {token} names no object that the script compiles")
                listed.update(matched)
            elif token in by_object:
                listed.add(token)
            else:
                findings.append(f"link list of {engine}: {token} is not the object of a module that the script compiles")
        todo = [by_object[name][0] for name in listed]
        seen = set(todo)
        while todo:
            module = todo.pop()
            body = reader.read(source_of[module])
            for name in imports_of(body or ""):
                if name.split(".")[0] in TOOLCHAIN_ROOTS or name in seen:
                    continue
                seen.add(name)
                if name not in object_of:
                    findings.append(f"link list of {engine}: {module} imports {name}, and the script "
                                    f"compiles no C file for it")
                    continue
                if object_of[name] not in listed:
                    findings.append(f"link list of {engine}: no {object_of[name]} ({module} imports {name})")
                todo.append(name)
    return engines, findings


def web_render_tests(reader):
    text = reader.read(WEB_SCRIPT)
    if text is None:
        fail(f"cannot read {WEB_SCRIPT}")
    names = arrays(join_continuations(text).replace("\n  ", " ")).get("LAB_TEST_FILES")
    if names is None:
        multi = re.search(r"^LAB_TEST_FILES=\(([^)]*)\)", text, re.M | re.S)
        if not multi:
            fail(f"cannot read LAB_TEST_FILES of {WEB_SCRIPT}")
        names = multi.group(1).split()
    return set(names)


def run_tests(reader, repo, calls, olean_dir, timeout):
    formal_lib = os.path.join(repo, PROJECT, ".lake/build/lib/lean")
    if not os.path.isdir(olean_dir):
        fail(f"no compiled lab modules at {olean_dir}: run build-web-render.sh --native first")
    if not os.path.isdir(formal_lib):
        fail(f"no formal library at {formal_lib}")
    prefix = subprocess.run(["lean", "--print-prefix"], cwd=os.path.join(repo, PROJECT),
                            capture_output=True, text=True)
    if prefix.returncode != 0:
        fail("`lean --print-prefix` failed in formal/lean4 (is elan on PATH?)")
    lean = os.path.join(prefix.stdout.strip(), "bin/lean")
    also_web = web_render_tests(reader)
    environment = dict(os.environ, LEAN_PATH=f"{olean_dir}:{formal_lib}")
    passed, failed, not_run = [], [], []
    with tempfile.TemporaryDirectory() as scratch:
        for root, source, _output, _c_name in calls:
            name = os.path.basename(source)[:-len(".lean")]
            if root != LAB or not re.search(r"(Tests|Proofs)$", name) or name in also_web:
                continue
            body = reader.read(source)
            missing = [m for m in imports_of(body) if m.split(".")[0] not in TOOLCHAIN_ROOTS
                       and not os.path.isfile(os.path.join(olean_dir, m.replace(".", "/") + ".olean"))
                       and not os.path.isfile(os.path.join(formal_lib, m.replace(".", "/") + ".olean"))]
            if missing:
                not_run.append((name, missing[0]))
                continue
            path = os.path.join(repo, source)
            if reader.ref is not None:
                path = os.path.join(scratch, name + ".lean")
                with open(path, "w", encoding="utf-8") as handle:
                    handle.write(body)
            try:
                done = subprocess.run([lean, path], cwd=os.path.join(repo, PROJECT), env=environment,
                                      capture_output=True, text=True, timeout=timeout)
                code, out = done.returncode, (done.stdout + done.stderr)
            except subprocess.TimeoutExpired:
                code, out = 124, f"no result in {timeout} s"
            if code == 0:
                passed.append(name)
            else:
                failed.append((name, code, out.strip().split("\n")[0][:300]))
            print(f"  {'PASS' if code == 0 else 'FAIL'} {name}" + ("" if code == 0 else f" (exit {code})"),
                  flush=True)
    return passed, failed, not_run


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--repo", default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    parser.add_argument("--ref", help="read the sources from this git ref, not from the working tree")
    parser.add_argument("--tests", action="store_true", help="also run the engines-only test files")
    parser.add_argument("--olean", help="compiled lab modules (default: .build/web-render/olean of the lab)")
    parser.add_argument("--timeout", type=int, default=600, help="seconds for one test file")
    options = parser.parse_args()
    reader = Reader(options.repo, options.ref)
    where = options.ref or "working tree"
    calls, findings = check_imports(reader)
    for finding in findings:
        print(f"FINDING {finding}")
    print(f"engines imports ({where}): {len(calls)} lean calls of {SCRIPT} read, {len(findings)} findings")
    engines, link_findings = check_links(reader, calls)
    for finding in link_findings:
        print(f"FINDING {finding}")
    print(f"engines links ({where}): {len(engines)} link lists of {SCRIPT} read, {len(link_findings)} findings")
    code = 1 if findings or link_findings else 0
    if options.tests:
        olean_dir = options.olean or os.path.join(options.repo, LAB, ".build/web-render/olean")
        passed, failed, not_run = run_tests(reader, options.repo, calls, olean_dir, options.timeout)
        for name, exit_code, first in failed:
            print(f"FAILED {name}: exit {exit_code}: {first}")
        for name, module in not_run:
            print(f"NOT RUN {name}: this build has no compiled module {module}")
        print(f"engines-only lab tests ({where}): {len(passed)} pass, {len(failed)} fail, "
              f"{len(not_run)} not run (out of {len(passed) + len(failed) + len(not_run)})")
        if failed:
            code = 1
    sys.exit(code)


if __name__ == "__main__":
    main()
