#!/usr/bin/env python3
"""List the Lean definitions that compute a `let` and then return a function.

The trap (skills/lean4-performance, "A function that returns a function runs its `let` again
for each call"): for

    def f (es : List E) : V -> Bool :=
      let d := expensive es
      fun v => ... d ...

the compiler gives `f` the arity of all its arrows, `f es v`. So `let t := f es` at a caller is a
partial application (or, after specialisation, no closure at all: the caller calls `f es v`), and
each `t v` runs `expensive es` again. The repair is a structure (or an inductive) that holds the
computed result, made once, and a separate function that reads it: `Graph.cycleTest` and
`CycleTest.test` (https://github.com/danbri/factoidal-core/issues/1384).

Costs paid: the Turtle writer prefix index (2026-10-15, 16 s against 40 ms), the FILTER NOT
EXISTS index (2026-10-20, 424 s against 7.2 s), the font memo of the layout (2026-11-26), and
`Graph.onCycleFn` in `orderCyc` and `Plan.of` (2026-12-03, native -O3: `Plan.of` of 205 nodes with
one feedback delay 44 ms, of 1,605 nodes 2,772 ms; after `cycleTest` 1.4 ms and 70 ms).

Method, and its limits: this reads Lean SOURCE, not the generated C, because a specialised call
leaves no closure in the C to find (the `orderCyc` case had none). A definition is listed when
(1) its declared result type, after the last top-level `:` of the header, has a top-level arrow,
and (2) its body, after `:=`, starts with `let`, `have` or `Id.run` and has a `fun` after that.
It does not see a `let` inside a `match` arm or a `do` block, a result type given by an
abbreviation of a function type, or a definition written with `|` equations. It can list a
definition whose `let` is cheap: read it, and add it to ALLOW with the reason when the cost is
nothing.

  lean-closure-let-audit.py [PATH ...]     list; default: the audio and frame-path modules
  lean-closure-let-audit.py --count [PATH ...]   one line: definitions, files
  lean-closure-let-audit.py --max N [PATH ...]   gate: exit 1 when the count is above N

Exit status: 0; 1 when `--max N` is given and the count is above N; 2 when a path does not exist
or holds no `.lean` file.
"""
import os
import re
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))

DEFAULT_PATHS = [
    "formal/lean4/L4Factoidal/WebAudio",
    "formal/lean4/L4Factoidal/Rendering",
    "labs/demos/foafnaut",
]

# name -> reason. A listed definition is counted apart and not in the gate count.
ALLOW = {
    "onCycleFn": "the specification of `cycleTest` (onCycleFn_eq); code calls `cycleTest`",
}

DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
    r"(?:def|abbrev)\s+([^\s(\[{:]+)")
NEXT_DECL = re.compile(
    r"^(?:@\[|/--|/-!|theorem |lemma |def |abbrev |private |protected |instance |structure |"
    r"inductive |class |namespace |end |section |open |variable |#|example |noncomputable |"
    r"partial |unsafe |set_option |macro |syntax |elab |deriving )")


def top_level(text, sep):
    """Positions of `sep` in `text` outside (), [], {}, ⟨⟩."""
    depth = 0
    out = []
    i = 0
    while i < len(text):
        c = text[i]
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif depth == 0 and text.startswith(sep, i):
            out.append(i)
        i += 1
    return out


def strip_comments(src):
    # keep the newlines, so that line numbers stay right
    src = re.sub(r"/-.*?-/", lambda m: re.sub(r"[^\n]", " ", m.group(0)), src, flags=re.S)
    return re.sub(r"--[^\n]*", "", src)


def scan_file(path):
    with open(path, encoding="utf-8") as fh:
        raw = fh.read()
    src = strip_comments(raw)
    lines = src.split("\n")
    found = []
    i = 0
    while i < len(lines):
        m = DECL.match(lines[i])
        if not m:
            i += 1
            continue
        name = m.group(1)
        start = i
        # the declaration runs to the next line that starts a declaration at column 0
        j = i + 1
        while j < len(lines) and not (lines[j][:1].strip() and NEXT_DECL.match(lines[j])):
            j += 1
        text = "\n".join(lines[start:j])
        i = j
        eqs = top_level(text, ":=")
        if not eqs:
            continue
        header, body = text[: eqs[0]], text[eqs[0] + 2:]
        colons = [p for p in top_level(header, ":") if not header.startswith(":=", p)]
        if not colons:
            continue
        rtype = header[colons[-1] + 1:]
        if not (top_level(rtype, "→") or top_level(rtype, "->")):
            continue
        b = body.lstrip()
        if not re.match(r"(let|have|Id\.run)\b", b):
            continue
        if not re.search(r"\bfun\b|λ", b):
            continue
        found.append((os.path.relpath(path, ROOT), start + 1, name))
    return found


def walk(paths):
    files = []
    for p in paths:
        ap = p if os.path.isabs(p) else os.path.join(ROOT, p)
        if not os.path.exists(ap):
            print(f"lean-closure-let-audit: no such path: {p}", file=sys.stderr)
            sys.exit(2)
        if os.path.isfile(ap):
            files.append(ap)
            continue
        for dp, dns, fns in os.walk(ap):
            dns[:] = [d for d in dns if d not in (".lake", ".build", "node_modules")]
            files += [os.path.join(dp, f) for f in fns if f.endswith(".lean")]
    if not files:
        print("lean-closure-let-audit: no .lean file under the paths", file=sys.stderr)
        sys.exit(2)
    return sorted(files)


def main(argv):
    count_only = False
    limit = None
    paths = []
    k = 0
    while k < len(argv):
        a = argv[k]
        if a == "--count":
            count_only = True
        elif a == "--max":
            k += 1
            limit = int(argv[k])
        elif a in ("-h", "--help"):
            print(__doc__)
            return 0
        else:
            paths.append(a)
        k += 1
    files = walk(paths or DEFAULT_PATHS)
    sites = []
    for f in files:
        sites += scan_file(f)
    listed = [s for s in sites if s[2].split(".")[-1] not in ALLOW]
    allowed = [s for s in sites if s[2].split(".")[-1] in ALLOW]
    nfiles = len({s[0] for s in listed})
    if count_only:
        print(f"{len(listed)} definitions in {nfiles} files ({len(allowed)} allowed)")
    else:
        for path, line, name in listed:
            print(f"{path}:{line}: {name}")
        for path, line, name in allowed:
            print(f"{path}:{line}: {name} (allowed: {ALLOW[name.split('.')[-1]]})")
        print(f"lean-closure-let-audit: {len(listed)} definitions in {nfiles} files "
              f"({len(allowed)} allowed), {len(files)} files read")
    if limit is not None and len(listed) > limit:
        print(f"lean-closure-let-audit: {len(listed)} is above the budget {limit}")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
