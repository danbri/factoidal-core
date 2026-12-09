#!/usr/bin/env python3
"""Sophia differential test oracle for the Lean engine (issue 1563).

https://github.com/danbri/factoidal-core/issues/1563

For each W3C test that both Sophia 0.10.0 and the Lean engine implement, this
script joins three outcomes on the same manifest, the same test name and the
same action file:

  expected  the outcome the W3C manifest gives (parsed with this graph,
            or rejected);
  lean      the outcome of the Lean CLI (`l4factoidal parse` or
            `l4factoidal canonicalize`) on the action file, and, beside it,
            the verdict of the Lean W3C runner (`l4w3c`) for the same name;
  sophia    the outcome of `tools/differential/sophia` (Sophia 0.10.0) on the
            same action file.

Each test gets one class:

  agree               both engines give the expected outcome
  only-factoidal      the Lean engine is wrong, Sophia is right
  only-sophia         Sophia is wrong, the Lean engine is right
  both-same           both are wrong and give the same outcome
  both-different      both are wrong and give different outcomes
  sophia-no-answer    Sophia gives no answer for this test: it does not run
                      entailment tests, and its canonical writer (RDFC-1.0)
                      refuses triple terms; counted apart, not in the five
                      classes above

Graphs are compared by two comparators that do not share code: Sophia's
isomorphism check (`sophia-oracle iso`) and string equality of the RDFC-1.0
canonical N-Quads that the Lean CLI writes. When the two comparators
disagree on a pair, the run stops with an error: one of them is wrong.

Join errors (exit 2): a manifest where the names that l4w3c reports differ
from the names that the Sophia oracle reads; a duplicate test name in one
manifest; an l4w3c verdict that disagrees with the Lean CLI outcome on the
same file is reported as `lean-paths-disagree` and fails the run too.

Exit: 0 no new only-factoidal case and no stale expected failure;
      1 a new only-factoidal case, or a listed one that now agrees;
      2 a join or environment error.

Usage:
  tools/sophia-differential.py [--out DIR] [--json FILE] [--report FILE]
"""

import argparse
import concurrent.futures as cf
import json
import os
import subprocess
import sys
from collections import Counter, defaultdict

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ORACLE_DIR = os.path.join(ROOT, "tools", "differential", "sophia")
ORACLE = os.path.join(ORACLE_DIR, "target", "release", "sophia-oracle")
EXPECTED_FAILURES = os.path.join(ORACLE_DIR, "expected-lean-failures.json")
W3C = "third_party/testing/w3c"
MANIFESTS = [
    f"{W3C}/rdf/rdf11/manifest.ttl",
    f"{W3C}/rdf/rdf12/manifest.ttl",
    "third_party/testing/rdf-canon/tests/manifest.ttl",
]
CLASSES = ["agree", "only-factoidal", "only-sophia", "both-same", "both-different"]


def platform_dir():
    u = os.uname()
    return ("darwin-" if u.sysname == "Darwin" else "linux-") + u.machine


def lean_bin(name):
    # SOPHIA_DIFF_LEAN_BIN: a directory with l4w3c and l4factoidal, for a local
    # build (formal/lean4/.lake/build/bin) instead of the fetched release.
    env_dir = os.environ.get("SOPHIA_DIFF_LEAN_BIN")
    if env_dir:
        p = os.path.join(env_dir, name)
        if not os.access(p, os.X_OK):
            sys.exit(f"sophia-differential: SOPHIA_DIFF_LEAN_BIN has no {name}")
        return p
    for p in (os.path.join(ROOT, "bin", platform_dir(), name),
              os.path.join(ROOT, "formal", "lean4", ".lake", "build", "bin", name)):
        if os.access(p, os.X_OK):
            return p
    sys.exit(f"sophia-differential: no {name} binary (run tools/fetch-builds.sh or lake build {name})")


def run(cmd, timeout=600, stdin=None):
    try:
        p = subprocess.run(cmd, cwd=ROOT, capture_output=True, timeout=timeout, stdin=stdin)
        return p.returncode, p.stdout.decode("utf-8", "replace"), p.stderr.decode("utf-8", "replace")
    except subprocess.TimeoutExpired:
        return 124, "", "timeout"


def read(path):
    with open(os.path.join(ROOT, path), encoding="utf-8") as f:
        return f.read()


def stripnl(s):
    return s.rstrip("\n")


# ---------------------------------------------------------------- l4w3c
def l4w3c_verdicts(manifest, names):
    """Run l4w3c on one leaf manifest. Returns {name: [verdict, ...]} in the
    order of the verdict lines (the order of mf:entries)."""
    rc, out, err = run([lean_bin("l4w3c"), manifest], timeout=1800)
    if rc not in (0, 1):
        raise RuntimeError(f"l4w3c {manifest}: exit {rc}: {err[-400:]}")
    verdicts = defaultdict(list)
    ordered = sorted(names, key=len, reverse=True)
    for line in out.splitlines():
        word, _, rest = line.partition(" ")
        if word not in ("PASS", "FAIL", "XFAIL", "SKIP", "UNSUPPORTED"):
            continue
        for n in ordered:
            if rest == n or rest.startswith(n + ":") or rest.startswith(n + " ("):
                verdicts[n].append(word)
                break
        else:
            raise RuntimeError(f"l4w3c {manifest}: verdict line names no test of the manifest: {line[:120]}")
    return verdicts


# ---------------------------------------------------------------- Lean CLI
def lean_outcome(t, outdir, idx):
    """Run the Lean CLI on the action file. Returns (outcome, output_path|None, message)."""
    l4 = lean_bin("l4factoidal")
    kind = t["type"]
    if kind.startswith("RDFC10"):
        if kind == "RDFC10MapTest" or t.get("hashAlgorithm"):
            return ("not-run", None, "the CLI writes no issued-identifier map and has no SHA-384 option")
        rc, out, err = run([l4, "canonicalize", t["action"], "--format", "nquads"], timeout=120)
    else:
        fmt = t["syntax"]
        if t["version"] == "1.2":
            fmt = {"ntriples": "nt12", "nquads": "nq12", "turtle": "ttl12", "trig": "trig12"}.get(fmt, fmt)
        rc, out, err = run([l4, "parse", t["action"], "--format", fmt, "--base", t["base"],
                            "--out", "nquads"], timeout=120)
    if rc == 124:
        return ("error", None, "timeout")
    if rc != 0:
        return ("rejected", None, stripnl(err)[-300:])
    p = os.path.join(outdir, f"lean-{idx:05}.nq")
    with open(p, "w", encoding="utf-8") as f:
        f.write(stripnl(out) + "\n" if stripnl(out) else "")
    return ("parsed", os.path.relpath(p, ROOT), "")


# ---------------------------------------------------------------- comparators
_canon_cache = {}
COMPARATOR_USE = Counter()


def lean_canon(path):
    """RDFC-1.0 canonical N-Quads from the Lean CLI, or None when the graph holds
    an RDF 1.2 triple term or directional literal (RDFC-1.0 has no rule for
    them; the CLI refuses, https://github.com/danbri/factoidal/issues/957)."""
    if path not in _canon_cache:
        rc, out, err = run([lean_bin("l4factoidal"), "canonicalize", path, "--format", "nq12"], timeout=120)
        if rc != 0:
            if "issues/957" not in err:
                raise RuntimeError(f"l4factoidal canonicalize {path}: {err[-300:]}")
            _canon_cache[path] = None
        else:
            _canon_cache[path] = stripnl(out)
    return _canon_cache[path]


# A small N-Quads term reader and isomorphism check, for graphs that RDFC-1.0
# does not cover. Input: the Lean CLI's canonical RDF 1.2 N-Quads text.
def _terms(line):
    out, i, n = [], 0, len(line)
    stack = [out]
    while i < n:
        c = line[i]
        if c in " \t":
            i += 1
        elif line.startswith("<<(", i):
            new = []
            stack[-1].append(("tt", new))
            stack.append(new)
            i += 3
        elif line.startswith(")>>", i):
            stack.pop()
            i += 3
        elif c == "<":
            j = line.index(">", i)
            stack[-1].append(("iri", line[i + 1:j]))
            i = j + 1
        elif line.startswith("_:", i):
            j = i + 2
            while j < n and line[j] not in " \t)":
                j += 1
            stack[-1].append(("bn", line[i + 2:j]))
            i = j
        elif c == '"':
            j = i + 1
            while line[j] != '"':
                j += 2 if line[j] == "\\" else 1
            lex = line[i + 1:j]
            j += 1
            suffix = ""
            if j < n and line[j] == "@":
                k = j
                while k < n and line[k] not in " \t)":
                    k += 1
                suffix, j = line[j:k], k
            elif line.startswith("^^<", j):
                k = line.index(">", j)
                suffix, j = line[j:k + 1], k + 1
            stack[-1].append(("lit", lex + "|" + suffix))
            i = j
        elif c == ".":
            i += 1
        else:
            raise RuntimeError(f"cannot read N-Quads line: {line[:120]}")
    return tuple(_freeze(t) for t in out)


def _freeze(t):
    return ("tt", tuple(_freeze(x) for x in t[1])) if t[0] == "tt" else t


def _bnodes(t, acc):
    if t[0] == "bn":
        acc.add(t[1])
    elif t[0] == "tt":
        for x in t[1]:
            _bnodes(x, acc)
    return acc


def _rename(t, m):
    if t[0] == "bn":
        return ("bn", m[t[1]])
    if t[0] == "tt":
        return ("tt", tuple(_rename(x, m) for x in t[1]))
    return t


def _quads(path):
    rc, out, err = run([lean_bin("l4factoidal"), "parse", path, "--format", "nq12", "--out", "nquads"], timeout=120)
    if rc != 0:
        raise RuntimeError(f"l4factoidal parse {path}: {err[-300:]}")
    return {_terms(l) for l in stripnl(out).splitlines() if l.strip()}


def python_iso(a, b):
    qa, qb = _quads(a), _quads(b)
    if len(qa) != len(qb):
        return False
    ba = sorted(set().union(*[_bnodes(t, set()) for q in qa for t in q]) if qa else set())
    bb = sorted(set().union(*[_bnodes(t, set()) for q in qb for t in q]) if qb else set())
    if len(ba) != len(bb):
        return False
    if not ba:
        return qa == qb
    if len(ba) > 8:
        raise RuntimeError(f"python_iso: {len(ba)} blank nodes in {a}; too many for the search")
    import itertools
    for perm in itertools.permutations(bb):
        m = dict(zip(ba, perm))
        if {tuple(_rename(t, m) for t in q) for q in qa} == qb:
            return True
    return False


def same_graph(a, b):
    """Two comparators that share no code; an error if they disagree.
    Sophia's isomorphism check, and the Lean CLI's RDFC-1.0 canonical form (or,
    for RDF 1.2 terms that RDFC-1.0 does not cover, python_iso above)."""
    rc, _, err = run([ORACLE, "iso", a, b], timeout=300)
    if rc not in (0, 1):
        raise RuntimeError(f"sophia-oracle iso {a} {b}: {err[-300:]}")
    s = rc == 0
    ca, cb = lean_canon(a), lean_canon(b)
    if ca is not None and cb is not None:
        lc = ca == cb
        COMPARATOR_USE["sophia-iso + lean-rdfc10"] += 1
    else:
        lc = python_iso(a, b)
        COMPARATOR_USE["sophia-iso + python-iso (RDF 1.2 terms)"] += 1
    if s != lc:
        raise RuntimeError(f"comparators disagree on {a} and {b}: sophia iso {s}, second comparator {lc}")
    return s


def same_lines(a, b):
    """C14N tests: the output is the canonical form of the expected graph when
    (1) the two are isomorphic and (2) the sorted lines are equal after every
    blank node label is erased. (2) checks the spelling of every term; (1)
    restores the structure that erasing labels loses. Line order is not
    compared: a graph is a set."""
    import re
    erase = lambda p: sorted(re.sub(r"_:[^ \t)]+", "_:", x) for x in stripnl(read(p)).splitlines() if x.strip())
    return erase(a) == erase(b) and same_graph(a, b)


def correct(t, outcome, output):
    """Is this (outcome, output) the expected one for test t?"""
    kind = t["type"]
    negative = "Negative" in kind
    if negative:
        return outcome == "rejected"
    if outcome != "parsed":
        return False
    if kind.startswith("RDFC10"):
        if kind == "RDFC10MapTest":
            return json.loads(read(output)) == json.loads(read(t["result"]))
        return stripnl(read(output)) == stripnl(read(t["result"]))
    if "C14N" in kind:
        return same_lines(output, t["result"])
    if t.get("result"):
        return same_graph(output, t["result"])
    return True  # positive syntax test


def classify(t):
    s, l = t["sophia"], t["lean"]
    if s["outcome"] == "unsupported":
        return "sophia-no-answer"
    sc = correct(t, s["outcome"], s.get("output"))
    if l["outcome"] == "not-run":
        lc = t["l4w3c"] == "PASS"
    else:
        lc = correct(t, l["outcome"], l.get("output"))
    t["sophia_correct"], t["lean_correct"] = sc, lc
    if sc and lc:
        return "agree"
    if lc:
        return "only-sophia"
    if sc:
        return "only-factoidal"
    if l["outcome"] == "not-run" or s["outcome"] != l["outcome"]:
        return "both-different"
    if s["outcome"] == "rejected":
        return "both-same"
    kind = t["type"]
    if kind.startswith("RDFC10"):
        return "both-same" if stripnl(read(s["output"])) == stripnl(read(l["output"])) else "both-different"
    return "both-same" if same_graph(s["output"], l["output"]) else "both-different"


def selftest(tests, outdir):
    def tmp(name, body):
        p = os.path.join(outdir, "selftest-" + name)
        with open(p, "w", encoding="utf-8") as f:
            f.write(body)
        return os.path.relpath(p, ROOT)
    evals = [t for t in tests if t["type"] == "TestTurtleEval" and t.get("result")
             and len(stripnl(read(t["result"])).splitlines()) > 1]
    a, b = evals[0], next(t for t in evals[1:] if read(t["result"]) != read(evals[0]["result"]))
    assert correct(a, "parsed", a["result"]), "a graph is not equal to itself"
    assert not correct(a, "parsed", b["result"]), "two different graphs compared equal"
    lines = stripnl(read(a["result"])).splitlines()
    assert not correct(a, "parsed", tmp("drop.nq", "\n".join(lines[1:]) + "\n")), "a missing quad was not seen"
    assert not correct(a, "rejected", None), "a rejection passed an eval test"
    neg = next(t for t in tests if t["type"] == "TestTurtleNegativeSyntax")
    assert not correct(neg, "parsed", None), "a parse passed a negative test"
    c = next(t for t in tests if t["type"] == "TestNTriplesPositiveC14N" and "extra_whitespace" not in t["name"])
    body = read(c["result"])
    assert correct(c, "parsed", c["result"])
    assert not correct(c, "parsed", tmp("ws.nt", body.replace(" .", "  ."))), "extra white space passed a C14N test"
    r = next(t for t in tests if t["type"] == "RDFC10EvalTest" and read(t["result"]).count("_:c14n") > 1)
    body = read(r["result"])
    assert correct(r, "parsed", r["result"])
    assert not correct(r, "parsed", tmp("relabel.nq", body.replace("_:c14n0", "_:c14nX"))), "a wrong RDFC-1.0 label passed"


def suite_of(manifest):
    p = manifest.split("/")
    if "rdf-canon" in p:
        return "rdf-canon (RDFC-1.0)"
    i = p.index("rdf")
    return "/".join(p[i + 1:-1])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=os.path.join(ROOT, ".claude-runs", "sophia-differential"))
    ap.add_argument("--json", default=None, help="write every joined test as JSON lines here")
    ap.add_argument("--report", default=None, help="write the per-suite table (markdown) here")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 2)
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)

    # 1. Sophia oracle.
    rc, _, err = run(["cargo", "build", "--release", "--locked", "--quiet",
                      "--manifest-path", os.path.join(ORACLE_DIR, "Cargo.toml")], timeout=1800)
    if rc != 0:
        sys.exit(f"sophia-differential: cargo build failed: {err[-800:]}")
    sophia_out = os.path.join(a.out, "sophia")
    env = dict(os.environ, FACTOIDAL_ROOT=ROOT)
    p = subprocess.run([ORACLE, "run", sophia_out] + MANIFESTS, cwd=ROOT, capture_output=True, env=env, timeout=1800)
    if p.returncode != 0:
        sys.exit(f"sophia-differential: oracle failed: {p.stderr.decode()[-800:]}")
    tests = [json.loads(x) for x in p.stdout.decode().splitlines() if x.strip()]
    if not tests:
        sys.exit("sophia-differential: the oracle read no test (are the fixtures present? tools/ensure-test-env.sh)")

    # 2. Join key: (manifest, name, occurrence). Some W3C manifests give two
    # entries the same mf:name; both readers list entries in mf:entries order,
    # so the k-th entry of a name on one side joins the k-th on the other.
    # The duplicates are listed in the report.
    by_manifest = defaultdict(list)
    for t in tests:
        by_manifest[t["manifest"]].append(t)
    errors = []
    duplicates = []
    for m, ts in by_manifest.items():
        seen = Counter()
        for t in ts:
            t["occurrence"] = seen[t["name"]]
            seen[t["name"]] += 1
        duplicates += [(m, n, c) for n, c in seen.items() if c > 1]

    # 3. l4w3c verdicts per leaf manifest; the name sets must be equal.
    for m, ts in sorted(by_manifest.items()):
        names = {t["name"] for t in ts}
        try:
            v = l4w3c_verdicts(m, names)
        except RuntimeError as e:
            errors.append(str(e))
            continue
        want = Counter(t["name"] for t in ts)
        got = Counter({n: len(x) for n, x in v.items()})
        if want != got:
            errors.append(f"{m}: l4w3c names and oracle names differ: only l4w3c {sorted((got - want).elements())[:5]}, "
                          f"only oracle {sorted((want - got).elements())[:5]}")
            continue
        for t in ts:
            t["l4w3c"] = v[t["name"]][t["occurrence"]]
    if errors:
        print("sophia-differential: join errors:", *errors, sep="\n  ", file=sys.stderr)
        sys.exit(2)

    # 4. Lean CLI on every action file that Sophia also ran.
    lean_dir = os.path.join(a.out, "lean")
    os.makedirs(lean_dir, exist_ok=True)
    todo = [(i, t) for i, t in enumerate(tests)
            if not any(k in t["type"] for k in ("Entailment", "Semantics")) and t.get("action")]
    with cf.ThreadPoolExecutor(max_workers=a.jobs) as ex:
        futs = {ex.submit(lean_outcome, t, lean_dir, i): t for i, t in todo}
        for f in cf.as_completed(futs):
            o, out, msg = f.result()
            futs[f]["lean"] = {"outcome": o, "output": out, "message": msg}
    for t in tests:
        t.setdefault("lean", {"outcome": "not-run", "output": None, "message": "entailment test"})

    # 5. Mutation self-test: each comparator must refuse a wrong answer.
    # (CLAUDE.md iron rule 14: a comparator that accepts anything makes every
    # class "agree".)
    try:
        selftest(tests, a.out)
    except (AssertionError, RuntimeError, StopIteration) as e:
        sys.exit(f"sophia-differential: self-test failed: {e!r}")

    # 6. Classify.
    try:
        for t in tests:
            t["class"] = classify(t)
    except RuntimeError as e:
        sys.exit(f"sophia-differential: {e}")
    for t in tests:
        if t["lean"]["outcome"] not in ("not-run",) and "lean_correct" not in t:
            t["lean_correct"] = correct(t, t["lean"]["outcome"], t["lean"].get("output"))
    paths = [t for t in tests if t["lean"]["outcome"] != "not-run"
             and (t["l4w3c"] == "PASS") != t["lean_correct"]]

    # 7. Report.
    table = defaultdict(Counter)
    for t in tests:
        table[suite_of(t["manifest"])][t["class"]] += 1
    lines = ["| suite | " + " | ".join(CLASSES) + " | sophia-no-answer | total |",
             "| --- |" + " ---: |" * (len(CLASSES) + 2)]
    for s in sorted(table):
        c = table[s]
        lines.append(f"| {s} | " + " | ".join(str(c[k]) for k in CLASSES)
                     + f" | {c['sophia-no-answer']} | {sum(c.values())} |")
    tot = Counter()
    for c in table.values():
        tot.update(c)
    lines.append("| **total** | " + " | ".join(str(tot[k]) for k in CLASSES)
                 + f" | {tot['sophia-no-answer']} | {sum(tot.values())} |")
    report = "\n".join(lines)
    print(report)
    for cls in ("only-factoidal", "both-same", "both-different", "only-sophia"):
        sel = [t for t in tests if t["class"] == cls]
        if sel:
            print(f"\n{cls}: {len(sel)}")
            for t in sel:
                print(f"  {t['manifest']} :: {t['name']} [{t['type']}] lean={t['lean']['outcome']} "
                      f"sophia={t['sophia']['outcome']} {t['sophia'].get('message', '')[:100]}")
    print("\ngraph comparators used: " + ", ".join(f"{k}: {v}" for k, v in sorted(COMPARATOR_USE.items())))
    if duplicates:
        print(f"\nduplicate mf:name values (joined by occurrence order): {len(duplicates)}")
        for m, n, c in duplicates:
            print(f"  {m} :: {n} ({c} entries)")
    if paths:
        print(f"\nlean-paths-disagree: {len(paths)} (l4w3c verdict against the Lean CLI outcome)")
        for t in paths:
            print(f"  {t['manifest']} :: {t['name']} l4w3c={t['l4w3c']} cli={t['lean']['outcome']} {t['lean']['message'][:100]}")
    if a.report:
        with open(a.report, "w") as f:
            f.write(report + "\n")
    if a.json:
        with open(a.json, "w") as f:
            for t in tests:
                f.write(json.dumps(t, sort_keys=True) + "\n")

    # 8. Gate: only-factoidal against the expected-failure list.
    with open(EXPECTED_FAILURES) as f:
        listed = {(e["manifest"], e["name"], e.get("occurrence", 0)): e for e in json.load(f)["entries"]}
    found = {(t["manifest"], t["name"], t["occurrence"]) for t in tests if t["class"] == "only-factoidal"}
    new = sorted(found - set(listed))
    stale = sorted(set(listed) - found)
    rc = 0
    for k in new:
        print(f"NEW only-factoidal: {k[0]} :: {k[1]} (add an issue and an entry to {os.path.relpath(EXPECTED_FAILURES, ROOT)})")
        rc = 1
    for k in stale:
        print(f"STALE expected failure: {k[0]} :: {k[1]} ({listed[k]['issue']}): it no longer fails; remove the entry")
        rc = 1
    if any((t["manifest"], t["name"], t["occurrence"]) not in listed for t in paths):
        rc = rc or 1
    print(f"\nsophia-differential: {tot['agree']} agree, {tot['only-factoidal']} only Factoidal wrong, "
          f"{tot['only-sophia']} only Sophia wrong, {tot['both-same']} both wrong the same way, "
          f"{tot['both-different']} both wrong differently (out of {sum(tot[k] for k in CLASSES)} joined); "
          f"{tot['sophia-no-answer']} with no Sophia answer; {len(found & set(listed))} expected Lean failures")
    sys.exit(rc)


if __name__ == "__main__":
    main()
