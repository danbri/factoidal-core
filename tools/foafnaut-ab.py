#!/usr/bin/env python3
"""A/B gate for Foafnaut engine changes: native builds of two commits, the CSS reftest suites
and the real-page snapshots on both, and one report of what each commit gains and loses.

Subcommands (each REF is any git commit-ish of this repository):

  build REF                 native engine library of REF, kept under the cache by commit: the
                            factoidal-builds release of REF when it has one (checked by sha256),
                            else a local build
  suites REF [--first P]    the WPT reftest suites on REF's library, kept by commit
  compare BASE BRANCH       tests gained and lost; exit 1 when a test is lost and not accepted
  pages BASE BRANCH         the real-page snapshots on both: status, picture hash, time
  overlap BASE NEW BRANCH   files that both BASE..NEW (main moved) and BASE..BRANCH change;
                            exit 0 when there are none (the gate result still holds), 1 otherwise
  frames BASE BRANCH        the frame budget measures (tools/frame-budget.py) on the kept library
                            of each commit, kept by commit, then their comparison; exit 1 when a
                            gated metric of BRANCH is more than 5% above BASE (3% for instruction
                            counts). `--instructions` adds the callgrind metrics. `--lib-base` and
                            `--lib-branch` give the libraries directly (no build, no release)
  gate BASE BRANCH          build, suites (the one given by --first first), compare, pages,
                            frames (without `--instructions`; `--no-frames` leaves it out)

Results of a commit are kept, so main is built and measured once per commit, whatever branch
is compared with it. Inputs, by option or environment variable:

  --cache   FOAFNAUT_AB_CACHE      default ~/.cache/foafnaut-ab
  --manifest FOAFNAUT_AB_MANIFEST  WPT MANIFEST.json (see skills/wpt-runs, "Locally")
  --wpt     FOAFNAUT_AB_WPT        WPT checkout with css/, svg/, html/, fonts/, common/, resources/, images/
  --realpages FOAFNAUT_AB_REALPAGES  factoidal-builds third_party/realpages (one zip per page)

Why this exists (2026-11-25): the gate was a set of scripts in a session's /tmp. Main was built
four times in one day only because main moved, and a merged change (PR 994) lost four
css-backgrounds tests that no gate had run. Record: skills/foafnaut/SKILL.md, "A/B gate".
"""
import argparse, concurrent.futures as cf, glob, hashlib, json, os, runpy, struct, subprocess, sys, zipfile
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
SUITES = ["/css/CSS2/", "/css/css-lists/", "/css/css-backgrounds/", "/css/css-transitions/",
          "/css/css-animations/", "/css/cssom/", "/css/selectors/", "/svg/", "/html/"]
LIB_IN_TREE = "labs/demos/foafnaut/.build/web-render/engines/libweb-render.so"


def git(*args, cwd=REPO):
    return subprocess.run(["git", *args], cwd=cwd, check=True, capture_output=True, text=True).stdout.strip()


def sha(ref):
    return git("rev-parse", "--verify", ref + "^{commit}")


def env_path():
    home = Path.home()
    return dict(os.environ, PATH=f"{home}/.elan/bin:{home}/.deno/bin:" + os.environ["PATH"])


def lib_path(cache, commit):
    return cache / "lib" / f"{commit}.so"


RELEASES = "https://github.com/danbri/factoidal-builds/releases/download"


def fetch_release(commit, out):
    """The library of factoidal-builds release build-<sha12>-foafnaut-linux-x86_64, made by
    the same build-web-render.sh --native (foafnaut-linux.yml), when that commit has one.
    Kept only when build-info.json names this commit and the sha256 of the tarball and of
    the library match it. Returns False when there is no such release or a check fails."""
    import hashlib, platform, tarfile, tempfile, urllib.request
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        return False
    tag = f"build-{commit[:12]}-foafnaut-linux-x86_64"
    def get(name):
        with urllib.request.urlopen(f"{RELEASES}/{tag}/{name}", timeout=120) as r:
            return r.read()
    try:
        info = json.loads(get("build-info.json"))
    except Exception:
        return False
    art = info.get("artifacts", {}).get("foafnaut-linux-x86_64.tar.gz", {})
    want_lib = art.get("files", {}).get("foafnaut/libweb-render.so", {}).get("sha256")
    if info.get("source_commit") != commit or not art.get("sha256") or not want_lib:
        print(f"release {tag}: build-info.json does not name this commit and its files; not used")
        return False
    data = get("foafnaut-linux-x86_64.tar.gz")
    if hashlib.sha256(data).hexdigest() != art["sha256"]:
        print(f"release {tag}: tarball sha256 differs from build-info.json; not used")
        return False
    with tempfile.TemporaryDirectory() as d:
        tgz = Path(d) / "t.tar.gz"
        tgz.write_bytes(data)
        with tarfile.open(tgz) as t:
            member = next((m for m in t.getnames() if m.lstrip("./") == "foafnaut/libweb-render.so"), None)
            if member is None:
                print(f"release {tag}: no foafnaut/libweb-render.so in the tarball; not used")
                return False
            lib = t.extractfile(member).read()
    if hashlib.sha256(lib).hexdigest() != want_lib:
        print(f"release {tag}: library sha256 differs from build-info.json; not used")
        return False
    out.parent.mkdir(parents=True, exist_ok=True)
    tmp = out.with_suffix(".tmp")
    tmp.write_bytes(lib)
    tmp.rename(out)
    print(f"build {commit[:12]}: release {tag} ({info.get('run_url')})")
    return True


def build(cache, ref, side="a", use_release=True):
    """Native library of `ref`: kept from an earlier run, else the factoidal-builds release of
    that commit, else a build in the worktree of `side` (a or b), kept between runs so Lake
    builds incrementally."""
    commit = sha(ref)
    out = lib_path(cache, commit)
    if out.exists():
        print(f"build {commit[:12]}: kept {out}")
        return out
    if use_release and fetch_release(commit, out):
        return out
    wt = cache / f"wt-{side}"
    if not wt.exists():
        git("worktree", "add", "--detach", str(wt), commit)
    else:
        git("checkout", "-q", "--detach", commit, cwd=wt)
    log = cache / "logs" / f"build-{commit[:12]}.log"
    log.parent.mkdir(parents=True, exist_ok=True)
    print(f"build {commit[:12]} in {wt} (log {log})", flush=True)
    with open(log, "w") as f:
        rc = subprocess.run(["labs/demos/foafnaut/build-web-render.sh", "--native"], cwd=wt,
                            env=env_path(), stdout=f, stderr=subprocess.STDOUT).returncode
    if rc != 0:
        sys.exit(f"build {commit[:12]} failed (rc {rc}); see {log}")
    out.parent.mkdir(parents=True, exist_ok=True)
    tmp = out.with_suffix(".tmp")
    tmp.write_bytes((wt / LIB_IN_TREE).read_bytes())
    tmp.rename(out)
    return out


def suite_dir(cache, commit, prefix):
    return cache / "suites" / commit / prefix.strip("/").replace("/", "_")


RUNTIME = Path("labs/demos/foafnaut/.build/native-html/runtime/web-render.mjs")


def ensure_runtime():
    """native_html_engine.ts imports the wasm runtime statically, but with a native library it
    never calls it. A worktree with no wasm build has no such file, and then every drawing
    process exits 1 and every test is CRASH. Write a stub that throws if it is ever called."""
    f = REPO / RUNTIME
    if not f.exists():
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_text("// foafnaut-ab.py stub: no wasm runtime; the native library must answer.\n"
                     "export default async function () { throw new Error(\"foafnaut-ab: wasm runtime not installed\"); }\n")
        print(f"wrote stub {f}")


def file_sha256(path):
    digest = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def manifest_names(manifest):
    # Reuse the runner's manifest reader without invoking its main or drawing code.
    runner = runpy.run_path(str(REPO / "tests/browser-wpt/wpt-reftests.py"))
    return set(runner["manifest_items"](manifest))


def suite_run_context(commit, prefix, engine_sha, manifest_sha):
    runners = ("tools/foafnaut-ab.py", "tests/browser-wpt/wpt-reftests.py",
               "tests/browser-wpt/reftest-render.ts")
    return {"format": "foafnaut-ab-suite-run-v1", "commit": commit, "prefix": prefix,
            "engineSha256": engine_sha, "manifestSha256": manifest_sha,
            "runnerSha256": {name: file_sha256(REPO / name) for name in runners}}


def write_suite_run(directory, record):
    """Only an atomic completed receipt makes results reusable; interrupted runs stay running."""
    path = directory / "run.json"
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(record, sort_keys=True, indent=2) + "\n")
    temporary.replace(path)


def checked_suite(cache, commit, prefix, engine_sha, manifest_sha=None, expected_names=None,
                  require_complete=True):
    """Validate the producer's receipt before either a cache hit or comparison.
    Commit-to-library and WPT-checkout provenance still come from the build/input receipts."""
    path = suite_dir(cache, commit, prefix) / "results.json"
    result = json.loads(path.read_text())
    label = f"{commit[:12]} {prefix}"
    def require(ok, why):
        if not ok:
            raise ValueError(f"{label}: {why}; results are not valid for this comparison")
    require(result.get("format") == "factoidal-wpt-reftests-v1", "unknown result format")
    require(result.get("valid") is True, f"invalid suite: {result.get('invalidReason')}")
    require(result.get("prefix") == prefix and result.get("shard") == [0, 1], "wrong prefix or partial shard")
    require(result.get("engine", {}).get("sha256") == engine_sha, "native library SHA-256 differs")
    measured_manifest = result.get("manifestSha256", "")
    require(isinstance(measured_manifest, str) and len(measured_manifest) == 64
            and all(c in "0123456789abcdef" for c in measured_manifest), "missing manifest SHA-256")
    require(manifest_sha is None or measured_manifest == manifest_sha, "manifest SHA-256 differs")
    tests = result.get("tests")
    require(isinstance(tests, list) and bool(tests), "empty test population")
    names, counts = set(), {}
    for test in tests:
        require(isinstance(test, dict), "malformed test entry")
        name, status = test.get("test"), test.get("status")
        require(isinstance(name, str) and name.startswith(prefix) and name not in names,
                "wrong or duplicate test name")
        require(status in {"PASS", "FAIL", "TIMEOUT", "ERROR", "CRASH", "STALL", "EXCLUDED"},
                "missing or unknown test status")
        names.add(name)
        counts[status] = counts.get(status, 0) + 1
    excluded = counts.pop("EXCLUDED", 0)
    total = len(tests) - excluded
    require(expected_names is None or names == expected_names, "test population differs from the manifest")
    require(counts.get("CRASH", 0) != total, "all non-excluded tests CRASH")
    totals = result.get("totals", {})
    require(total > 0 and totals.get("tests") == total and totals.get("excluded", 0) == excluded,
            "test counts differ from the recorded population")
    require(totals.get("passed") == counts.get("PASS", 0) and totals.get("statuses") == counts,
            "status counts differ from the test records")
    require(totals.get("harnessErrors") == counts.get("ERROR", 0)
            and counts.get("ERROR", 0) < 0.005 * total, "invalid harness-error coverage")
    if require_complete:
        run = json.loads((path.parent / "run.json").read_text())
        context = suite_run_context(commit, prefix, engine_sha, measured_manifest)
        require(run.get("status") == "completed" and run.get("returncode") == 0,
                "runner did not complete successfully")
        require(all(run.get(k) == v for k, v in context.items()),
                "completion receipt input or runner hashes differ")
        require(run.get("resultsSha256") == file_sha256(path), "results differ from the completed run")
    return result


def suites(cache, ref, manifest, wpt, first=None, jobs=2, use_release=True):
    ensure_runtime()
    commit = sha(ref)
    lib = lib_path(cache, commit)
    if not lib.exists() and not (use_release and fetch_release(commit, lib)):
        sys.exit(f"no library for {commit[:12]}; run: build {ref}")
    engine_sha, manifest_sha = file_sha256(lib), file_sha256(manifest)
    population = manifest_names(manifest)
    order = ([first] if first in SUITES else []) + [p for p in SUITES if p != first]
    for p in order:
        d = suite_dir(cache, commit, p)
        if (d / "results.json").exists() or (d / "run.json").exists():
            checked_suite(cache, commit, p, engine_sha, manifest_sha, {n for n in population if n.startswith(p)})
            print(f"suites {commit[:12]} {p}: kept")
            continue
        d.mkdir(parents=True, exist_ok=True)
        run = suite_run_context(commit, p, engine_sha, manifest_sha)
        write_suite_run(d, dict(run, status="running"))
        with open(d.with_suffix(".log"), "w") as f:
            rc = subprocess.run([sys.executable, "tests/browser-wpt/wpt-reftests.py", "run", "--manifest", str(manifest),
                                 "--wpt-root", str(wpt), "--native-engine", str(lib), "--prefix", p,
                                 "--out", str(d), "--jobs", str(jobs)],
                                cwd=REPO, env=env_path(), stdout=f, stderr=subprocess.STDOUT).returncode
        print(f"suites {commit[:12]} {p}: rc {rc}", flush=True)
        res = d / "results.json"
        finished = dict(run, status="failed", returncode=rc)
        if res.exists():
            finished["resultsSha256"] = file_sha256(res)
        if rc != 0:
            write_suite_run(d, finished)
            sys.exit(f"suites {commit[:12]} {p}: runner failed (rc {rc}); see {d.with_suffix('.log')}")
        try:
            checked_suite(cache, commit, p, engine_sha, manifest_sha,
                          {n for n in population if n.startswith(p)}, require_complete=False)
        except (OSError, ValueError, TypeError, AttributeError) as error:
            write_suite_run(d, dict(finished, error=str(error)))
            raise
        write_suite_run(d, dict(finished, status="completed"))
        checked_suite(cache, commit, p, engine_sha, manifest_sha, {n for n in population if n.startswith(p)})


def compare(cache, base, branch, accepted, manifest=None):
    a_sha, b_sha = sha(base), sha(branch)
    lost_total, unaccepted = 0, []
    try:
        engines = {c: file_sha256(lib_path(cache, c)) for c in (a_sha, b_sha)}
        if manifest is None:
            first = suite_dir(cache, a_sha, SUITES[0]) / "results.json"
            manifest = json.loads(first.read_text())["manifest"]
        manifest_sha = file_sha256(manifest)
        population = manifest_names(manifest)
    except (OSError, ValueError, KeyError, TypeError) as error:
        print(f"comparison invalid: {error}")
        return 1
    for p in SUITES:
        try:
            expected = {n for n in population if n.startswith(p)}
            ra = checked_suite(cache, a_sha, p, engines[a_sha], manifest_sha, expected)
            rb = checked_suite(cache, b_sha, p, engines[b_sha], manifest_sha, expected)
            a = {t["test"]: t["status"] for t in ra["tests"]}
            b = {t["test"]: t["status"] for t in rb["tests"]}
            if set(a) != set(b):
                raise ValueError("base and branch test populations differ")
        except (OSError, ValueError, TypeError, AttributeError) as error:
            print(f"{p}: comparison invalid: {error}")
            unaccepted.append(f"invalid {p}")
            continue
        pa = sum(s == "PASS" for s in a.values())
        pb = sum(s == "PASS" for s in b.values())
        gained = sorted(t for t in b if b[t] == "PASS" and a.get(t) != "PASS")
        lost = sorted(t for t in a if a[t] == "PASS" and b.get(t) != "PASS")
        lost_total += len(lost)
        print(f"{p}: base {pa} of {len(a)}, branch {pb} of {len(b)}; gained {len(gained)}, lost {len(lost)}")
        for t in lost:
            note = f" (accepted: {accepted[t]})" if t in accepted else ""
            print(f"   lost {t} {b.get(t)}{note}")
            if t not in accepted:
                unaccepted.append(t)
        for t in gained:
            print(f"   gained {t}")
    print(f"lost {lost_total}, not accepted {len(unaccepted)}")
    return 1 if unaccepted else 0


def render_page(z, lib, out):
    with zipfile.ZipFile(z) as f:
        m = json.loads(f.read("manifest.json"))
        png = f.read(m["reference"]["file"])
    w, h = struct.unpack(">II", png[16:24])
    d = out / m["id"]
    d.mkdir(parents=True, exist_ok=True)
    job = d / "job.jsonl"
    job.write_text(json.dumps({"url": m["url"], "width": w, "height": h, "file": "ours.png"}) + "\n")
    cmd = ["timeout", "900", "deno", "run", "-A", "--unstable-ffi", "--preload",
           "labs/demos/foafnaut/realpages/replay.ts", "tests/browser-wpt/reftest-render.ts",
           "--native-engine", str(lib), "--list", str(job), "--out", str(d)]
    p = subprocess.run(cmd, cwd=REPO, env=dict(env_path(), REALPAGES_REPLAY=str(Path(z).resolve())),
                       capture_output=True, text=True)
    (d / "log.txt").write_text(p.stdout + "\n--stderr--\n" + p.stderr[-20000:])
    done = [l for l in p.stdout.splitlines() if l.startswith("__done ")]
    r = json.loads(done[-1][7:]) if done else {"status": "nodone", "rc": p.returncode}
    r["id"] = m["id"]
    return r


def pages(cache, base, branch, realpages):
    """Both libraries render each page at the same moment, so load affects them alike. The
    times are still wall-clock: compare them only from a machine with no build running."""
    ensure_runtime()
    a_sha, b_sha = sha(base), sha(branch)
    libs = {"A": lib_path(cache, a_sha), "B": lib_path(cache, b_sha)}
    out = cache / "pages" / f"{a_sha[:12]}-{b_sha[:12]}"
    rows = {}
    for z in sorted(glob.glob(os.path.join(realpages, "*", "*.zip"))):
        with cf.ThreadPoolExecutor(2) as ex:
            fut = {k: ex.submit(render_page, z, libs[k], out / k) for k in libs}
            r = {k: f.result() for k, f in fut.items()}
        rows[r["A"]["id"]] = r
        a, b = r["A"], r["B"]
        pic = "same" if a.get("sha") is not None and a.get("sha") == b.get("sha") else "DIFF"
        print(f"{a['id']:28} {a.get('status')}/{b.get('status'):10} {pic:5} {a.get('ms', '-'):>7} {b.get('ms', '-'):>7}", flush=True)
    (out / "results.json").write_text(json.dumps(rows))
    same_status = sum(r["A"].get("status") == r["B"].get("status") for r in rows.values())
    same_pic = sum(r["A"].get("sha") is not None and r["A"].get("sha") == r["B"].get("sha") for r in rows.values())
    ta = sum(r["A"].get("ms", 0) or 0 for r in rows.values())
    tb = sum(r["B"].get("ms", 0) or 0 for r in rows.values())
    print(f"pages {len(rows)}; same status {same_status}; same picture {same_pic}; total ms {ta} -> {tb}")
    print(f"pictures: {out}/A and {out}/B; look at every DIFF before landing")
    return 0 if same_status == len(rows) else 1


def frame_measure(cache, key, lib, instructions, ir=None):
    """`frame-budget.py measure` of one library, kept under `cache/frames` by KEY (a commit, or
    the checksum of a library given by path) and by whether it has the callgrind metrics."""
    out = cache / "frames" / f"{key}{'-instr' if instructions else ''}.json"
    if out.exists():
        kept = json.loads(out.read_text())
        if kept.get("libSha256") != file_sha256(lib):
            sys.exit(f"frames {key[:12]}: cached native library SHA-256 differs or is absent; use fresh evidence")
        if kept.get("pagesSha256") != file_sha256(REPO / "tools/frame-budget/pages.json"):
            sys.exit(f"frames {key[:12]}: cached page inputs differ or have no SHA-256; use fresh evidence")
        if kept.get("instructions") is not instructions:
            sys.exit(f"frames {key[:12]}: cached instruction mode differs")
        print(f"frames {key[:12]}: kept {out}")
        return out
    out.parent.mkdir(parents=True, exist_ok=True)
    cmd = [sys.executable, str(REPO / "tools/frame-budget.py"), "measure", "--lib", str(lib), "--out", str(out)]
    if instructions:
        cmd.append("--instructions")
    if ir:
        cmd += ["--ir", str(ir)]
    print(f"frames {key[:12]}: measuring {lib}", flush=True)
    rc = subprocess.run(cmd, cwd=REPO, stdout=subprocess.DEVNULL).returncode
    if rc != 0:
        out.unlink(missing_ok=True)
        sys.exit(f"frame-budget measure of {lib} failed (rc {rc})")
    return out


def frames(cache, base, branch, instructions=False, lib_base=None, lib_branch=None, ir=None, use_release=True):
    """The frame budget measures of both commits, one after the other (never together: the
    times and the callgrind jobs would disturb each other), then `frame-budget.py compare`.
    A library given by path is kept by its sha256, not by commit."""
    import hashlib

    def one(ref, lib, side):
        if lib:
            key = "lib-" + hashlib.sha256(Path(lib).read_bytes()).hexdigest()[:12]
            return frame_measure(cache, key, lib, instructions, ir)
        commit = sha(ref)
        return frame_measure(cache, commit, build(cache, ref, side, use_release), instructions, ir)
    a = one(base, lib_base, "a")
    b = one(branch, lib_branch, "b")
    return subprocess.run([sys.executable, str(REPO / "tools/frame-budget.py"), "compare", str(a), str(b),
                           "--pages", str(REPO / "tools/frame-budget/pages.json")],
                          cwd=REPO).returncode


def overlap(base, new, branch):
    """Files that main changed after the gate (BASE..NEW) and that the branch's own commits
    change. BRANCH may be the gated commit or the one rebased onto NEW: its own commits are
    NEW..BRANCH when it descends from NEW, else BASE..BRANCH."""
    def files(rng):
        return set(git("log", "--format=", "--name-only", rng).split())
    rebased = subprocess.run(["git", "merge-base", "--is-ancestor", sha(new), sha(branch)], cwd=REPO).returncode == 0
    moved = files(f"{sha(base)}..{sha(new)}")
    mine = files(f"{sha(new) if rebased else sha(base)}..{sha(branch)}")
    both = sorted(moved & mine)
    if not both:
        print("no file changed on both sides: the gate result still holds after the rebase")
        return 0
    print("changed on both sides (read these diffs; gate again if the change can meet yours):")
    for f in both:
        print("  ", f)
    return 1


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cache", type=Path, default=Path(os.environ.get("FOAFNAUT_AB_CACHE", Path.home() / ".cache/foafnaut-ab")))
    ap.add_argument("--manifest", default=os.environ.get("FOAFNAUT_AB_MANIFEST"))
    ap.add_argument("--wpt", default=os.environ.get("FOAFNAUT_AB_WPT"))
    ap.add_argument("--realpages", default=os.environ.get("FOAFNAUT_AB_REALPAGES"))
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--no-release", action="store_true",
                    help="build locally even when factoidal-builds has a release of the commit")
    ap.add_argument("--accept", action="append", default=[], metavar="TEST=ISSUE",
                    help="a lost test the owner accepted, with the issue that records it")
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name, refs in [("build", ["ref"]), ("suites", ["ref"]), ("compare", ["base", "branch"]),
                       ("pages", ["base", "branch"]), ("overlap", ["base", "new", "branch"]),
                       ("frames", ["base", "branch"]), ("gate", ["base", "branch"])]:
        sp = sub.add_parser(name)
        for r in refs:
            sp.add_argument(r)
        if name in ("suites", "gate"):
            sp.add_argument("--first", help="suite prefix to run first, e.g. /css/css-backgrounds/")
        if name == "gate":
            sp.add_argument("--no-pages", action="store_true")
            sp.add_argument("--no-frames", action="store_true")
        if name == "frames":
            sp.add_argument("--instructions", action="store_true", help="also run the callgrind jobs")
            sp.add_argument("--lib-base", help="engine library of BASE, instead of the kept build")
            sp.add_argument("--lib-branch", help="engine library of BRANCH, instead of the kept build")
            sp.add_argument("--ir", help="generated C directory for the static counts (both sides)")
    a = ap.parse_args()
    a.cache.mkdir(parents=True, exist_ok=True)
    accepted = dict(x.split("=", 1) for x in a.accept)
    need = lambda *ks: [sys.exit(f"--{k} (or FOAFNAUT_AB_{k.upper()}) is required") for k in ks if not getattr(a, k)]
    if a.cmd == "build":
        build(a.cache, a.ref, use_release=not a.no_release)
    elif a.cmd == "suites":
        need("manifest", "wpt")
        suites(a.cache, a.ref, a.manifest, a.wpt, a.first, a.jobs, not a.no_release)
    elif a.cmd == "compare":
        sys.exit(compare(a.cache, a.base, a.branch, accepted, a.manifest))
    elif a.cmd == "pages":
        need("realpages")
        sys.exit(pages(a.cache, a.base, a.branch, a.realpages))
    elif a.cmd == "overlap":
        sys.exit(overlap(a.base, a.new, a.branch))
    elif a.cmd == "frames":
        sys.exit(frames(a.cache, a.base, a.branch, a.instructions, a.lib_base, a.lib_branch, a.ir,
                        not a.no_release))
    elif a.cmd == "gate":
        need("manifest", "wpt")
        with cf.ThreadPoolExecutor(2) as ex:
            for f in [ex.submit(build, a.cache, a.base, "a", not a.no_release),
                      ex.submit(build, a.cache, a.branch, "b", not a.no_release)]:
                f.result()
        with cf.ThreadPoolExecutor(2) as ex:
            for f in [ex.submit(suites, a.cache, r, a.manifest, a.wpt, a.first, a.jobs) for r in (a.base, a.branch)]:
                f.result()
        rc = compare(a.cache, a.base, a.branch, accepted, a.manifest)
        if rc == 0 and not a.no_pages:
            need("realpages")
            rc = pages(a.cache, a.base, a.branch, a.realpages)
        if rc == 0 and not a.no_frames:
            rc = frames(a.cache, a.base, a.branch, use_release=not a.no_release)
        sys.exit(rc)


if __name__ == "__main__":
    main()
