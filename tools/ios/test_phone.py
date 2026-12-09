#!/usr/bin/env python3
"""Linux test of tools/ios/phone.sh. No Xcode, no phone, no network, no Lean build.

A temporary git repository with two commits serves `review` and `apply`; a fake `xcrun` on PATH
serves `lockstate` and `run`; the other subcommands are checked in --print-commands mode against
the command lines they must print. Prints "N pass, M fail (out of T)" and exits 1 on a failure.
"""
import hashlib
import importlib.util
import json
import os
import shlex
import stat
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.dirname(os.path.dirname(HERE))
SCRIPT = os.path.join(HERE, "phone.sh")
DEVICE = "00008110-0011223344556677"   # a made-up id, for the masking checks
RESULTS = []


def check(name, ok, detail=""):
    ok = bool(ok)
    RESULTS.append(ok)
    print(("PASS " if ok else "FAIL ") + name + ("" if ok else "  " + str(detail)[:3000]))


def load_lib():
    spec = importlib.util.spec_from_file_location("phone_lib", os.path.join(HERE, "phone_lib.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def run(args, env_extra=None, path_prefix=None):
    env = dict(os.environ)
    for k in list(env):
        if k.startswith("BUBBLEPOP_") or k == "CARGO_TARGET_DIR":
            del env[k]
    env.update(env_extra or {})
    if path_prefix:
        env["PATH"] = path_prefix + os.pathsep + env["PATH"]
    r = subprocess.run([SCRIPT] + args, capture_output=True, text=True, env=env)
    return r.returncode, r.stdout, r.stderr


def git(repo, *args, out=False):
    r = subprocess.run(["git", "-C", repo, "-c", "user.name=t", "-c", "user.email=test",
                        "-c", "commit.gpgsign=false"] + list(args), capture_output=True, text=True)
    if r.returncode:
        raise RuntimeError("git %s: %s" % (" ".join(args), r.stderr))
    return r.stdout.strip() if out else None


def write(root, rel, text, mode=0o644):
    p = os.path.join(root, rel)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "w") as f:
        f.write(text)
    os.chmod(p, mode)


HOST_FILES = {
    "tools/ios/BubblePopView.m": "// view\n", "tools/ios/BubblePopView.h": "// header\n",
    "tools/ios/Probe.m": "// probe\n", "tools/ios/signing/Info.plist": "<plist/>\n",
    "tools/ios/frame-record.py": "# reader\n", "tools/ios/test_frame_record.py": "# test\n",
    "tools/ios/perf/phone-records.py": "# phone records\n",
    "tools/ios/pages/foafnaut-ident-sound-noconv.html": "<html>page</html>\n",
    "tools/ios/view-host/Cargo.toml": '[package]\nname="h"\n[dependencies]\nl = { path = "../wd-listener" }\n',
    "tools/ios/view-host/Cargo.lock": "# lock\n",
    "tools/ios/view-host/src/lib.rs": ('// mod commented;\n'
                                       '#[path = "../../../../labs/demos/foafnaut/native-desktop/src/gpu.rs"]\n'
                                       'mod gpu;\n#[path = "../../../../labs/demos/foafnaut/native-desktop/src/layers.rs"]\n'
                                       'mod layers;\nmod helper;\n'),
    "tools/ios/view-host/src/helper.rs": "pub fn f() {}\n",
    "tools/ios/wd-listener/Cargo.toml": '[package]\nname="l"\n',
    "tools/ios/wd-listener/Cargo.lock": "# lock\n",
    "tools/ios/wd-listener/src/lib.rs": "pub fn g() {}\n",
    "labs/demos/foafnaut/native-desktop/src/gpu.rs": 'const X: &str = include_str!("../tests/fixtures/a.wgsl");\n'
                                                     'const Y: &str = include_str!("../tests/fixtures/absent.wgsl");\n',
    "labs/demos/foafnaut/native-desktop/src/layers.rs": "// layers\n",
    "labs/demos/foafnaut/native-desktop/tests/fixtures/a.wgsl": "// wgsl\n",
}


def make_repos(root):
    """origin (two commits on branch `feature`), a clone REPO, and TREE holding commit 1."""
    origin, repo, tree = (os.path.join(root, n) for n in ("origin", "repo", "tree"))
    os.makedirs(origin)
    git(origin, "init", "-q", "-b", "main")
    files1 = {"tools/a.txt": "a1\n", "tools/same.txt": "s1\n", "tools/held.txt": "h1\nline2\n",
              "tools/gone.txt": "g1\n", "formal/lean4/X.lean": "x1\n", "labs/demos/foafnaut/y.sh": "y1\n",
              "docs/outside.md": "o1\n"}
    for k, v in files1.items():
        write(origin, k, v)
    git(origin, "add", "-A")
    git(origin, "commit", "-q", "-m", "one")
    c1 = git(origin, "rev-parse", "HEAD", out=True)
    subprocess.run(["git", "clone", "-q", origin, repo], check=True, capture_output=True)
    os.makedirs(tree)
    a = subprocess.run(["git", "-C", repo, "archive", c1], capture_output=True, check=True)
    subprocess.run(["tar", "-x", "-C", tree], input=a.stdout, check=True)
    git(origin, "checkout", "-q", "-b", "feature")
    write(origin, "tools/a.txt", "a2\n")
    write(origin, "tools/same.txt", "s2\n")
    write(origin, "tools/held.txt", "h2\nline2\n")
    os.remove(os.path.join(origin, "tools/gone.txt"))
    write(origin, "tools/new-tool.sh", "#!/bin/sh\necho new\n", 0o755)
    write(origin, "tools/CLAUDE.md", "instructions\n")
    write(origin, "tools/sub/AGENTS.md", "instructions\n")
    write(origin, "tools/.claude/settings.json", "{}\n")
    write(origin, "formal/lean4/X.lean", "x2\n")
    write(origin, "docs/outside.md", "o2\n")
    for k, v in HOST_FILES.items():
        write(origin, k, v)
    git(origin, "add", "-A")
    git(origin, "commit", "-q", "-m", "two")
    c2 = git(origin, "rev-parse", "HEAD", out=True)
    # TREE: same.txt already holds the new text; held.txt has a local change.
    write(tree, "tools/same.txt", "s2\n")
    write(tree, "tools/held.txt", "h1 local\nline2\n")
    return origin, repo, tree, c1, c2


def fake_xcrun(bindir):
    """xcrun that answers devicectl lockState and process launch like the real tool, roughly."""
    os.makedirs(bindir)
    script = r'''#!/usr/bin/env python3
import json, os, sys, time
a = sys.argv[1:]
dev = a[a.index("--device") + 1] if "--device" in a else "?"
if a[:4] == ["devicectl", "device", "info", "lockState"]:
    locked = os.environ.get("FAKE_LOCKED") == "1"
    j = a[a.index("--json-output") + 1]
    json.dump({"result": {"passcodeRequired": locked, "unlockedSinceBoot": True}}, open(j, "w"))
    print("Lock state of %s:" % dev)
    print("  passcodeRequired: %s" % ("true" if locked else "false"))
    sys.exit(0)
if a[:4] == ["devicectl", "device", "process", "launch"]:
    print("Launched application on device %s" % dev, flush=True)
    for t in range(3):
        print(json.dumps({"bubblepopFrames": 30, "seconds": t + 1, "fps": 30.0}), flush=True)
    print("render failed once on %s" % dev, flush=True)
    time.sleep(float(os.environ.get("FAKE_RUN_SECONDS", "30")))
    sys.exit(0)
print("fake xcrun: unexpected %s" % a, file=sys.stderr)
sys.exit(9)
'''
    p = os.path.join(bindir, "xcrun")
    with open(p, "w") as f:
        f.write(script)
    os.chmod(p, 0o755)
    return bindir


def test_review_apply(root, lib):
    origin, repo, tree, c1, c2 = make_repos(root)
    work = os.path.join(root, "work")
    env = {"BUBBLEPOP_PHONE_WORK": work, "BUBBLEPOP_PHONE_REPO": repo, "BUBBLEPOP_PHONE_TREE": tree}
    out_dir = os.path.join(work, "out")

    rc, out, err = run(["apply", c2, "--base", c1], env)
    check("apply before review is refused", rc != 0 and "no review" in out, out + err)

    rc, out, err = run(["review", "feature"], env)
    check("review exits 0", rc == 0, out + err)
    check("review prints the full commit id", "sha=%s" % c2 in out, out)
    diff = os.path.join(out_dir, "review", c2 + ".diff")
    check("review saves the full raw diff", os.path.isfile(diff) and "tools/a.txt" in open(diff).read(), diff)
    check("review prints the counts", "mode-160000 lines=0 quoted names=0" in out and "paths=" in out, out)
    instr = out.split("--- agent-instruction and git-control paths")[1] if "--- agent-instruction" in out else ""
    check("review prints the instruction paths in full",
          "tools/CLAUDE.md" in instr and "tools/sub/AGENTS.md" in instr and "tools/.claude/settings.json" in instr
          and "tools/a.txt" not in instr, instr)
    check("review ends with its marker", out.rstrip().endswith("PHONE_REVIEW_DONE rc=0"), out)
    logs = os.listdir(os.path.join(out_dir, "logs"))
    check("review writes a log file", any(n.startswith("review-") for n in logs), logs)

    rc, out, err = run(["apply", "feature", "--base", c1], env)
    check("apply refuses a branch name", rc != 0 and "40-character" in out, out + err)
    rc, out, err = run(["apply", c2[:12], "--base", c1], env)
    check("apply refuses a short id", rc != 0 and "40-character" in out, out + err)
    rc, out, err = run(["apply", c2], env)
    check("apply with no recorded base asks for --base", rc != 0 and "--base" in out, out + err)

    rc, out, err = run(["apply", c2, "--base", c1], env)
    check("apply exits 0", rc == 0, out + err)
    check("apply counts written, same, held",
          "written=%d same=1 held=1 skipped=3 deleted=1 forced=0" % (3 + len(HOST_FILES)) in out, out)
    t = lambda p: open(os.path.join(tree, p)).read()
    check("written: a changed file", t("tools/a.txt") == "a2\n" and t("formal/lean4/X.lean") == "x2\n")
    check("held: the local change stays", t("tools/held.txt") == "h1 local\nline2\n" and "HELD tools/held.txt" in out, out)
    check("deleted: the file stays in TREE", os.path.exists(os.path.join(tree, "tools/gone.txt")))
    check("skipped: instruction files not written",
          not os.path.exists(os.path.join(tree, "tools/CLAUDE.md"))
          and not os.path.exists(os.path.join(tree, "tools/sub/AGENTS.md"))
          and not os.path.exists(os.path.join(tree, "tools/.claude")) and "SKIP tools/CLAUDE.md" in out, out)
    check("paths outside formal/lean4, labs/demos/foafnaut, tools are not written",
          t("docs/outside.md") == "o1\n")
    mode = os.stat(os.path.join(tree, "tools/new-tool.sh")).st_mode
    check("executable bit of a 100755 file", mode & stat.S_IXUSR, oct(mode))
    check("host files arrive under tools/ and labs/", os.path.exists(os.path.join(tree, "tools/ios/view-host/src/lib.rs")))
    base = json.load(open(os.path.join(work, "state", "tree-base.json")))
    check("apply records the new base", base.get("base") == c2, base)

    rc, out, err = run(["apply", c2, "--base", c1, "--force-local"], env)
    check("force: the held file is replaced", rc == 0 and t("tools/held.txt") == "h2\nline2\n" and "FORCED" in out, out)
    backups = []
    for dp, _d, fs in os.walk(os.path.join(out_dir, "apply-backup")):
        backups += [os.path.join(dp, f) for f in fs]
    check("force: a backup of the local file is kept",
          any(open(b).read() == "h1 local\nline2\n" for b in backups), backups)
    rc, out, err = run(["apply", c2], env)
    check("apply again from the recorded base: nothing to write", rc == 0 and "written=0" in out, out)
    return repo, c1, c2, work


def test_host(repo, c1, c2, work, tree_for_print):
    page_sha = hashlib.sha256(HOST_FILES["tools/ios/pages/foafnaut-ident-sound-noconv.html"].encode()).hexdigest()
    host = os.path.join(work, "host-tree")
    cargo = os.path.join(work, "cargo-target")
    env = {"BUBBLEPOP_PHONE_WORK": work, "BUBBLEPOP_PHONE_REPO": repo, "BUBBLEPOP_PHONE_TREE": tree_for_print}
    rc, out, err = run(["--print-commands", "host", "--sha", c2, "--page-sha256", page_sha], env)
    check("host --print-commands exits 0", rc == 0, out + err)
    lines = out.splitlines()
    want = []
    for p in ["tools/ios/BubblePopView.m", "tools/ios/view-host/src/helper.rs",
              "tools/ios/wd-listener/src/lib.rs", "labs/demos/foafnaut/native-desktop/src/gpu.rs",
              "labs/demos/foafnaut/native-desktop/src/layers.rs",
              "labs/demos/foafnaut/native-desktop/tests/fixtures/a.wgsl",
              "tools/ios/pages/foafnaut-ident-sound-noconv.html"]:
        want.append("git -C %s cat-file blob %s:%s > %s" % (repo, c2, p, os.path.join(host, p)))
    missing = [w for w in want if w not in lines]
    check("host: files of the commit, with #[path], mod, path dependency and include targets", not missing, missing)
    check("host: an include that is not in the commit is a note, not a failure",
          "include of labs/demos/foafnaut/native-desktop/tests/fixtures/absent.wgsl" in out
          and "is not in the commit" in out, out)
    check("host: a commented-out mod is not read", "commented" not in out.replace("// mod", ""), out)
    exp = [
        'xcrun --sdk iphoneos clang -fsyntax-only -fobjc-arc -Wall -Wextra -target arm64-apple-ios18.0 '
        '-isysroot "$(xcrun --sdk iphoneos --show-sdk-path)" -I %s %s'
        % (os.path.join(host, "tools/ios"), os.path.join(host, "tools/ios/BubblePopView.m")),
        'xcrun --sdk iphoneos clang -fsyntax-only -fobjc-arc -Wall -Wextra -target arm64-apple-ios18.0 '
        '-isysroot "$(xcrun --sdk iphoneos --show-sdk-path)" -I %s %s'
        % (os.path.join(host, "tools/ios"), os.path.join(host, "tools/ios/Probe.m")),
        "python3 %s" % os.path.join(host, "tools/ios/test_frame_record.py"),
        "env CARGO_TARGET_DIR=%s cargo build --release --locked --target aarch64-apple-ios --manifest-path %s"
        % (cargo, os.path.join(host, "tools/ios/view-host/Cargo.toml")),
    ]
    missing = [w for w in exp if w not in lines]
    check("host: clang, frame-record test and cargo command lines", not missing, missing)
    check("host --print-commands writes nothing", not os.path.exists(host))

    rc, out, err = run(["--print-commands", "host", "--sha", c2, "--page-sha256", "0" * 64], env)
    check("host stops when the page sha256 differs", rc == 3 and "not the expected" in out, out + err)
    rc, out, err = run(["--print-commands", "host", "--sha", c1, "--page-sha256", page_sha], env)
    check("host fails with a clear message when host files are not in the commit",
          rc != 0 and "does not have these host files" in out and "tools/ios/view-host/Cargo.toml" in out, out)
    rc, out, err = run(["--print-commands", "host", "--sha", "feature", "--page-sha256", page_sha], env)
    check("host refuses a branch name", rc != 0 and "40-character" in out, out)


def test_host_portable_crates(root):
    """The portable iOS host follows Cargo crates and their modules at one commit."""
    lib = load_lib()
    repo = os.path.join(root, "portable-host")
    work = os.path.join(root, "portable-work")
    os.makedirs(repo)
    git(repo, "init", "-q", "-b", "main")
    core = "labs/demos/foafnaut/native-core"
    renderer = "labs/demos/foafnaut/native-renderer"
    files = dict(HOST_FILES)
    files.update({
        "tools/ios/view-host/Cargo.toml": (
            '[package]\nname="bubblepop-ios-view-host"\n[dependencies]\n'
            'bubblepop-native-core = { path = "../../../labs/demos/foafnaut/native-core" }\n'
            'bubblepop-native-renderer = { path = "../../../labs/demos/foafnaut/native-renderer", features = ["metal"] }\n'
            'bubblepop-wd-listener = { path = "../wd-listener" }\n'),
        "tools/ios/view-host/src/lib.rs": "mod helper;\n",
        core + "/Cargo.toml": '[package]\nname="bubblepop-native-core"\n',
        core + "/Cargo.lock": "# core lock\n",
        core + "/src/lib.rs": "pub mod runtime;\npub mod frame_packet;\n",
        core + "/src/runtime.rs": "pub struct RuntimePreferences;\n",
        core + "/src/frame_packet.rs": "pub struct Scene;\n",
        renderer + "/Cargo.toml": (
            '[package]\nname="bubblepop-native-renderer"\n[dependencies]\n'
            'bubblepop-native-core = { path = "../native-core" }\n'),
        renderer + "/Cargo.lock": "# renderer lock\n",
        renderer + "/src/lib.rs": "pub mod gpu;\npub mod layers;\n",
        renderer + "/src/gpu.rs": 'const SHADER: &str = include_str!("../tests/fixtures/paint.wgsl");\n',
        renderer + "/src/layers.rs": "pub struct Layers;\n",
        renderer + "/tests/fixtures/paint.wgsl": "// renderer shader\n",
    })
    for path, data in files.items():
        write(repo, path, data)
    git(repo, "add", "-A")
    git(repo, "commit", "-q", "-m", "portable host fixture")
    commit = git(repo, "rev-parse", "HEAD", out=True)
    page = "tools/ios/pages/foafnaut-ident-sound-noconv.html"
    cfg = lib.Config({"BUBBLEPOP_PHONE_REPO": repo, "BUBBLEPOP_PHONE_WORK": work})
    required, optional, notes = lib.host_files(cfg, commit, page)
    needed = [core + "/" + name for name in
              ("Cargo.toml", "Cargo.lock", "src/lib.rs", "src/runtime.rs", "src/frame_packet.rs")]
    needed += [renderer + "/" + name for name in
               ("Cargo.toml", "Cargo.lock", "src/lib.rs", "src/gpu.rs", "src/layers.rs", "tests/fixtures/paint.wgsl")]
    check("portable host: both shared crates, runtime module and shader are collected",
          all(path in required for path in needed), (required, optional))
    check("portable host: Cargo dependency traversal reaches the shared core through both hosts",
          ("path dependency %s of tools/ios/view-host" % core) in notes
          and ("path dependency %s of %s" % (core, renderer)) in notes, notes)
    check("portable host: the shared core is included only once",
          all(required.count(path) == 1 for path in needed), required)
    check("portable host: unrelated desktop files in the commit are excluded",
          not any("native-desktop/" in path for path in required + optional), (required, optional))

    runtime = core + "/src/runtime.rs"
    write(repo, runtime, "// uncommitted local edit\n")
    check("portable host: runtime bytes are pinned to the requested commit",
          lib.blob(cfg, commit, runtime) == files[runtime].encode())
    env = {"BUBBLEPOP_PHONE_WORK": work, "BUBBLEPOP_PHONE_REPO": repo, "BUBBLEPOP_PHONE_TREE": REPO_ROOT}
    page_sha = hashlib.sha256(files[page].encode()).hexdigest()
    rc, out, err = run(["--print-commands", "host", "--sha", commit, "--page-sha256", page_sha], env)
    host = os.path.join(work, "host-tree")
    expected = ["git -C %s cat-file blob %s:%s > %s" %
                (repo, commit, path, os.path.join(host, path)) for path in needed]
    check("portable host: the dry-run plan copies shared sources without writing the host tree",
          rc == 0 and all(line in out.splitlines() for line in expected)
          and not os.path.exists(host), out + err)

    git(repo, "rm", "-q", "-f", runtime)
    git(repo, "commit", "-q", "-m", "missing runtime fixture")
    missing_commit = git(repo, "rev-parse", "HEAD", out=True)
    failure = ""
    try:
        lib.host_files(cfg, missing_commit, page)
    except lib.Fail as exc:
        failure = str(exc)
    check("portable host: a declared runtime module missing from the commit is rejected",
          runtime in failure and "mod runtime" in failure, failure)


def test_host_headers(root):
    """Objective-C headers come from the #import lines of the commit; the compile check has the
    defines of the app build."""
    page = "tools/ios/pages/foafnaut-ident-sound-noconv.html"
    psha = hashlib.sha256(HOST_FILES[page].encode()).hexdigest()
    cnt = [0]

    def commit(overrides, drop=()):
        cnt[0] += 1
        repo = os.path.join(root, "hdr%d" % cnt[0])
        os.makedirs(repo)
        git(repo, "init", "-q", "-b", "main")
        files = dict(HOST_FILES)
        files.update(overrides)
        for k in drop:
            files.pop(k, None)
        for k, v in files.items():
            write(repo, k, v)
        git(repo, "add", "-A")
        git(repo, "commit", "-q", "-m", "x")
        return repo, git(repo, "rev-parse", "HEAD", out=True)

    def host(repo, sha):
        work = os.path.join(root, "hdrwork%d" % cnt[0])
        env = {"BUBBLEPOP_PHONE_WORK": work, "BUBBLEPOP_PHONE_REPO": repo, "BUBBLEPOP_PHONE_TREE": REPO_ROOT}
        rc, out, err = run(["--print-commands", "host", "--sha", sha, "--page-sha256", psha], env)
        return env, work, rc, out, err

    probe = ('#ifdef BUBBLEPOP_VIEW_PROBE\n#import "BubblePopMemory.h"\n#endif\n'
             '#import <UIKit/UIKit.h>\n#import <NoSuchSystem/Nothing.h>\n')
    repo, sha = commit({"tools/ios/Probe.m": probe,
                        "tools/ios/BubblePopMemory.h": '#import "BubblePopInner.h"\n',
                        "tools/ios/BubblePopInner.h": "// inner\n"})
    env, work, rc, out, err = host(repo, sha)
    host_tree = os.path.join(work, "host-tree")
    lines = out.splitlines()
    want = ["git -C %s cat-file blob %s:tools/ios/%s > %s" % (repo, sha, n, os.path.join(host_tree, "tools/ios", n))
            for n in ("BubblePopMemory.h", "BubblePopInner.h")]
    check("host headers: the imports of Probe.m, inside #ifdef and transitive, are in the host tree",
          rc == 0 and all(w in lines for w in want), out + err)
    check("host headers: an angle-bracket import is ignored",
          "UIKit" not in out and "NoSuchSystem" not in out, out)
    rc, out, err = run(["--print-commands", "app", "--sha", sha, "--page-sha256", psha], env)
    copies = [l for l in out.splitlines() if l.startswith("# if ") and "differs from" in l]
    check("host headers: the app step copies both headers",
          rc == 0 and all(any(("/" + n + " differs") in l for l in copies) for n in
                          ("BubblePopMemory.h", "BubblePopInner.h")), out + err)

    repo, sha = commit({"tools/ios/Probe.m": '#import "BubblePopMissing.h"\n'})
    env, work, rc, out, err = host(repo, sha)
    check("host headers: a quoted import that is not in the commit stops the host step",
          rc != 0 and "BubblePopMissing.h" in out and "tools/ios/Probe.m" in out, out + err)

    repo, sha = commit({"tools/ios/signing/BubblePopView.xcconfig":
                        "A = b\nGCC_PREPROCESSOR_DEFINITIONS = $(inherited) BUBBLEPOP_VIEW_PROBE FOO=1\n"})
    env, work, rc, out, err = host(repo, sha)
    clang = [l for l in out.splitlines() if "clang -fsyntax-only" in l]
    check("host defines: the clang commands have the defines of the xcconfig, before -isysroot",
          rc == 0 and len(clang) == 2 and all("-DBUBBLEPOP_VIEW_PROBE -DFOO=1 -isysroot" in l for l in clang),
          out + err)

    repo, sha = commit({})
    env, work, rc, out, err = host(repo, sha)
    clang = [l for l in out.splitlines() if "clang -fsyntax-only" in l]
    check("host defines: no xcconfig in the commit gives no -D and a note",
          rc == 0 and clang and all(" -D" not in l for l in clang)
          and "no GCC_PREPROCESSOR_DEFINITIONS in the xcconfig of the commit" in out, out + err)

    for word in ("$(OTHER)", "A;rm"):
        repo, sha = commit({"tools/ios/signing/BubblePopView.xcconfig":
                            "GCC_PREPROCESSOR_DEFINITIONS = $(inherited) GOOD %s\n" % word})
        env, work, rc, out, err = host(repo, sha)
        check("host defines: the word %s stops the host step and is named" % word,
              rc != 0 and word in out, out + err)


def test_print_modes(root):
    work = os.path.join(root, "pwork")
    sha, psha = "a" * 40, "b" * 64
    base = {"BUBBLEPOP_PHONE_WORK": work, "BUBBLEPOP_PHONE_TREE": REPO_ROOT}
    dev = dict(base, BUBBLEPOP_DEVICE=DEVICE)
    host = os.path.join(work, "host-tree")
    devwork = os.path.join(work, "iphoneos")
    bd = os.path.join(REPO_ROOT, "tools/ios/build-device.sh")

    rc, out, err = run(["--print-commands", "app", "--sha", sha, "--page-sha256", psha], base)
    lines = out.splitlines()
    exp = [
        "cd %s && env BUBBLEPOP_FIRST_PAGE=%s BUBBLEPOP_SOURCE_COMMIT=%s BUBBLEPOP_VIEW_HOST_MANIFEST=%s "
        "BUBBLEPOP_WORK=%s CARGO_TARGET_DIR=%s %s --sdk iphoneos inputs app"
        % (REPO_ROOT, os.path.join(host, "tools/ios/pages/foafnaut-ident-sound-noconv.html"), sha,
           os.path.join(host, "tools/ios/view-host/Cargo.toml"), devwork, os.path.join(work, "cargo-target"), bd),
        "%s %s" % (os.path.join(REPO_ROOT, "tools/ios/signing/prepare-inputs.sh"), os.path.join(devwork, "inputs")),
        "xcodebuild -project %s -scheme BubblePopView -configuration Release -destination generic/platform=iOS "
        "-derivedDataPath %s -allowProvisioningUpdates BUBBLEPOP_INPUTS=%s FOAFNAUT_SOURCE_COMMIT=%s build"
        % (os.path.join(REPO_ROOT, "tools/ios/signing/BubblePopView.xcodeproj"), os.path.join(devwork, "derived"),
           os.path.join(devwork, "inputs"), sha),
    ]
    missing = [w for w in exp if w not in lines]
    check("app --print-commands: build-device.sh inputs app, prepare-inputs.sh, xcodebuild",
          rc == 0 and not missing, (missing, out, err))
    check("app --print-commands: the view host of the host tree goes to prepare-inputs",
          "# view host: %s" % os.path.join(host, "tools/ios/view-host/Cargo.toml") in out, out)

    rc, out, err = run(["--print-commands", "engine"], base)
    check("engine --print-commands: build-device.sh runtime engine",
          rc == 0 and ("cd %s && env BUBBLEPOP_WORK=%s %s --sdk iphoneos --jobs 6 runtime engine" % (REPO_ROOT, devwork, bd))
          in out.splitlines(), out + err)

    rc, out, err = run(["--print-commands", "install"], dev)
    lines = out.splitlines()
    ok = rc == 0 and any(l.startswith("ditto %s " % os.path.join(devwork, "derived/Build/Products/Release-iphoneos/BubblePopView.app"))
                         for l in lines) \
        and any(l.startswith("xcrun devicectl device install app --device '<id>' ") or
                l.startswith("xcrun devicectl device install app --device <id> ") for l in lines)
    check("install --print-commands: ditto to a kept copy, devicectl install of that copy", ok, out + err)
    check("install --print-commands: no uninstall", "uninstall" not in out)
    check("install --print-commands: the device id is masked", DEVICE not in out and "<id>" in out, out)
    rc, out, err = run(["--print-commands", "install"], base)
    check("install refuses when BUBBLEPOP_DEVICE is unset", rc != 0 and "BUBBLEPOP_DEVICE is not set" in out, out)

    rc, out, err = run(["--print-commands", "run", "first", "45", "--", "-BubblePopLayers", "1"], dev)
    console = os.path.join(work, "out", "console-first.txt")
    exp = ("xcrun devicectl device process launch --console --terminate-existing --device <id> "
           "org.factoidal.foafnaut.ios-view-probe -- -BubblePopStartPage bundled -BubblePopLayers 1 > %s 2>&1" % console)
    check("run --print-commands: lock state, then the launch line", rc == 0 and
          any(l.startswith("xcrun devicectl device info lockState --device <id>") for l in out.splitlines())
          and any(l.startswith(exp) for l in out.splitlines()), out + err)
    check("run --print-commands: the reader of the console", "python3 %s %s" % (
        os.path.join(HERE, "perf/phone-records.py"), console) in out.splitlines(), out)
    check("run --print-commands: the device id is masked", DEVICE not in out, out)
    rc, out, err = run(["--print-commands", "run", "first", "45", "--", "-BubblePopStartPage", "newtab"], dev)
    check("run --print-commands: a start page in the arguments is not added again",
          "-BubblePopStartPage newtab > " in out and "bundled" not in out, out + err)
    # Issue 1553: `run --start` names the start page of a measured run.
    rc, out, err = run(["--print-commands", "run", "rexrun", "45", "--start", "rex", "--", "-BubblePopTrace", "1"], dev)
    check("run --start rex: the app opens the offline page (Particle Rex)",
          rc == 0 and "-- -BubblePopStartPage offline -BubblePopTrace 1 > " in out and "bundled" not in out, out + err)
    rc, out, err = run(["--print-commands", "run", "ntrun", "45", "--start", "newtab"], dev)
    check("run --start newtab", rc == 0 and "-- -BubblePopStartPage newtab > " in out, out + err)
    rc, out, err = run(["--print-commands", "run", "badrun", "45", "--start", "moon"], dev)
    check("run --start with an unknown page is refused", rc != 0 and "use one of" in out + err, out + err)
    rc, out, err = run(["--print-commands", "run", "first", "45", "--window"], dev)
    check("run --window prints pull-window.sh", "%s first %s" % (os.path.join(HERE, "perf/pull-window.sh"),
                                                                 os.path.join(work, "out")) in out, out)
    rc, out, err = run(["--print-commands", "run", "first", "45"], base)
    check("run refuses when BUBBLEPOP_DEVICE is unset", rc != 0 and "BUBBLEPOP_DEVICE is not set" in out, out)
    rc, out, err = run(["run", "first", "45"], dict(base, BUBBLEPOP_PHONE_WORK=os.path.join(root, "nodev")))
    check("run refuses when BUBBLEPOP_DEVICE is unset (real mode)", rc != 0 and "BUBBLEPOP_DEVICE is not set" in out, out)
    for step in ("source", "review x", "apply %s" % sha, "lockstate", "wait-for f x 5"):
        rc, out, err = run(["--print-commands"] + step.split(), dev)
        check("%s --print-commands ends with its marker" % step.split()[0],
              out.rstrip().splitlines()[-1].startswith("PHONE_%s_DONE rc=" % step.split()[0].upper().replace("-", "_")),
              out + err)
    check("--print-commands writes no file under the work directory",
          not os.path.exists(os.path.join(work, "out")) and not os.path.exists(os.path.join(work, "state")),
          os.listdir(work) if os.path.exists(work) else [])


def test_real_device_steps(root):
    bindir = fake_xcrun(os.path.join(root, "bin"))
    work = os.path.join(root, "rwork")
    env = {"BUBBLEPOP_PHONE_WORK": work, "BUBBLEPOP_DEVICE": DEVICE, "FAKE_RUN_SECONDS": "30"}
    rc, out, err = run(["lockstate"], env, bindir)
    check("lockstate (fake devicectl): unlocked, id masked",
          rc == 0 and "LOCK_STATE unlocked" in out and DEVICE not in out and "passcodeRequired: false" in out, out + err)
    rc, out, err = run(["lockstate"], dict(env, FAKE_LOCKED="1"), bindir)
    check("lockstate: locked gives exit 3", rc == 3 and "LOCK_STATE locked" in out, out + err)
    rc, out, err = run(["run", "locked", "5"], dict(env, FAKE_LOCKED="1"), bindir)
    check("run refuses a locked phone", rc == 3 and "locked" in out
          and not os.path.exists(os.path.join(work, "out", "console-locked.txt")), out + err)

    rc, out, err = run(["run", "r1", "2", "--", "-BubblePopLayers", "1"], env, bindir)
    console = os.path.join(work, "out", "console-r1.txt")
    check("run: exit 124 of the time limit is the normal end", rc == 0 and "exit=124 (normal end)" in out, out + err)
    check("run: count of bubblepopFrames records", "bubblepopFrames=3" in out, out)
    check("run: error lines printed, id masked", "render failed once on <id>" in out and DEVICE not in out, out)
    logs = [os.path.join(work, "out", "logs", n) for n in os.listdir(os.path.join(work, "out", "logs"))
            if n.startswith("run-")]
    check("run: the log file has the id masked", logs and all(DEVICE not in open(l).read() for l in logs), logs)
    check("run: console file saved", os.path.isfile(console) and "bubblepopFrames" in open(console).read())
    check("run: phone-records.py ran on the console", "phone-records.py" in out, out)
    rc, out, err = run(["run", "r1", "2"], env, bindir)
    check("run refuses a name whose console file exists", rc != 0 and "exists" in out, out)

    lst = os.path.join(root, "runs.txt")
    with open(lst, "w") as f:
        f.write("# two runs\nrA 1 -BubblePopRenderScale 2\n\nrB 1\n")
    rc, out, err = run(["runs", lst], env, bindir)
    check("runs: two runs in order", rc == 0 and out.find("run rA exit=") < out.find("run rB exit=")
          and out.find("run rA exit=") >= 0, out + err)

    log = os.path.join(root, "w.log")
    with open(log, "w") as f:
        f.write("one\nPHONE_ENGINE_DONE rc=0\n")
    rc, out, err = run(["wait-for", log, r"PHONE_ENGINE_DONE rc=\d+", "5", "--interval", "0.1"], env)
    check("wait-for finds the marker", rc == 0 and "found: PHONE_ENGINE_DONE rc=0" in out, out + err)
    rc, out, err = run(["wait-for", log, "NEVER", "1", "--interval", "0.2"], env)
    check("wait-for ends with exit 1 after its time", rc == 1 and "not found" in out, out + err)


def test_env_file(root):
    rc, out, err = run(["--print-commands", "engine"], {"BUBBLEPOP_PHONE_ENV": os.path.join(REPO_ROOT, "README.md")})
    check("an environment file inside the repository is refused", rc != 0 and "outside the repository" in err, err)
    envf = os.path.join(root, "phone.env")
    with open(envf, "w") as f:
        f.write("# local\nexport BUBBLEPOP_JOBS=3\nBUBBLEPOP_PHONE_TREE='%s'\n" % REPO_ROOT)
    rc, out, err = run(["--print-commands", "engine"], {"BUBBLEPOP_PHONE_ENV": envf,
                                                        "BUBBLEPOP_PHONE_WORK": os.path.join(root, "e")})
    check("an environment file outside the repository is read", rc == 0 and "--jobs 3" in out, out + err)
    rc, out, err = run(["--print-commands", "engine"], {"BUBBLEPOP_PHONE_ENV": envf, "BUBBLEPOP_JOBS": "5",
                                                        "BUBBLEPOP_PHONE_WORK": os.path.join(root, "e")})
    check("the environment wins over the file", rc == 0 and "--jobs 5" in out, out + err)
    with open(envf, "w") as f:
        f.write("PATH=/x\n")
    rc, out, err = run(["--print-commands", "engine"], {"BUBBLEPOP_PHONE_ENV": envf})
    check("the environment file sets only BUBBLEPOP_* and CARGO_TARGET_DIR", rc != 0 and "only BUBBLEPOP_" in err, err)
    # BUBBLEPOP_SIGNING_XCCONFIG reaches xcodebuild as XCODE_XCCONFIG_FILE (2026-12-07: an app
    # step without it failed with "requires a development team").
    lib = load_lib()
    cfg = lib.Config({"BUBBLEPOP_PHONE_WORK": os.path.join(root, "e"),
                      "BUBBLEPOP_SIGNING_XCCONFIG": "/x/signing.xcconfig"})
    check("the signing file is given to xcodebuild",
          cfg.child_env().get("XCODE_XCCONFIG_FILE") == "/x/signing.xcconfig")
    cfg = lib.Config({"BUBBLEPOP_PHONE_WORK": os.path.join(root, "e"), "XCODE_XCCONFIG_FILE": "/y",
                      "BUBBLEPOP_SIGNING_XCCONFIG": "/x/signing.xcconfig"})
    os.environ["XCODE_XCCONFIG_FILE"] = "/y"
    try:
        check("XCODE_XCCONFIG_FILE of the environment wins", cfg.child_env()["XCODE_XCCONFIG_FILE"] == "/y")
    finally:
        del os.environ["XCODE_XCCONFIG_FILE"]


FAKE_BWR = '''#!/usr/bin/env bash
set -euo pipefail
LAB=$(cd "$(dirname "$0")" && pwd)
echo build
for module in A B; do
  lean -R "$LAB" -o "$BUILD/olean/$module.olean" -c "$BUILD/ir/$module.c" "$LAB/$module.lean"
done
for check in WebRenderTests WebRenderFontRequestsTests; do
  lean -R "$LAB" "$LAB/$check.lean"
done
lean -R "$LAB" "$LAB/WebRenderCurveTests.lean"
lean -R "$LAB" "$LAB/IncrementalProofs.lean"
lean -R "$LAB" -c "$BUILD/ir/WebRenderCLI.c" "$LAB/WebRenderCLI.lean"
echo done-building
'''


def test_strip(lib, root):
    text, removed = lib.strip_test_lines(FAKE_BWR, "/lab dir")
    check("source: test lines removed (loop of 3 lines and 2 single lines)", removed == 5, removed)
    check("source: the loop and the single test lines are gone",
          "WebRenderTests" not in text and "WebRenderCurveTests" not in text and "IncrementalProofs" not in text, text)
    check("source: module compiles, the CLI line and other lines stay",
          '-c "$BUILD/ir/$module.c"' in text and "WebRenderCLI.c" in text and "echo done-building" in text
          and "for module in A B; do" in text and text.count("done") == 2, text)
    check("source: LAB names the lab directory", "LAB='/lab dir'" in text, text)
    try:
        lib.strip_test_lines(FAKE_BWR.replace("for check in WebRenderTests", "for c in Other"), "/l")
        check("source: a script without the test loop is refused", False)
    except lib.Fail:
        check("source: a script without the test loop is refused", True)
    sw = FAKE_BWR.replace("echo build\n", "LAB_TESTS=${LAB_TESTS:-1}\necho build\n")
    text, removed = lib.strip_test_lines(sw, "/lab dir")
    check("source: a script with the LAB_TESTS switch keeps its lines, only LAB replaced",
          removed == 0 and text == sw.replace('LAB=$(cd "$(dirname "$0")" && pwd)', "LAB='/lab dir'"), text)
    real = os.path.join(REPO_ROOT, "labs/demos/foafnaut/build-web-render.sh")
    real_text = open(real).read()
    text, removed = lib.strip_test_lines(real_text, "/lab")
    has_switch = lib.LAB_TESTS_LINE in real_text.split("\n")
    check("source: the build-web-render.sh of this checkout is accepted (%d lines removed, switch %s)"
          % (removed, has_switch),
          (removed == 0 and has_switch and "\nLAB=/lab\n" in text and '$(dirname "$0")' not in text)
          or (removed > 5 and "WebRenderTests" not in text and "WebRenderCLI.c" in text))
    src = open(os.path.join(os.path.dirname(os.path.abspath(lib.__file__)), "phone_lib.py")).read()
    check("source: the source step runs the build with LAB_TESTS=0", "LAB_SKIP=1 LAB_TESTS=0" in src)
    p = os.path.join(root, "copy.sh")
    with open(p, "w") as f:
        f.write(text)
    r = subprocess.run(["bash", "-n", p], capture_output=True, text=True)
    check("source: the copy is valid bash (bash -n)", r.returncode == 0, r.stderr)


def test_host_fixed_covers_frame_test(lib):
    """The host step runs test_frame_record.py from the host tree: every tools/ios file that test
    reads must be staged. Cost of the gap: phone run of 8dd60bea, 2026-12-06, 3 failures in the
    host tree (perf/phone-records.py missing) while the full checkout passed 94 of 94."""
    import re
    text = open(os.path.join(HERE, "test_frame_record.py"), encoding="utf-8").read()
    wanted = set()
    for m in re.finditer(r'os\.path\.join\(([^()]*(?:\([^()]*\)[^()]*)*)\)', text):
        parts = re.findall(r'"([^"]+)"', m.group(1))
        if parts and parts[-1].endswith((".py", ".m", ".h")):
            rel = "/".join(parts)
            if os.path.isfile(os.path.join(HERE, rel)):
                wanted.add("tools/ios/" + rel)
    missing = sorted(w for w in wanted if w not in lib.HOST_FIXED and not w.endswith(".m") and not w.endswith(".h"))
    check("host: every tools/ios script that test_frame_record.py runs is in HOST_FIXED", not missing, missing)


def main():
    lib = load_lib()
    with tempfile.TemporaryDirectory() as root:
        ra = os.path.join(root, "ra")
        os.makedirs(ra)
        repo, c1, c2, _work = test_review_apply(ra, lib)
        test_host(repo, c1, c2, os.path.join(root, "hostwork"), REPO_ROOT)
        test_host_headers(root)
        test_host_portable_crates(root)
        test_print_modes(root)
        test_real_device_steps(root)
        test_env_file(root)
        test_strip(lib, root)
        test_host_fixed_covers_frame_test(lib)
    passed = sum(RESULTS)
    failed = len(RESULTS) - passed
    print("%d pass, %d fail (out of %d)" % (passed, failed, len(RESULTS)))
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
