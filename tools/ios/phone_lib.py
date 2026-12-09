#!/usr/bin/env python3
"""The iPhone build-and-run routine of the Foafnaut test app (BubblePopView), in one script.

Run it through tools/ios/phone.sh. Subcommands, in the order of a routine:

  review BRANCH          fetch BRANCH in REPO, print its full commit id, save the full raw diff
                         against REPO's HEAD, print its counts and the diff of the agent-instruction
                         and git-control paths in full. A PERSON READS THIS before `apply`.
  apply SHA              write the files of SHA (formal/lean4, labs/demos/foafnaut, tools) into TREE.
  host                   write the host files of SHA into HOST_TREE, check the page, compile checks.
                         Cheap: run it BEFORE `source` (long), so that a file list, page hash or
                         compile check error stops the chain before the Lean build.
  source                 Lean source build of the engine in TREE (build-web-render.sh, no tests).
  engine                 build-device.sh runtime engine (device archives).
  app                    build-device.sh inputs app (Xcode build of the app).
  build                  host, engine, app.
  install                install a kept copy of the app on the phone.
  lockstate              read the lock state of the phone (read only).
  run NAME SECONDS       one run of the app with its console saved; `runs FILE` for a list.
  wait-for FILE PATTERN SECONDS
                         wait for a marker line in a log.

Every subcommand takes --print-commands (print the commands, run no build, write nothing; the
`host` subcommand still reads the commit with git to list its files), writes its log to
OUT/logs/, and prints `PHONE_<STEP>_DONE rc=N` as its last line.

The device id is read from BUBBLEPOP_DEVICE at run time and is printed as <id>.
The script never runs git checkout, merge, pull, rebase or worktree, never deletes the app
from the phone (that removes developer trust: skills/foafnaut-ios, trap 1) and never reads
the keychain. Variables: tools/ios/signing/README.md, section "Phone build routine".
Status 2026-12-03: tested on Linux only (tools/ios/test_phone.py); not yet run on a Mac.
"""
import argparse
import datetime
import difflib
import fnmatch
import hashlib
import json
import os
import re
import shlex
import shutil
import signal
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
REPO_OF_SCRIPT = os.path.dirname(os.path.dirname(HERE))
BUNDLE_ID_DEFAULT = "org.factoidal.foafnaut.ios-view-probe"
PAGE_DEFAULT = "tools/ios/pages/foafnaut-ident-sound-noconv.html"
DEPLOYMENT = "18.0"
# A restart of the Mac deletes this directory. Set BUBBLEPOP_PHONE_WORK to keep the outputs.
DEFAULT_WORK = "/private/tmp/bubblepop-phone"
APPLY_PATHS = ["formal/lean4", "labs/demos/foafnaut", "tools"]
# Files that `apply` never writes: they instruct agents or control git.
APPLY_SKIP = [".claude*", "*/.claude*", "*CLAUDE.md", "*AGENTS.md", "*.gitmodules",
              "*.gitattributes", "*.mcp.json"]
# Pathspecs of the review's second diff (agent-instruction and git-control paths, and names a
# disk can open as one of them under another spelling). Used exactly as given.
REVIEW_NAMES = [".claude", ".claude/**", ".claude-plugin", ".claude-plugin/**", ".mcpb-cache",
                ".mcpb-cache/**", ".mcp.json", ".claude.json", ".lsp.json", ".worktreeinclude",
                "CLAUDE.md", "CLAUDE.local.md", "AGENTS.md", ".gitmodules", ".gitattributes",
                ".lfsconfig", "*~[0-9]*", "*~[0-9]*/**", "*:*", "*:*/**", "*[. ]", "*[. ]/**",
                "*ı*", "*ı*/**", "*ſ*", "*ſ*/**"]
REVIEW_PATHSPECS = [":(top,glob,icase)**/" + n for n in REVIEW_NAMES]
# Host files that every host build needs; more are derived from the commit (see host_files).
HOST_FIXED = ["tools/ios/BubblePopView.m", "tools/ios/BubblePopView.h", "tools/ios/Probe.m",
              "tools/ios/signing/Info.plist", "tools/ios/frame-record.py",
              "tools/ios/test_frame_record.py", "tools/ios/perf/phone-records.py"]
HOST_CRATE = "tools/ios/view-host"
# Files of HOST_TREE that the app step copies into the Xcode project's sources in TREE: these,
# and every header that the Objective-C files import (project_sources derives them from the commit).
PROJECT_SOURCES = ["tools/ios/BubblePopView.m", "tools/ios/BubblePopView.h", "tools/ios/Probe.m",
                   "tools/ios/signing/Info.plist"]
XCCONFIG = "tools/ios/signing/BubblePopView.xcconfig"
HOST_TREE_MARK = ".phone-host-tree"
RUN_ERROR_RE = re.compile(r"rror|Locked|denied|refused|failed")
SHA_RE = re.compile(r"[0-9a-f]{40}")
NAME_RE = re.compile(r"[A-Za-z0-9._-]+")
ENV_KEYS_RE = re.compile(r"(BUBBLEPOP_[A-Z0-9_]+|CARGO_TARGET_DIR)")


class Fail(Exception):
    def __init__(self, msg, rc=2):
        Exception.__init__(self, msg)
        self.rc = rc


def fmt(cmd):
    out = []
    for w in cmd:
        if w.startswith("$(") and w.endswith(")"):
            out.append('"%s"' % w)
        else:
            out.append(shlex.quote(w))
    return " ".join(out)


def now_stamp():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ")


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def inside(path, root):
    path, root = os.path.realpath(path), os.path.realpath(root)
    return path == root or path.startswith(root + os.sep)


# --- configuration -------------------------------------------------------------------------
def read_env_file(path):
    """KEY=VALUE lines (optional `export `, optional quotes). Only BUBBLEPOP_* and CARGO_TARGET_DIR."""
    values = {}
    for n, line in enumerate(open(path, encoding="utf-8"), 1):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("export "):
            line = line[len("export "):].strip()
        if "=" not in line:
            raise Fail("%s line %d: not KEY=VALUE" % (path, n))
        key, value = line.split("=", 1)
        key = key.strip()
        if not ENV_KEYS_RE.fullmatch(key):
            raise Fail("%s line %d: only BUBBLEPOP_* and CARGO_TARGET_DIR are read, not %s" % (path, n, key))
        words = shlex.split(value) if value.strip() else [""]
        if len(words) != 1:
            raise Fail("%s line %d: the value is more than one word" % (path, n))
        values[key] = words[0]
    return values


class Config:
    def __init__(self, environ):
        env = dict(environ)
        envfile = env.get("BUBBLEPOP_PHONE_ENV")
        self.envfile = None
        if envfile:
            if not os.path.isfile(envfile):
                raise Fail("BUBBLEPOP_PHONE_ENV names %s, which is not a file" % envfile)
            if inside(envfile, REPO_OF_SCRIPT):
                raise Fail("BUBBLEPOP_PHONE_ENV must be outside the repository (%s is inside it)" % envfile)
            for k, v in read_env_file(envfile).items():
                env.setdefault(k, v)   # the environment wins over the file
            self.envfile = envfile
        self.env = env
        g = lambda k, d: os.path.abspath(env.get(k) or d)
        self.work = g("BUBBLEPOP_PHONE_WORK", DEFAULT_WORK)
        self.repo = g("BUBBLEPOP_PHONE_REPO", os.path.join(self.work, "repo"))
        self.tree = g("BUBBLEPOP_PHONE_TREE", os.path.join(self.work, "tree"))
        self.out = g("BUBBLEPOP_PHONE_OUT", os.path.join(self.work, "out"))
        self.host_tree = g("BUBBLEPOP_PHONE_HOST_TREE", os.path.join(self.work, "host-tree"))
        self.state = os.path.join(self.work, "state")
        # Device build output (build_device_lib.py): lib/*.a, inputs/, derived/.
        self.dev_work = g("BUBBLEPOP_WORK", os.path.join(self.work, "iphoneos"))
        self.cargo_target = g("CARGO_TARGET_DIR", os.path.join(self.work, "cargo-target"))
        self.jobs = env.get("BUBBLEPOP_JOBS") or "6"
        self.bundle = env.get("BUBBLEPOP_BUNDLE_ID") or BUNDLE_ID_DEFAULT
        self.lock = env.get("BUBBLEPOP_LEAN_LOCK") or ""
        self.device = env.get("BUBBLEPOP_DEVICE") or ""

    @property
    def inputs(self):
        return os.path.join(self.dev_work, "inputs")

    @property
    def derived(self):
        return os.path.join(self.dev_work, "derived")

    def app_path(self):
        return os.path.join(self.derived, "Build", "Products", "Release-iphoneos", "BubblePopView.app")

    def build_device(self):
        return os.path.join(self.tree, "tools", "ios", "build-device.sh")

    def need_device(self):
        if not self.device:
            raise Fail("BUBBLEPOP_DEVICE is not set. Set it to the identifier of the phone "
                       "(xcrun devicectl list devices); it is never written in a file of the repository.")
        return self.device

    def child_env(self, extra=None):
        e = dict(os.environ)
        for k, v in self.env.items():
            if ENV_KEYS_RE.fullmatch(k):
                e[k] = v
        e["BUBBLEPOP_WORK"] = self.dev_work
        e["CARGO_TARGET_DIR"] = self.cargo_target
        # The signing team file (one line `DEVELOPMENT_TEAM = <team>`, outside the repository):
        # xcodebuild reads it through XCODE_XCCONFIG_FILE. Without it the app step fails with
        # "Signing ... requires a development team" (2026-12-07; trap 6 of skills/foafnaut-ios).
        signing = self.env.get("BUBBLEPOP_SIGNING_XCCONFIG")
        if signing and "XCODE_XCCONFIG_FILE" not in e:
            e["XCODE_XCCONFIG_FILE"] = signing
        e.update(extra or {})
        return e


# --- output: stdout and a log, with the device id masked ------------------------------------
class Out:
    def __init__(self, cfg, step, print_only):
        self.cfg = cfg
        self.print_only = print_only
        self.step = step
        self.log = None
        self.log_path = None
        if not print_only:
            d = os.path.join(cfg.out, "logs")
            os.makedirs(d, exist_ok=True)
            self.log_path = os.path.join(d, "%s-%s.log" % (step, now_stamp()))
            self.log = open(self.log_path, "w", encoding="utf-8")

    def mask(self, text):
        dev = self.cfg.device
        if dev:
            text = re.sub(re.escape(dev), "<id>", text)
        return text

    def say(self, text=""):
        text = self.mask(text)
        print(text, flush=True)
        if self.log:
            self.log.write(text + "\n")
            self.log.flush()

    def logonly(self, text):
        if self.log:
            self.log.write(self.mask(text) + "\n")

    def close(self):
        if self.log:
            self.log.close()


def env_words(extra):
    return ["%s=%s" % (k, v) for k, v in sorted(extra.items())]


def show(o, cmd, cwd=None, extra=None, redirect=None):
    """Print one command as a shell line."""
    line = fmt((["env"] + env_words(extra) if extra else []) + cmd)
    if cwd:
        line = "cd %s && %s" % (shlex.quote(cwd), line)
    if redirect:
        line += " " + redirect
    o.say(line if o.print_only else "+ " + line)


def run_tool(o, cmd, cwd=None, extra=None, summary=None, limit=40, env=None):
    """Run a command; its whole output goes to the log, matching lines also to stdout."""
    show(o, cmd, cwd, extra)
    if o.print_only:
        return 0
    child = env if env is not None else o.cfg.child_env(extra)
    try:
        p = subprocess.Popen(cmd, cwd=cwd, env=child, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True, errors="replace")
    except OSError as e:
        o.say("cannot start %s: %s" % (cmd[0], e))
        return 127
    shown = 0
    for line in p.stdout:
        line = line.rstrip("\n")
        o.logonly(line)
        if summary is not None and summary.search(line):
            if shown < limit:
                print(o.mask(line[:260]), flush=True)
            shown += 1
    rc = p.wait()
    if summary is not None and shown > limit:
        o.say("(%d more matching lines in the log)" % (shown - limit))
    return rc


def git_out(cfg, args, binary=False):
    r = subprocess.run(["git", "-C", cfg.repo] + args, capture_output=True)
    if r.returncode:
        raise Fail("git %s failed: %s" % (" ".join(args), r.stderr.decode("utf-8", "replace").strip()))
    return r.stdout if binary else r.stdout.decode("utf-8", "replace")


def need_sha(text):
    if not SHA_RE.fullmatch(text or ""):
        raise Fail("%r is not a full 40-character commit id; a branch or tag name is refused "
                   "(take the id that `review` printed)" % text)
    return text


def commit_exists(cfg, sha):
    r = subprocess.run(["git", "-C", cfg.repo, "cat-file", "-e", sha + "^{commit}"], capture_output=True)
    return r.returncode == 0


def blob(cfg, sha, path):
    """Bytes of path at sha, or None when the commit has no such file."""
    r = subprocess.run(["git", "-C", cfg.repo, "cat-file", "blob", "%s:%s" % (sha, path)], capture_output=True)
    return r.stdout if r.returncode == 0 else None


def tree_mode(cfg, sha, path):
    out = git_out(cfg, ["ls-tree", "-z", sha, "--", path])
    for rec in out.split("\0"):
        if rec and "\t" in rec:
            meta, name = rec.split("\t", 1)
            if name == path:
                return meta.split()[0]
    return None


def read_state(cfg, name):
    try:
        return json.load(open(os.path.join(cfg.state, name)))
    except (OSError, ValueError):
        return None


def write_state(cfg, name, data):
    os.makedirs(cfg.state, exist_ok=True)
    tmp = os.path.join(cfg.state, name + ".tmp")
    with open(tmp, "w") as f:
        json.dump(data, f, indent=2, sort_keys=True)
    os.replace(tmp, os.path.join(cfg.state, name))


# --- review ----------------------------------------------------------------------------------
def cmd_review(o, cfg, a):
    branch = a.branch
    if branch.startswith("-") or subprocess.run(["git", "check-ref-format", "--branch", branch],
                                                capture_output=True).returncode:
        raise Fail("%r is not a branch name" % branch)
    fetch = ["git", "-C", cfg.repo, "fetch", "--no-tags", "origin", branch]
    revp = ["git", "-C", cfg.repo, "rev-parse", "refs/remotes/origin/" + branch]
    full = ["git", "-C", cfg.repo, "-c", "core.quotePath=true", "-c", "diff.relative=false", "diff",
            "--raw", "--ignore-submodules=none", "HEAD", "SHA"]
    names = ["env", "GIT_LITERAL_PATHSPECS=0"] + full + ["--"] + REVIEW_PATHSPECS
    if o.print_only:
        for c in (fetch, revp):
            show(o, c)
        show(o, full, redirect="> %s" % shlex.quote(os.path.join(cfg.out, "review", "SHA.diff")))
        show(o, names)
        o.say("# SHA is the id that rev-parse prints. A person reads both diffs before `apply SHA`.")
        return 0
    rc = run_tool(o, fetch, summary=re.compile(r"."))
    if rc:
        raise Fail("git fetch failed (exit %d)" % rc, rc)
    sha = git_out(cfg, ["rev-parse", "refs/remotes/origin/" + branch]).strip()
    need_sha(sha)
    head = git_out(cfg, ["rev-parse", "HEAD"]).strip()
    full[-1] = sha
    names = ["env", "GIT_LITERAL_PATHSPECS=0"] + full + ["--"] + REVIEW_PATHSPECS
    raw = git_out(cfg, full[3:])
    d = os.path.join(cfg.out, "review")
    os.makedirs(d, exist_ok=True)
    diff_path = os.path.join(d, sha + ".diff")
    with open(diff_path, "w", encoding="utf-8") as f:
        f.write(raw)
    lines = [l for l in raw.splitlines() if l.startswith(":")]
    subm = [l for l in lines if " 160000 " in " " + l.split("\t", 1)[0] + " "]
    quoted = [l for l in lines if any(p.startswith('"') for p in l.split("\t")[1:])]
    o.say("REVIEW branch=%s sha=%s head=%s" % (branch, sha, head))
    o.say("full diff (git diff --raw HEAD %s): %s" % (sha, diff_path))
    o.say("paths=%d mode-160000 lines=%d quoted names=%d" % (len(lines), len(subm), len(quoted)))
    for l in subm:
        o.say("SUBMODULE " + l)
    for l in quoted:
        o.say("QUOTED " + l)
    show(o, names)
    r = subprocess.run(names, capture_output=True, text=True, errors="replace")
    if r.returncode:
        raise Fail("the instruction-path diff failed: %s" % r.stderr.strip())
    o.say("--- agent-instruction and git-control paths (%d lines) ---" % len(r.stdout.splitlines()))
    for l in r.stdout.splitlines():
        o.say(l)
    o.say("--- end ---")
    with open(os.path.join(d, sha + ".review.json"), "w") as f:
        json.dump({"branch": branch, "sha": sha, "head": head, "paths": len(lines),
                   "submoduleLines": len(subm), "quotedNames": len(quoted),
                   "date": now_stamp()}, f, indent=2)
    o.say("A person reads this output and %s before: phone.sh apply %s" % (diff_path, sha))
    return 0


# --- apply -----------------------------------------------------------------------------------
def skipped(path):
    return any(fnmatch.fnmatchcase(path, p) for p in APPLY_SKIP) or \
        any(part.startswith(".claude") for part in path.split("/"))


def changed_lines(old, new):
    a = old.decode("utf-8", "replace").splitlines()
    b = new.decode("utf-8", "replace").splitlines()
    return sum(1 for l in difflib.unified_diff(a, b, lineterm="", n=0)
               if (l.startswith("+") or l.startswith("-")) and not l.startswith(("+++", "---")))


def safe_rel(path):
    parts = path.split("/")
    if path.startswith("/") or any(p in ("", ".", "..") for p in parts):
        raise Fail("unsafe path in the commit: %r" % path)
    return path


def write_file(dest, data, executable):
    os.makedirs(os.path.dirname(dest), exist_ok=True)
    tmp = dest + ".phone-tmp"
    with open(tmp, "wb") as f:
        f.write(data)
    os.chmod(tmp, 0o755 if executable else 0o644)
    os.replace(tmp, dest)


def cmd_apply(o, cfg, a):
    sha = need_sha(a.sha)
    base = a.base
    if not base and not o.print_only:
        st = read_state(cfg, "tree-base.json")
        base = st and st.get("base")
        if not base:
            raise Fail("no base is recorded for %s: give --base SHA (the commit that TREE holds)" % cfg.tree)
    if base:
        need_sha(base)
    ns = ["git", "-C", cfg.repo, "-c", "diff.relative=false", "diff", "--name-status", "-z", "--no-renames", base or "BASE", sha,
          "--"] + APPLY_PATHS
    if o.print_only:
        show(o, ns)
        o.say("# for each path: skip agent-instruction files (%s); a path deleted in %s stays in TREE;"
              % (" ".join(APPLY_SKIP), sha[:12]))
        o.say("# git -C %s cat-file blob %s:PATH, written to %s/PATH unless TREE's file differs from "
              "BASE's (held; --force-local replaces it and keeps a backup)" % (cfg.repo, sha, cfg.tree))
        return 0
    if not os.path.exists(os.path.join(cfg.out, "review", sha + ".diff")):
        raise Fail("no review of %s in %s/review: run `phone.sh review BRANCH` and read it first" % (sha, cfg.out))
    for c in (sha, base):
        if not commit_exists(cfg, c):
            raise Fail("%s is not a commit in %s" % (c, cfg.repo))
    if not os.path.isdir(cfg.tree):
        raise Fail("TREE %s is not a directory" % cfg.tree)
    show(o, ns)
    raw = git_out(cfg, ns[3:])
    fields = raw.split("\0")
    if fields and fields[-1] == "":
        fields.pop()
    counts = dict(written=0, same=0, held=0, skipped=0, deleted=0, forced=0)
    backup_root = os.path.join(cfg.out, "apply-backup", "%s-%s" % (sha[:12], now_stamp()))
    for i in range(0, len(fields) - 1, 2):
        status, path = fields[i], safe_rel(fields[i + 1])
        if skipped(path):
            o.say("SKIP %s" % path)
            counts["skipped"] += 1
            continue
        if status.startswith("D"):
            o.say("DELETED in commit, left in TREE: %s" % path)
            counts["deleted"] += 1
            continue
        mode = tree_mode(cfg, sha, path)
        if mode not in ("100644", "100755"):
            o.say("SKIP %s (mode %s)" % (path, mode))
            counts["skipped"] += 1
            continue
        new = blob(cfg, sha, path)
        dest = os.path.join(cfg.tree, path)
        if os.path.islink(dest) or (os.path.exists(dest) and not os.path.isfile(dest)):
            o.say("HELD %s (not a plain file in TREE)" % path)
            counts["held"] += 1
            continue
        exe = mode == "100755"
        if not os.path.exists(dest):
            write_file(dest, new, exe)
            counts["written"] += 1
            continue
        cur = open(dest, "rb").read()
        if cur == new:
            counts["same"] += 1
            want = 0o755 if exe else 0o644
            if os.stat(dest).st_mode & 0o777 != want:
                os.chmod(dest, want)
            continue
        old = blob(cfg, base, path)
        if old is not None and cur == old:
            write_file(dest, new, exe)
            counts["written"] += 1
            continue
        n = changed_lines(cur, new)
        if a.force_local:
            bk = os.path.join(backup_root, path)
            os.makedirs(os.path.dirname(bk), exist_ok=True)
            shutil.copy2(dest, bk)
            write_file(dest, new, exe)
            o.say("FORCED %s (%d lines differed; backup %s)" % (path, n, bk))
            counts["written"] += 1
            counts["forced"] += 1
        else:
            o.say("HELD %s (local change: %d lines differ from %s)" % (path, n, sha[:12]))
            counts["held"] += 1
    write_state(cfg, "tree-base.json", {"base": sha, "previous": base, "date": now_stamp(),
                                        "held": counts["held"]})
    o.say("written=%d same=%d held=%d skipped=%d deleted=%d forced=%d" % (
        counts["written"], counts["same"], counts["held"], counts["skipped"], counts["deleted"], counts["forced"]))
    if counts["held"]:
        o.say("held files keep their local change; `apply %s --base %s --force-local` replaces them "
              "and keeps a backup" % (sha, base))
    return 0


# --- source ----------------------------------------------------------------------------------
LAB_LINE = 'LAB=$(cd "$(dirname "$0")" && pwd)'
LAB_TESTS_LINE = 'LAB_TESTS=${LAB_TESTS:-1}'
TEST_LINE_RE = re.compile(r'lean -R "\$LAB" "\$LAB/[A-Za-z0-9_]+\.lean"')


def strip_test_lines(text, lab_dir):
    """Copy of build-web-render.sh without its test lines. Returns (text, removed line count).

    Removes the loop that starts with `for check in WebRenderTests` up to its `done`, and every
    line that is exactly `lean -R "$LAB" "$LAB/NAME.lean"`. The LAB line is replaced by the
    lab directory, so that the copy can live outside the lab.
    build-web-render.sh got the switch LAB_TESTS (LAB_TESTS=0 runs no test step; issue 1390,
    2026-12-03). A script with the switch is copied with only the LAB line replaced (removed
    count 0), and cmd_source runs it with LAB_TESTS=0. The line removal stays for an older script.
    """
    if LAB_TESTS_LINE in text.split("\n"):
        lines, out, lab_lines = text.split("\n"), [], 0
        for line in lines:
            if line.strip() == LAB_LINE:
                out.append(line.replace(LAB_LINE, "LAB=" + shlex.quote(lab_dir)))
                lab_lines += 1
            else:
                out.append(line)
        if lab_lines != 1:
            raise Fail("build-web-render.sh: the line %s was found %d times, not once" % (LAB_LINE, lab_lines))
        return "\n".join(out), 0
    lines = text.split("\n")
    out, removed, in_loop, lab_lines, loops = [], 0, False, 0, 0
    for line in lines:
        s = line.strip()
        if in_loop:
            removed += 1
            if s == "done":
                in_loop = False
            continue
        if s.startswith("for check in WebRenderTests"):
            in_loop, loops = True, loops + 1
            removed += 1
            continue
        if TEST_LINE_RE.fullmatch(s):
            removed += 1
            continue
        if s == LAB_LINE:
            out.append(line.replace(LAB_LINE, "LAB=" + shlex.quote(lab_dir)))
            lab_lines += 1
            continue
        out.append(line)
    if in_loop:
        raise Fail("build-web-render.sh: the test loop has no `done` line")
    if lab_lines != 1:
        raise Fail("build-web-render.sh: the line %s was found %d times, not once" % (LAB_LINE, lab_lines))
    if loops != 1 or removed == 0:
        raise Fail("build-web-render.sh: the test loop `for check in WebRenderTests` was not found; "
                   "update strip_test_lines in tools/ios/phone_lib.py")
    return "\n".join(out), removed


def cmd_source(o, cfg, a):
    lab = os.path.join(cfg.tree, "labs", "demos", "foafnaut")
    src = os.path.join(lab, "build-web-render.sh")
    copy = os.path.join(cfg.state, "build-web-render-notests.sh")
    lockdir = os.path.join(lab, ".build", "web-render", "lock")
    if os.path.isfile(src):
        text, removed = strip_test_lines(open(src, encoding="utf-8").read(), lab)
        o.say("test steps skipped with LAB_TESTS=0" if removed == 0 else "test lines removed: %d" % removed)
    elif not o.print_only:
        raise Fail("%s not found: run apply first" % src)
    else:
        text = None
        o.say("# copy of %s without its test lines (not found now)" % src)
    o.say(("# " if o.print_only else "") + "write %s" % copy)
    if not o.print_only:
        os.makedirs(cfg.state, exist_ok=True)
        with open(copy, "w", encoding="utf-8") as f:
            f.write(text)
        os.chmod(copy, 0o755)
    # The stale lock is removed under the machine's Lean lock, so a running build keeps its lock.
    script = 'set -e; if [ -d "$1" ]; then echo "remove stale lock $1"; rmdir "$1"; fi; exec env LAB_SKIP=1 LAB_TESTS=0 "$2" --source-only'
    inner = ["bash", "-c", script, "_", lockdir, copy]
    if cfg.lock:
        cmd, cwd = [cfg.lock, lab] + inner, None
    else:
        cmd, cwd = inner, lab
        o.say("# BUBBLEPOP_LEAN_LOCK is not set: the build runs without the machine's Lean lock")
    rc = run_tool(o, cmd, cwd=cwd, summary=re.compile(
        r"error|remove stale lock|LAB_SKIP:|already running|Need at least|refused|LEAN WebBuild"))
    o.say("LEAN_SOURCE_DONE rc=%d" % rc)
    return rc


# --- host ------------------------------------------------------------------------------------
PATH_MOD_RE = re.compile(r'#\[path\s*=\s*"([^"]+)"\]\s*(?:pub(?:\([^)]*\))?\s+)?mod\s+(\w+)\s*;')
MOD_RE = re.compile(r'^\s*(?:pub(?:\([^)]*\))?\s+)?mod\s+(\w+)\s*;', re.M)
INCLUDE_RE = re.compile(r'include(?:_str|_bytes)?!\(\s*"([^"]+)"\s*\)')
CARGO_PATH_RE = re.compile(r'\bpath\s*=\s*"([^"]+)"')


def norm(base_dir, rel):
    p = os.path.normpath(os.path.join(base_dir, rel)).replace(os.sep, "/")
    if p.startswith("../") or p == ".." or p.startswith("/"):
        raise Fail("a path in the commit leaves the repository: %s from %s" % (rel, base_dir))
    return p


def strip_comments(text):
    return "\n".join(l for l in text.split("\n") if not l.lstrip().startswith("//"))


OBJC_IMPORT_RE = re.compile(r'^\s*#\s*(?:import|include)\s+"([^"]+)"', re.M)
DEFINE_WORD_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(=[A-Za-z0-9_.]+)?")


def objc_imports(cfg, sha, all_paths, seeds):
    """(Objective-C files imported with quotes from seeds, transitively; missing; notes).
    Every line counts, whatever #ifdef guards it. <...> imports are system headers: ignored."""
    found, missing, notes, scanned = [], [], [], set()
    queue = [f for f in seeds if f.endswith((".m", ".h"))]
    while queue:
        f = queue.pop(0)
        if f in scanned:
            continue
        scanned.add(f)
        data = blob(cfg, sha, f)
        if data is None:
            continue
        d = os.path.dirname(f)
        for name in OBJC_IMPORT_RE.findall(data.decode("utf-8", "replace")):
            t = norm(d, name)
            if t not in all_paths:
                alt = norm("tools/ios", name)   # the compile check has -I tools/ios
                if alt in all_paths:
                    t = alt
                else:
                    missing.append("%s (#import in %s)" % (t, f))
                    continue
            notes.append("#import %s from %s" % (t, f))
            if t not in found:
                found.append(t)
            queue.append(t)
    return found, missing, notes


def project_sources(cfg, sha):
    """Files that the app step copies into TREE: PROJECT_SOURCES and the headers of the commit
    under tools/ios. The host step and the app step both call this, so they cannot disagree."""
    all_paths = set(p for p in git_out(cfg, ["ls-tree", "-r", "-z", "--name-only", sha]).split("\0") if p)
    found, missing, _notes = objc_imports(cfg, sha, all_paths, HOST_FIXED)
    if missing:
        raise Fail("the commit %s does not have these imported headers:\n  %s" % (sha, "\n  ".join(missing)))
    out = list(PROJECT_SOURCES)
    for p in found:
        if p.startswith("tools/ios/") and p not in out:
            out.append(p)
    return out


def app_defines(cfg, sha, notes):
    """-D options of the app build: GCC_PREPROCESSOR_DEFINITIONS of the xcconfig at sha."""
    data = blob(cfg, sha, XCCONFIG)
    line = None
    if data is not None:
        for l in data.decode("utf-8", "replace").splitlines():
            m = re.match(r"\s*GCC_PREPROCESSOR_DEFINITIONS\s*=(.*)$", l)
            if m:
                line = m.group(1)
    if line is None:
        notes.append("no GCC_PREPROCESSOR_DEFINITIONS in the xcconfig of the commit: "
                     "the compile check has no defines")
        return []
    out = []
    for w in line.split():
        if w == "$(inherited)":
            continue
        if not DEFINE_WORD_RE.fullmatch(w):
            raise Fail("GCC_PREPROCESSOR_DEFINITIONS in %s has a word that the routine does not accept: %s"
                       % (XCCONFIG, w))
        out.append("-D" + w)
    return out


def host_files(cfg, sha, page):
    """(required files, optional files, notes) of the host build at sha."""
    all_paths = set(p for p in git_out(cfg, ["ls-tree", "-r", "-z", "--name-only", sha]).split("\0") if p)
    required, optional, notes, missing = [], [], [], []

    def need(p, why):
        if p not in all_paths:
            missing.append("%s (%s)" % (p, why))
        elif p not in required:
            required.append(p)

    for p in HOST_FIXED:
        need(p, "host file")
    need(page, "page")
    crates, seen_crates, scanned = [HOST_CRATE], set(), set()
    rs_queue = []
    while crates:
        c = crates.pop(0)
        if c in seen_crates:
            continue
        seen_crates.add(c)
        for f in ("Cargo.toml", "Cargo.lock", "src/lib.rs"):
            need(c + "/" + f, "crate %s" % c)
        for p in sorted(all_paths):
            if p.startswith(c + "/"):
                need(p, "crate %s" % c)
                if p.endswith(".rs"):
                    rs_queue.append((p, os.path.basename(p) in ("lib.rs", "main.rs", "mod.rs")))
        toml = blob(cfg, sha, c + "/Cargo.toml")
        if toml is not None:
            for rel in CARGO_PATH_RE.findall(toml.decode("utf-8", "replace")):
                dep = norm(c, rel)
                notes.append("path dependency %s of %s" % (dep, c))
                crates.append(dep)
    while rs_queue:
        f, dir_owner = rs_queue.pop(0)
        if f in scanned:
            continue
        scanned.add(f)
        data = blob(cfg, sha, f)
        if data is None:
            continue
        text = strip_comments(data.decode("utf-8", "replace"))
        d = os.path.dirname(f)
        with_path = set()
        for rel, name in PATH_MOD_RE.findall(text):
            t = norm(d, rel)
            with_path.add(name)
            notes.append("#[path] %s from %s" % (t, f))
            need(t, "#[path] in %s" % f)
            rs_queue.append((t, True))
        for name in MOD_RE.findall(text):
            if name in with_path:
                continue
            mdir = d if dir_owner else os.path.join(d, os.path.splitext(os.path.basename(f))[0]).replace(os.sep, "/")
            cands = [norm(mdir, name + ".rs"), norm(mdir, name + "/mod.rs")]
            hit = [c for c in cands if c in all_paths]
            if not hit:
                missing.append("%s or %s (mod %s in %s)" % (cands[0], cands[1], name, f))
            else:
                need(hit[0], "mod in %s" % f)
                rs_queue.append((hit[0], hit[0].endswith("/mod.rs")))
        for rel in INCLUDE_RE.findall(text):
            t = norm(d, rel)
            if t in all_paths:
                if t not in required and t not in optional:
                    optional.append(t)
            else:
                notes.append("include of %s in %s is not in the commit (used by tests only?)" % (t, f))
    found, objc_missing, objc_notes = objc_imports(cfg, sha, all_paths, [f for f in HOST_FIXED])
    missing.extend(objc_missing)
    notes.extend(objc_notes)
    for t in found:
        need(t, "#import")
    if missing:
        raise Fail("the commit %s does not have these host files:\n  %s" % (sha, "\n  ".join(missing)))
    return required, optional, notes


def clang_check(cfg, sdk_word, path, defines=()):
    return ["xcrun", "--sdk", "iphoneos", "clang", "-fsyntax-only", "-fobjc-arc", "-Wall", "-Wextra",
            "-target", "arm64-apple-ios" + DEPLOYMENT] + list(defines) + ["-isysroot", sdk_word,
            "-I", os.path.join(cfg.host_tree, "tools", "ios"), path]


def cargo_cmd(cfg):
    return ["cargo", "build", "--release", "--locked", "--target", "aarch64-apple-ios",
            "--manifest-path", os.path.join(cfg.host_tree, HOST_CRATE, "Cargo.toml")]


def cmd_host(o, cfg, a):
    sha = need_sha(a.sha)
    page = safe_rel(a.page)
    want = (a.page_sha256 or "").lower()
    if not re.fullmatch(r"[0-9a-f]{64}", want):
        raise Fail("--page-sha256 must be the 64-character sha256 of the page at %s" % sha)
    if not commit_exists(cfg, sha):
        raise Fail("%s is not a commit in %s (run review first)" % (sha, cfg.repo))
    required, optional, notes = host_files(cfg, sha, page)
    defines = app_defines(cfg, sha, notes)
    for n in notes:
        o.say("# " + n)
    got = sha256_bytes(blob(cfg, sha, page))
    if got != want:
        raise Fail("page %s at %s has sha256 %s, not the expected %s: stop" % (page, sha[:12], got, want), 3)
    o.say("page %s sha256 %s (as expected)" % (page, got))
    files = required + optional
    if o.print_only:
        for p in files:
            o.say(fmt(["git", "-C", cfg.repo, "cat-file", "blob", "%s:%s" % (sha, p)]) + " > " +
                  shlex.quote(os.path.join(cfg.host_tree, p)))
    else:
        ht = cfg.host_tree
        if os.path.exists(ht):
            if not os.path.isdir(ht) or (os.listdir(ht) and not os.path.exists(os.path.join(ht, HOST_TREE_MARK))):
                raise Fail("HOST_TREE %s exists and was not made by this script (no %s): refused"
                           % (ht, HOST_TREE_MARK))
            shutil.rmtree(ht)
        os.makedirs(ht)
        open(os.path.join(ht, HOST_TREE_MARK), "w").write(sha + "\n")
        for p in files:
            exe = tree_mode(cfg, sha, p) == "100755"
            write_file(os.path.join(ht, safe_rel(p)), blob(cfg, sha, p), exe)
        o.say("host tree %s: %d files of %s" % (ht, len(files), sha))
    if not o.print_only:
        write_state(cfg, "host.json", {"sha": sha, "page": page, "pageSha256": got, "rc": None})
    sdk = "$(xcrun --sdk iphoneos --show-sdk-path)"
    if not o.print_only:
        r = subprocess.run(["xcrun", "--sdk", "iphoneos", "--show-sdk-path"], capture_output=True, text=True)
        if r.returncode:
            raise Fail("xcrun --sdk iphoneos --show-sdk-path failed: %s" % r.stderr.strip())
        sdk = r.stdout.strip()
    rc = 0
    for name in ("BubblePopView.m", "Probe.m"):
        rc = run_tool(o, clang_check(cfg, sdk, os.path.join(cfg.host_tree, "tools", "ios", name), defines),
                      summary=re.compile(r"error|warning"))
        if rc:
            o.say("clang -fsyntax-only %s failed (exit %d)" % (name, rc))
            break
    if rc == 0:
        rc = run_tool(o, ["python3", os.path.join(cfg.host_tree, "tools", "ios", "test_frame_record.py")],
                      summary=re.compile(r"FAIL|pass, .* fail"))
    if rc == 0:
        rc = run_tool(o, cargo_cmd(cfg), extra={"CARGO_TARGET_DIR": cfg.cargo_target},
                      summary=re.compile(r"^error|^warning: unused|Finished|could not compile"))
    if not o.print_only:
        write_state(cfg, "host.json", {"sha": sha, "page": page, "pageSha256": got, "rc": rc,
                                       "date": now_stamp()})
    return rc


# --- engine and app --------------------------------------------------------------------------
ENGINE_SUMMARY = re.compile(r"^(runtime|core|time|engine): \d+ to compile|^FAIL |^archive |^build-device:|"
                            r"engine sources:|quick-check|fast path")


def cmd_engine(o, cfg, a):
    cmd = [cfg.build_device(), "--sdk", "iphoneos", "--jobs", str(cfg.jobs), "runtime", "engine"]
    return run_tool(o, cmd, cwd=cfg.tree, extra={"BUBBLEPOP_WORK": cfg.dev_work}, summary=ENGINE_SUMMARY)


APP_SUMMARY = re.compile(r"error:|Undefined|duplicate symbol|BUILD SUCCEEDED|BUILD FAILED|^build-device:|"
                         r"prepare-inputs.sh failed|wrote .*build-info.json")


def host_state(cfg, a, print_only):
    st = read_state(cfg, "host.json") or {}
    sha = a.sha or st.get("sha")
    page = a.page if a.page_given else (st.get("page") or a.page)
    want = a.page_sha256 or st.get("pageSha256")
    if print_only:
        return sha or "SHA", page, want or "PAGE_SHA256"
    if st.get("rc") != 0 or not sha or st.get("sha") != sha:
        raise Fail("the host step did not finish for %s: run `phone.sh host` first" % (sha or "this commit"))
    if want != st.get("pageSha256"):
        raise Fail("--page-sha256 differs from the page that the host step checked")
    return sha, page, want


def cmd_app(o, cfg, a):
    sha, page, want = host_state(cfg, a, o.print_only)
    # The Xcode project takes ../BubblePopView.m and ../Probe.m (tools/ios of TREE). The files of
    # the commit are copied there when TREE holds another version (a held local change).
    bdir = os.path.join(cfg.out, "app-backup", now_stamp())
    if o.print_only and not commit_exists(cfg, sha):
        sources = list(PROJECT_SOURCES)   # a placeholder commit: no headers to derive
    else:
        sources = project_sources(cfg, sha)
    for p in sources:
        src, dst = os.path.join(cfg.host_tree, p), os.path.join(cfg.tree, p)
        if o.print_only:
            o.say("# if %s differs from %s: copy it there (backup of the old file under %s/app-backup)"
                  % (dst, src, cfg.out))
            continue
        if os.path.exists(dst) and open(dst, "rb").read() == open(src, "rb").read():
            continue
        if os.path.exists(dst):
            os.makedirs(os.path.dirname(os.path.join(bdir, p)), exist_ok=True)
            shutil.copy2(dst, os.path.join(bdir, p))
            o.say("project source %s replaced by the commit's file (backup %s)" % (p, os.path.join(bdir, p)))
        else:
            o.say("project source %s written from the commit" % p)
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        shutil.copy2(src, dst)
    extra = {"BUBBLEPOP_WORK": cfg.dev_work,
             "BUBBLEPOP_FIRST_PAGE": os.path.join(cfg.host_tree, page),
             "BUBBLEPOP_VIEW_HOST_MANIFEST": os.path.join(cfg.host_tree, HOST_CRATE, "Cargo.toml"),
             "BUBBLEPOP_SOURCE_COMMIT": sha,
             "CARGO_TARGET_DIR": cfg.cargo_target}
    cmd = [cfg.build_device(), "--sdk", "iphoneos", "inputs", "app"]
    if o.print_only:
        show(o, cmd, cwd=cfg.tree, extra=extra)
        r = subprocess.run(cmd[:1] + ["--print-commands"] + cmd[1:], cwd=cfg.tree,
                           env=cfg.child_env(extra), capture_output=True, text=True)
        for line in (r.stdout + r.stderr).splitlines():
            o.say(line)
        o.say("# then: sha256 of FirstPage.html in %s, compared with %s" % (cfg.app_path(), want))
        return r.returncode
    write_state(cfg, "app.json", {"sha": sha, "rc": None})
    rc = run_tool(o, cmd, cwd=cfg.tree, extra=extra, summary=APP_SUMMARY)
    app = cfg.app_path()
    if rc == 0:
        fp = os.path.join(app, "FirstPage.html")
        if not os.path.isfile(fp):
            o.say("no FirstPage.html in %s" % app)
            rc = 4
        else:
            got = sha256_file(fp)
            o.say("FirstPage.html in the app: sha256 %s (%s)" % (got, "as expected" if got == want else
                                                                "NOT the expected %s" % want))
            if got != want:
                rc = 4
    write_state(cfg, "app.json", {"sha": sha, "rc": rc, "app": app, "pageSha256": want, "date": now_stamp()})
    o.say("app: %s" % app)
    return rc


# --- install, lock state, runs ---------------------------------------------------------------
def cmd_install(o, cfg, a):
    cfg.need_device()
    st = read_state(cfg, "app.json") or {}
    app = st.get("app") or cfg.app_path()
    keep = os.path.join(cfg.out, "apps", "BubblePopView-%s-%s.app" % ((st.get("sha") or "SHA")[:12], now_stamp()))
    if not o.print_only:
        if st.get("rc") != 0 or not os.path.isdir(app):
            raise Fail("the app step did not finish (state %s): run `phone.sh app` first" % st.get("rc"))
    else:
        o.say("# a real run refuses when the app step did not finish")
    o.say("# install only: this script never removes the app from the phone")
    if o.print_only:
        show(o, ["ditto", app, keep])
    else:
        os.makedirs(os.path.dirname(keep), exist_ok=True)
        rc = run_tool(o, ["ditto", app, keep], summary=re.compile("."))
        if rc:
            return rc
    cmd = [cfg.build_device(), "--sdk", "iphoneos", "install"]
    extra = {"BUBBLEPOP_APP": keep, "BUBBLEPOP_WORK": cfg.dev_work}
    if o.print_only:
        show(o, cmd, cwd=cfg.tree, extra=extra)
        r = subprocess.run(cmd[:1] + ["--print-commands"] + cmd[1:], cwd=cfg.tree,
                           env=cfg.child_env(extra), capture_output=True, text=True)
        for line in (r.stdout + r.stderr).splitlines():
            o.say(line)
        return r.returncode
    rc = run_tool(o, cmd, cwd=cfg.tree, extra=extra, summary=re.compile(r"rror|nstalled|App installed|bundleID|Locked|failed"))
    o.say("installed copy: %s" % keep)
    return rc


def find_key(obj, key):
    if isinstance(obj, dict):
        if key in obj:
            return obj[key]
        for v in obj.values():
            r = find_key(v, key)
            if r is not None:
                return r
    elif isinstance(obj, list):
        for v in obj:
            r = find_key(v, key)
            if r is not None:
                return r
    return None


def lock_state(o, cfg):
    """'locked', 'unlocked' or 'unknown'. Reads passcodeRequired (true is read as locked).

    Not yet checked on a phone (2026-12-03): the JSON shape of devicectl is assumed.
    """
    dev = cfg.need_device()
    jpath = os.path.join(cfg.out, "logs", "lockstate-%s.json" % now_stamp())
    cmd = ["xcrun", "devicectl", "device", "info", "lockState", "--device", dev, "--json-output", jpath]
    if o.print_only:
        show(o, cmd)
        return "unknown"
    show(o, cmd)
    r = subprocess.run(cmd, capture_output=True, text=True, errors="replace", env=cfg.child_env())
    text = r.stdout + r.stderr
    for line in text.splitlines():
        o.logonly(line)
        if re.search(r"(?i)lock|passcode", line):
            o.say("  " + line.strip()[:260])
    if r.returncode:
        o.say("devicectl lockState failed (exit %d)" % r.returncode)
        return "unknown"
    value = None
    try:
        value = find_key(json.load(open(jpath)), "passcodeRequired")
    except (OSError, ValueError):
        pass
    if value is None:
        m = re.search(r"(?i)passcodeRequired\W+(true|false|yes|no)", text)
        if m:
            value = m.group(1).lower() in ("true", "yes")
    if value is None:
        return "unknown"
    return "locked" if value else "unlocked"


def cmd_lockstate(o, cfg, a):
    s = lock_state(o, cfg)
    o.say("LOCK_STATE %s" % s)
    return 3 if s == "locked" else 0


def terminate(p, grace=10):
    p.send_signal(signal.SIGTERM)
    try:
        p.wait(grace)
    except subprocess.TimeoutExpired:
        p.kill()
        p.wait()


# `run --start PAGE`: the start page of a measured run (issue 1553): the bundled ident page, the
# new tab page, or Particle Rex (the engine's offline page, opened after the first frame).
START_PAGES = {"bundled": "bundled", "newtab": "newtab", "rex": "offline"}


def one_run(o, cfg, name, seconds, args, window, start_page=None):
    if not NAME_RE.fullmatch(name):
        raise Fail("run name %r: use letters, digits, dot, dash and underscore" % name)
    if seconds <= 0:
        raise Fail("SECONDS must be more than 0")
    dev = cfg.need_device()
    console = os.path.join(cfg.out, "console-%s.txt" % name)
    if not o.print_only and os.path.exists(console):
        raise Fail("%s exists: choose another run name" % console)
    s = lock_state(o, cfg)
    if s == "locked":
        raise Fail("the phone is locked: ask the owner to unlock it, then run again", 3)
    if s == "unknown" and not o.print_only:
        o.say("warning: lock state unknown; a launch on a locked phone fails with reason Locked")
    # The app starts on the new tab page (owner, 2026-12-08: "Also we need a start page"); a measured
    # run starts on the bundled ident page unless its arguments name a start page.
    if start_page is not None:
        if start_page not in START_PAGES:
            raise Fail("--start %s: use one of %s" % (start_page, ", ".join(sorted(START_PAGES))))
        if "-BubblePopStartPage" in args:
            raise Fail("--start and -BubblePopStartPage: give one of the two")
        start = ["-BubblePopStartPage", START_PAGES[start_page]]
    else:
        start = [] if "-BubblePopStartPage" in args else ["-BubblePopStartPage", "bundled"]
    # "--" ends devicectl's own options: without it devicectl reads "-BubblePopStartPage" as its
    # short options and stops with "Missing value for '-t <seconds>'" (2026-12-08, run of 77862f8dd8).
    cmd = ["xcrun", "devicectl", "device", "process", "launch", "--console", "--terminate-existing",
           "--device", dev, cfg.bundle, "--"] + start + list(args)
    o.say("run %s: the app restarts on the phone (--terminate-existing) and runs %d s" % (name, seconds))
    show(o, cmd, redirect="> %s 2>&1   # stopped after %d s; exit 124 is the normal end" % (shlex.quote(console), seconds))
    pull = [os.path.join(HERE, "perf", "pull-window.sh"), name, cfg.out]
    reader = ["python3", os.path.join(HERE, "perf", "phone-records.py"), console]
    if o.print_only:
        if window:
            show(o, pull)
        show(o, reader)
        return 0
    os.makedirs(cfg.out, exist_ok=True)
    with open(console, "w") as f:
        p = subprocess.Popen(cmd, stdout=f, stderr=subprocess.STDOUT, env=cfg.child_env())
        try:
            rc = p.wait(seconds)
        except subprocess.TimeoutExpired:
            terminate(p)
            rc = 124
    data = open(console, encoding="utf-8", errors="replace").read().splitlines()
    frames = sum(1 for l in data if '"bubblepopFrames"' in l)
    errs = [l for l in data if RUN_ERROR_RE.search(l)]
    o.say("run %s exit=%d%s console=%s bubblepopFrames=%d" % (
        name, rc, " (normal end)" if rc == 124 else "", console, frames))
    for l in errs[:6]:
        o.say("  " + l[:260])
    if len(errs) > 6:
        o.say("  (%d more lines with an error word in the console file)" % (len(errs) - 6))
    if window:
        wrc = run_tool(o, pull, summary=re.compile("."))
        if wrc:
            o.say("pull-window failed (exit %d)" % wrc)
    rrc = run_tool(o, reader, summary=re.compile("."), limit=200)
    if rrc:
        o.say("phone-records.py failed (exit %d)" % rrc)
    return 0 if rc in (0, 124) else rc


def cmd_run(o, cfg, a):
    return one_run(o, cfg, a.name, a.seconds, a.args, a.window, a.start)


def parse_run_list(path):
    runs = []
    for n, line in enumerate(open(path, encoding="utf-8"), 1):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        w = shlex.split(line)
        if len(w) < 2 or not w[1].isdigit():
            raise Fail("%s line %d: NAME SECONDS [--window] [ARGS...]" % (path, n))
        rest, window, start = w[2:], False, None
        while rest and rest[0] in ("--window", "--start"):
            if rest[0] == "--window":
                window, rest = True, rest[1:]
            elif len(rest) > 1:
                start, rest = rest[1], rest[2:]
            else:
                raise Fail("%s line %d: --start needs a page" % (path, n))
        runs.append((w[0], int(w[1]), rest, window, start))
    if not runs:
        raise Fail("%s has no run" % path)
    return runs


def cmd_runs(o, cfg, a):
    cfg.need_device()
    runs = parse_run_list(a.file)
    names = [r[0] for r in runs]
    if len(set(names)) != len(names):
        raise Fail("a run name is used twice in %s" % a.file)
    o.say("%d runs: %s" % (len(runs), " ".join(names)))
    for name, sec, args, window, start in runs:
        rc = one_run(o, cfg, name, sec, args, window or a.window, start)
        if rc:
            o.say("run %s ended with exit %d: the list stops" % (name, rc))
            return rc
    return 0


def cmd_wait_for(o, cfg, a):
    pat = re.compile(a.pattern)
    if o.print_only:
        o.say("# wait until %s has a line that matches %s, at most %d s (every %g s)"
              % (a.file, a.pattern, a.seconds, a.interval))
        return 0
    end = time.monotonic() + a.seconds
    while True:
        if os.path.isfile(a.file):
            for line in open(a.file, encoding="utf-8", errors="replace"):
                if pat.search(line):
                    o.say("found: " + line.rstrip("\n")[:260])
                    return 0
        if time.monotonic() >= end:
            o.say("not found in %d s: %s in %s" % (a.seconds, a.pattern, a.file))
            return 1
        time.sleep(min(a.interval, max(0.05, end - time.monotonic())))


def cmd_build(o, cfg, a):
    for name, fn in (("host", cmd_host), ("engine", cmd_engine), ("app", cmd_app)):
        o.say("# build: %s" % name)
        rc = fn(o, cfg, a)
        if rc:
            o.say("build stopped at %s (exit %d)" % (name, rc))
            return rc
    return 0


# --- command line ----------------------------------------------------------------------------
def parser():
    # The option is accepted before and after the subcommand. SUPPRESS keeps a subcommand's
    # default from overwriting a value given before it.
    common = argparse.ArgumentParser(add_help=False)
    common.add_argument("--print-commands", action="store_true", default=argparse.SUPPRESS,
                        help="print the commands; run no build and write nothing")
    p = argparse.ArgumentParser(prog="phone.sh")
    p.add_argument("--print-commands", action="store_true", default=False,
                   help="print the commands; run no build and write nothing")
    sub = p.add_subparsers(dest="step", required=True)
    s = sub.add_parser("review", parents=[common]); s.add_argument("branch")
    s = sub.add_parser("apply", parents=[common]); s.add_argument("sha")
    s.add_argument("--base"); s.add_argument("--force-local", action="store_true")
    sub.add_parser("source", parents=[common])

    def host_args(s, required):
        s.add_argument("--sha", required=required)
        s.add_argument("--page-sha256", required=required)
        s.add_argument("--page", default=None)
    for name in ("host", "build"):
        host_args(sub.add_parser(name, parents=[common]), True)
    sub.add_parser("engine", parents=[common])
    host_args(sub.add_parser("app", parents=[common]), False)
    sub.add_parser("install", parents=[common])
    sub.add_parser("lockstate", parents=[common])
    s = sub.add_parser("run", parents=[common]); s.add_argument("name"); s.add_argument("seconds", type=int)
    s.add_argument("--window", action="store_true")
    s.add_argument("--start", default=None, help="start page: " + ", ".join(sorted(START_PAGES)))
    s.add_argument("args", nargs=argparse.REMAINDER)
    s = sub.add_parser("runs", parents=[common]); s.add_argument("file"); s.add_argument("--window", action="store_true")
    s = sub.add_parser("wait-for", parents=[common]); s.add_argument("file"); s.add_argument("pattern")
    s.add_argument("seconds", type=int); s.add_argument("--interval", type=float, default=5.0)
    return p


TABLE = {"review": cmd_review, "apply": cmd_apply, "source": cmd_source, "host": cmd_host,
         "engine": cmd_engine, "app": cmd_app, "build": cmd_build, "install": cmd_install,
         "lockstate": cmd_lockstate, "run": cmd_run, "runs": cmd_runs, "wait-for": cmd_wait_for}


def main(argv):
    a = parser().parse_args(argv)
    if a.step == "run":
        while a.args and a.args[0] in ("--window", "--start"):
            if a.args[0] == "--window":
                a.window, a.args = True, a.args[1:]
            elif len(a.args) > 1:
                a.start, a.args = a.args[1], a.args[2:]
            else:
                print("phone: --start needs a page", file=sys.stderr)
                return 2
        if a.args and a.args[0] == "--":
            a.args = a.args[1:]
    if hasattr(a, "page"):
        a.page_given = a.page is not None
        if a.page is None:
            a.page = PAGE_DEFAULT
    marker = "PHONE_%s_DONE" % a.step.upper().replace("-", "_")
    try:
        cfg = Config(os.environ)
    except Fail as e:
        print("phone: " + str(e), file=sys.stderr)
        print("%s rc=%d" % (marker, e.rc))
        return e.rc
    o = Out(cfg, a.step, a.print_commands)
    if o.log_path:
        o.say("log: %s" % o.log_path)
    if cfg.envfile:
        o.say("# environment file: %s" % cfg.envfile)
    try:
        rc = TABLE[a.step](o, cfg, a)
    except Fail as e:
        o.say("phone %s: %s" % (a.step, e))
        rc = e.rc
    except KeyboardInterrupt:
        o.say("phone %s: interrupted" % a.step)
        rc = 130
    if o.log_path:
        o.say("log: %s" % o.log_path)
    o.say("%s rc=%d" % (marker, rc))
    o.close()
    return rc


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
