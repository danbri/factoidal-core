#!/usr/bin/env python3
"""Exercise the exporter with a small donor and Lake command fixture."""

import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest

TOOLS = Path(__file__).resolve().parent
EXPORTER = "export-foafnaut-lake-cache.py"
PIN = "leanprover/lean4:v4.33.1"
LEAN = "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b, Release)"
TARGETS = ["bubblepop-realm", "L4Factoidal.RenderFixture"]
ARTIFACT = "1234567890abcdef.olean"
MAPPINGS = b'"2026-03-17"\n["0123456789abcdef","1234567890abcdef.olean"]\n'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


@unittest.skipUnless(platform.system() in {"Linux", "Darwin"}, "native build platform required")
class ExportTest(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        tools = self.root / "tools"
        tools.mkdir()
        for name in (EXPORTER, "lean-shared-cache.sh"):
            shutil.copy2(TOOLS / name, tools)
        self.project = self.root / "formal/lean4"
        self.project.mkdir(parents=True)
        (self.project / "lean-toolchain").write_text(PIN + "\n")
        subprocess.run(["git", "init", "-q"], cwd=self.root, check=True)
        subprocess.run([
            "git", "-c", "user.name=Fixture", "-c", "user.email=fixture@example.test",
            "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null",
            "commit", "-qm", "Fixture", "--allow-empty",
        ], cwd=self.root, check=True)
        self.commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=self.root, text=True).strip()
        self.build = self.root / "labs/demos/foafnaut/.build/web-render"
        engine_name = "libweb-render.so" if platform.system() == "Linux" else "libweb-render.dylib"
        self.engine = self.build / "engines" / engine_name
        self.engine.parent.mkdir(parents=True)
        self.engine.write_bytes(b"fixture engine")
        self.record = self.build / "engine-build.txt"
        self.record.write_text(f"commit={self.commit}\nbuiltAt=2026-12-06T13:00:00Z\ndirty=false\n")
        witness = self.build / "source-witness.json"
        witness.write_text(json.dumps({
            "format": "factoidal-web-render-source-witness-v1",
            "commit": self.commit,
            "engines": {self.engine.relative_to(self.root).as_posix(): digest(self.engine)},
        }))
        self.receipt_path = self.root / "build receipt.json"
        self.receipt = {
            "format": "foafnaut-lake-targets-v1",
            "mode": "--native",
            "coreSha": self.commit,
            "leanToolchain": PIN,
            "leanVersion": LEAN,
            "compilers": {"leanc": "fixture clang", "cc": "fixture C compiler", "haclCc": "fixture gcc"},
            "labTests": True,
            "buildRecordSha256": digest(self.record),
            "sourceWitnessSha256": digest(witness),
            "targets": TARGETS,
        }
        self.output = self.root / "cache export"
        self.trace = self.root / "lake trace"
        commands = self.root / "bin"
        commands.mkdir()
        self.env = {
            **os.environ,
            "PATH": f"{commands}{os.pathsep}{os.environ['PATH']}",
            "FACTOIDAL_LAKE_CACHE": str(self.root / "shared cache"),
            "FACTOIDAL_BUILDS_SHA": "a" * 40,
            "GITHUB_RUN_ID": "3483",
            "GITHUB_RUN_ATTEMPT": "2",
            "GITHUB_JOB": "native",
            "TEST_TRACE": str(self.trace),
            "TEST_PROJECT": str(self.project),
        }
        for name, version in (("lean", LEAN), ("leanc", "fixture clang")):
            script = commands / name
            script.write_text(f"#!/usr/bin/env python3\nimport sys\nassert sys.argv[1:] == ['--version']\nprint({version!r})\n")
            script.chmod(0o755)
        lake = commands / "lake"
        lake.write_text(f"""#!/usr/bin/env python3
import json
import os
from pathlib import Path
import sys

args = sys.argv[1:]
assert Path.cwd() == Path(os.environ["TEST_PROJECT"])
if args == ["--version"]:
    print("Lake version 5.0.0-src+819816b (Lean version 4.33.1)")
    sys.exit(0)
assert os.environ["LAKE_ARTIFACT_CACHE"] == "true"
assert os.environ["LAKE_RESTORE_ARTIFACTS"] == "true"
assert os.environ["LAKE_CACHE_DIR"] == os.environ["FACTOIDAL_LAKE_CACHE"]
with open(os.environ["TEST_TRACE"], "a") as trace:
    print(json.dumps(args), file=trace)
if args[:2] == ["--no-build", "build"] and args[-2] == "-o":
    Path(args[-1]).write_bytes({MAPPINGS!r})
    if os.getenv("TEST_COLD"):
        print("Some targets are out of date.")
        sys.exit(3)
elif args[:2] == ["cache", "stage"] and len(args) == 4:
    stage = Path(args[-1])
    stage.mkdir()
    (stage / "outputs.jsonl").write_bytes(Path(args[-2]).read_bytes())
    (stage / {ARTIFACT!r}).write_bytes(b"fixture artifact")
    if os.getenv("TEST_STAGE_FAIL"):
        print("failed to copy all outputs to the staging directory")
        sys.exit(1)
else:
    sys.exit("unexpected Lake command")
""")
        lake.chmod(0o755)

    def export(self, **env):
        self.receipt_path.write_text(json.dumps(self.receipt))
        return subprocess.run([
            sys.executable, str(self.root / "tools" / EXPORTER),
            "--targets-file", self.receipt_path.name, "--engine", str(self.engine.relative_to(self.root)),
            "--core-sha", self.commit, "--output-dir", self.output.name,
        ], cwd=self.root, env={**self.env, **env}, capture_output=True, text=True, check=False)

    def calls(self):
        return [json.loads(line) for line in self.trace.read_text().splitlines()]

    def assert_unpublished(self, result, message):
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertIn(message, result.stderr)
        self.assertFalse(self.output.exists())
        self.assertFalse((self.build / "lock").exists())
        self.assertEqual(list(self.root.glob(".cache export*")), [])

    def test_exact_targets_official_stage_archive_and_checksums(self):
        result = self.export()
        self.assertEqual(result.returncode, 0, result.stderr)
        build, stage = self.calls()
        self.assertEqual(build[:-1], ["--no-build", "build", *TARGETS, "-o"])
        self.assertEqual(stage[:3], ["cache", "stage", build[-1]])
        self.assertEqual(Path(stage[-1]).name, "stage")
        self.assertEqual(sorted(p.name for p in self.output.iterdir()), [
            "SHA256SUMS", "export.log", "lake-cache.tar.gz", "manifest.json",
        ])
        archive = self.output / "lake-cache.tar.gz"
        with tarfile.open(archive) as tar:
            self.assertEqual(tar.getnames(), ["stage", f"stage/{ARTIFACT}", "stage/outputs.jsonl"])
            self.assertEqual(tar.extractfile("stage/outputs.jsonl").read(), MAPPINGS)
            self.assertEqual(tar.extractfile(f"stage/{ARTIFACT}").read(), b"fixture artifact")
        manifest = json.loads((self.output / "manifest.json").read_text())
        self.assertEqual(manifest["coreSha"], self.commit)
        self.assertEqual(manifest["buildsSha"], "a" * 40)
        self.assertEqual(manifest["github"], {"runId": "3483", "runAttempt": "2", "job": "native"})
        self.assertEqual(manifest["targets"], TARGETS)
        self.assertEqual(manifest["targetsReceiptSha256"], digest(self.receipt_path))
        self.assertEqual(manifest["engine"]["sha256"], digest(self.engine))
        self.assertEqual(manifest["toolchain"]["haclCc"], "fixture gcc")
        self.assertEqual(manifest["stage"]["artifacts"], 1)
        self.assertEqual(manifest["stage"]["bytes"], len(MAPPINGS) + len(b"fixture artifact"))
        self.assertEqual(manifest["archive"]["bytes"], archive.stat().st_size)
        self.assertEqual(manifest["archive"]["sha256"], digest(archive))
        self.assertEqual((self.output / "SHA256SUMS").read_text().splitlines(), [
            f"{digest(self.output / name)}  {name}" for name in ("lake-cache.tar.gz", "manifest.json", "export.log")
        ])

    def test_cold_donor_cannot_compile_or_publish(self):
        self.assert_unpublished(self.export(TEST_COLD="1"), "Lake needs to compile")
        (build,) = self.calls()
        self.assertEqual(build[:2], ["--no-build", "build"])

    def test_partial_stage_cannot_publish(self):
        self.assert_unpublished(self.export(TEST_STAGE_FAIL="1"), "failed to copy all outputs")
        self.assertEqual(len(self.calls()), 2)

    def test_stale_or_malformed_receipt_rejected_before_build(self):
        self.record.write_text(self.record.read_text() + "changed=true\n")
        self.assert_unpublished(self.export(), "stale receipt")
        self.receipt["targets"] = ["--force"]
        self.assert_unpublished(self.export(), "malformed")
        self.assertFalse(self.trace.exists())

    def test_engine_and_toolchain_must_match_donor(self):
        self.engine.write_bytes(b"other engine")
        self.assert_unpublished(self.export(), "must match the native shared library")
        self.engine.write_bytes(b"fixture engine")
        self.receipt["leanVersion"] = "Lean (version 4.33.0)"
        self.assert_unpublished(self.export(), "must use " + PIN)
        self.assertFalse(self.trace.exists())

    def test_source_only_receipt_rejected(self):
        self.receipt["mode"] = "--source-only"
        self.assert_unpublished(self.export(), "expected a completed --native")
        self.assertFalse(self.trace.exists())

    def test_existing_destination_preserved(self):
        self.output.mkdir()
        marker = self.output / "previous"
        marker.write_text("keep me")
        result = self.export()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("output already exists", result.stderr)
        self.assertEqual(marker.read_text(), "keep me")
        self.assertFalse(self.trace.exists())


if __name__ == "__main__":
    unittest.main()
