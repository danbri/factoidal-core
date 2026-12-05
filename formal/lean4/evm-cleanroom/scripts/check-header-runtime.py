#!/usr/bin/env python3
"""Static native header runtime gate; no protocol decisions or proof search."""
import argparse
import importlib.util
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
CHECKER = ROOT / "scripts/check-witness-runtime.py"
TARGETS = {
    "evm-header-chain": ("HeaderChainCLI", ("HeaderChain_check",)),
    "evm-header-rlp": ("HeaderRLPCLI", ("HeaderRLP_hash", "HeaderRLP_checkPair")),
}
PREFIX = "lp_evm__cleanroom_EVMCleanroom_"


def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args], text=True).strip()


def foreign_crypto(libraries):
    return sorted(lib for lib in libraries
                  if re.match(r"lib(?:crypto|ssl|secp256k1|blst|kzg)", lib, re.I))


def missing_entries(entries, symbols):
    definitions = {name for name, kind in symbols if kind in ("T", "t")}
    return [entry for entry in entries if not any(
        entry + suffix in definitions for suffix in ("", "___redArg", "___rarg"))]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("claims", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--verify", action="store_true",
                        help="check that oracle used the previously inspected binary")
    args = parser.parse_args()
    spec = importlib.util.spec_from_file_location("runtime_audit", CHECKER)
    audit = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(audit)
    binary = ROOT / ".lake/build/bin" / args.target
    claims_bytes = args.claims.read_bytes()
    tree = git("rev-parse", "HEAD^{tree}")
    audit.require(json.loads(claims_bytes)["tree"] == tree, "wrong axiom source tree")
    identity = {
        "target": args.target,
        "sourceCommit": git("rev-parse", "HEAD"),
        "sourceTree": tree,
        "sourceAxiomReportSha256": audit.digest(claims_bytes),
        "checkerSha256": audit.digest(CHECKER.read_bytes()),
        "headerGateSha256": audit.digest(Path(__file__).read_bytes()),
        "sha256": audit.digest(binary.read_bytes()),
    }
    for file in (CHECKER, Path(__file__).resolve()):
        relative = file.relative_to(ROOT)
        audit.require(git("hash-object", str(relative)) ==
                      git("rev-parse", "HEAD:formal/lean4/evm-cleanroom/" + str(relative)),
                      "checker differs from committed source")
    if args.verify:
        old = json.loads(args.out.read_text())
        audit.require(old["passed"] and all(old.get(k) == v for k, v in identity.items()),
                      "oracle binary or evidence identity changed")
        print(json.dumps({"status": "post-oracle-identity-pass", **identity}, sort_keys=True))
        return

    module, names = TARGETS[args.target]
    entries = [PREFIX + name for name in names]
    controls = audit.selftest()
    audit.require(controls["rejected"] == 17, "retained control count changed")
    try:
        audit.inspect_binary(args.target, binary, "0" * 64)
    except ValueError as exc:
        audit.require("binary differs" in str(exc), str(exc))
    else:
        raise ValueError("wrong hash accepted")
    audit.REQUIRED_SYMBOLS[args.target] = {
        "main", "run_main", "lean_initialize_runtime_module",
        "initialize_evm__cleanroom_EVMCleanroom_" + module,
    }
    good = [(name + "___redArg", "T") for name in entries]
    audit.require(not missing_entries(entries, good), "valid native entries rejected")
    extra = ["wrong-binary-hash"]
    for entry in entries:
        for kind in (None, "U"):
            mutated = [(n, k) for n, k in good if n != entry + "___redArg"]
            if kind:
                mutated.append((entry, kind))
            audit.require(entry in missing_entries(entries, mutated),
                          "missing or undefined protocol entry accepted")
            extra.append(entry + (":undefined" if kind else ":missing"))
    audit.require(foreign_crypto(["libcrypto.so.3"]) == ["libcrypto.so.3"],
                  "foreign crypto library control survived")
    extra.append("foreign-crypto-library")
    report = audit.inspect_binary(args.target, binary, identity["sha256"])
    symbols, _ = audit.command(["nm", "--no-sort", str(binary)])
    missing = missing_entries(entries, audit.symbols_from_nm(symbols))
    foreign = foreign_crypto(report["neededLibraries"])
    report.update(identity, requiredProtocolEntries=entries, missingProtocolEntries=missing,
                  forbiddenForeignCryptoLibraries=foreign, controls=controls,
                  additionalControls=extra, passed=report["passed"] and not missing and not foreign,
                  scope="Static ELF symbols and direct shared libraries only; no dynamic isolation claim.")
    args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps(report, sort_keys=True))
    audit.require(report["passed"], "native header runtime boundary failed")


if __name__ == "__main__":
    main()
