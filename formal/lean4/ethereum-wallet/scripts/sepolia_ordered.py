"""Upgrade an account capture with locally supplied ordered trie values.
Only the Lean replay reader decides whether the packet checks out. Offline only.
"""
import argparse
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BINARY = HERE.parent / ".lake/build/bin/sepolia-replay"


def require(ok):
    if not ok:
        raise ValueError("ordered export refused")


def build(index, transactions, receipts, raw_block=False):
    require(type(receipts) is list)
    count = len(receipts)
    if raw_block:
        require(type(transactions) is str)
        transactions = [transactions]
    else:
        require(type(transactions) is list and len(transactions) == count)
    require(type(index) is int and 0 <= index < count <= 4096)
    wire = bytearray()
    for i, value in enumerate(transactions + receipts):
        limit = 8388610 if raw_block and i == 0 else 524290
        require(type(value) is str and 4 <= len(value) <= limit and len(value) % 2 == 0
                and re.fullmatch("0x[0-9a-fA-F]+", value))
        raw = bytes.fromhex(value[2:])
        wire.extend(struct.pack(">I", len(raw)))
        wire.extend(raw)
        require(len(wire) <= 4194304 + count * 8)
    proc = subprocess.run([BINARY, "--raw-block" if raw_block else "--ordered", str(index), str(count)], input=wire,
                          capture_output=True, timeout=120)
    require(proc.returncode == 0 and proc.stdout.endswith(b"\n") and len(proc.stdout) <= 262145)
    return proc.stdout


def bounded(path, limit):
    with open(path, "rb") as f:
        data = f.read(limit + 1)
    require(len(data) <= limit)
    return data


def assemble(fields, accounts, transactions, receipts, output, raw_block=False,
             compare_with=None, linked=False):
    original = bounded(accounts, 38 * 262145)
    lines = original.split(b"\n")
    require(len(lines) == 39 and not lines[-1] and all(len(line) <= 262144 for line in lines))
    receipt = json.loads(lines[5])["result"]
    index = int(receipt["transactionIndex"], 16)
    block = json.loads(lines[7])["result"]
    txs = json.loads(bounded(transactions, 9 * 1024 * 1024))
    rcs = json.loads(bounded(receipts, 9 * 1024 * 1024))
    require(len(rcs) == len(block["transactions"]))
    packet = build(index, txs, rcs, raw_block)
    mode = "--header-proofs" if raw_block else "--proofs"
    local = {"local": "ordered-proofs", "blockHash": block["hash"].lower(), "index": index}
    data = original + json.dumps(local, separators=(",", ":")).encode() + b"\n" + packet
    with tempfile.TemporaryDirectory() as tmp:
        candidate = Path(tmp) / "candidate.jsonl"
        candidate.write_bytes(data)
        options = ["--linked", mode] if linked else [mode]
        sources = [candidate] if compare_with is None else [compare_with, candidate]
        result = subprocess.run([sys.executable, HERE / "sepolia-capture.py", *options,
                                 *fields, *sources], capture_output=True, timeout=35)
        require(result.returncode == 0)
    with open(output, "xb") as f:
        f.write(data)
    return result.stdout


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare-with", type=Path, metavar="PRIMARY",
                        help="require the second capture (IDs 101 onward) to agree with a primary proof capture")
    parser.add_argument("--linked", action="store_true", help="require linked execution header hashes")
    parser.add_argument("--raw-block", action="store_true",
                        help="read a JSON hex string containing a raw execution block instead of a transaction array")
    parser.add_argument("transfer", nargs=4, metavar="FIELD", help="hash sender recipient wei")
    for name in ("accounts", "transactions", "receipts", "output"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    try:
        sys.stdout.buffer.write(assemble(args.transfer, args.accounts, args.transactions,
                                         args.receipts, args.output, args.raw_block,
                                         args.compare_with, args.linked))
    except (OSError, ValueError, TypeError, KeyError, AttributeError, RecursionError,
            subprocess.TimeoutExpired):
        sys.exit("Ordered evidence refused or incomplete")
