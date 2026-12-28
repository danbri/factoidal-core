"""Offline planner. Public transaction bytes never leave the replay process."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from sepolia_fixtures import ALICE, BOB, FEE, IN, pin, return_capture

HOST = Path(__file__).with_name("sepolia-capture.py")
# EthereumJS 10.1.3, getHashedMessageToSign, Sepolia/Prague.
DIGEST = "0x14390644d016a1fb5c87e7745b8fbb3f44ddb48c5cfa7ffedec6acbae21c51fd"
EDIT = "0x297eeecbcf11ae0d478eda1dd526d7bcdd848424f15260376ca1a66055fc7fed"


def check(code=0, *, terms=None, mutate=None, paired=False):
    with TemporaryDirectory() as directory:
        paths = []
        for offset in ([0, 100] if paired else [0]):
            args, qs, rs = return_capture()
            if terms:
                args[1:4] = terms
            if mutate and (not paired or offset):
                mutate(qs, rs)
            path = Path(directory, str(offset))
            paths.append(path)
            with path.open("wb") as handle:
                for q, r in zip(qs, rs, strict=True):
                    for item in [q, r]:
                        item["id"] += offset
                        handle.write(json.dumps(item, separators=(",", ":")).encode() + b"\n")
        proc = subprocess.run([sys.executable, HOST, *args, *paths],
                              capture_output=True, timeout=30)
    assert proc.returncode == code, (proc.stderr, proc.stdout[-300:])
    assert b"02f874" not in proc.stdout + proc.stderr
    assert all(q["method"].startswith(("eth_get", "eth_chainId")) for q in qs)
    if code == 1:
        assert not proc.stdout
        return
    return json.loads(proc.stdout)


result = check()
assert result["incoming"]["hash"] == IN and result["incoming"]["success"]
plan = result["plan"]
assert plan["sender"] == BOB and plan["recipient"] == ALICE
assert plan["nonce"] == "0" and plan["chainId"] == 11155111
assert plan["balanceWei"] == "10000000000000000" and plan["amountWei"] == "9000000000000000"
assert plan["estimatedFeeWei"] == str(FEE) and plan["maxDebitWei"] == "9063000000000000"
assert plan["action"] == "unsigned-return" and plan["signingHash"] == DIGEST
assert plan["height"] == 16 and plan["blockHash"] == pin(16)
assert check(terms=["8000000000000000", "1000000000", "3000000000"])["plan"]["signingHash"] == EDIT
assert check(terms=["9937000000000000", "1000000000", "3000000000"])["plan"]["maxDebitWei"] == plan["balanceWei"]

for terms in [
    ["9937000000000001", "1000000000", "3000000000"], ["1", "1", "1499999999"],
    ["1", "3000000001", "3000000000"], ["0", "1", "3000000000"],
    ["01", "1", "3000000000"], ["1", "-1", "3000000000"], [str(2**256), "1", "3000000000"],
]:
    check(1, terms=terms)

for i, patch in [
    (20, {"hash": pin(4)}), (20, {"stateRoot": pin(6)}), (21, {"number": "0xf"}),
    (21, {"baseFeePerGas": "0x1"}), (25, {"accountProof": []}), (26, {"address": BOB}),
    (28, {"hash": pin(17)}), (28, {"stateRoot": pin(9)}), (28, {"baseFeePerGas": "0x5"}),
]:
    check(1, mutate=lambda q, r: r[i-1]["result"].update(patch))
for i in (22, 23, 24, 27):
    check(1, mutate=lambda q, r: r[i-1].update(result="0x1"))


def wrong_selector(qs, rs):
    qs[26]["params"][1] = "latest"


def failed_credit(qs, rs):
    rs[2]["result"]["status"] = "0x0"
    del qs[19:]
    del rs[19:]


check(1, mutate=wrong_selector)
failed = check(2, mutate=failed_credit)
assert not failed["success"] and "plan" not in failed


def later(qs, rs):
    for i in (21, 28):
        rs[i-1]["result"].update(number="0x11", hash=pin(17), parentHash=pin(16),
                                 baseFeePerGas=hex(1_600_000_000))
    for q in qs[21:26]:
        q["params"][-1]["blockHash"] = pin(17)


assert check(mutate=later)["plan"]["estimatedFeeWei"] == "54600000000000"
assert check(paired=True)["agree"]
assert not check(2, paired=True, mutate=later)["agree"]
print("PASS: four unsigned plans, 21 refusals, failed credit and two paired quote comparisons")
