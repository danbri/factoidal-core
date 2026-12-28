"""Two recorded directions, one or two sources. No network or private material."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from sepolia_fixtures import ALICE, BOB, FEE, IN, OUT, VECTORS, pin, witnesses

HOST = Path(__file__).with_name("sepolia-capture.py")
ARGS = ["--journey", IN, ALICE, BOB, "10000000000000000", OUT, "9000000000000000"]


def record(path, reverse, offset, change):
    _, qs, rs = witnesses(reverse)
    if reverse and change in ("gap", "fork", "reuse", "backwards", "one", "link"):
        height = {"gap": 32, "fork": 17, "reuse": 23, "backwards": 14, "one": 18, "link": 18}[change]
        block = pin(height)
        parent = pin(16 if change == "reuse" else 31 if change == "fork" else height - 1)
        rs[2]["result"].update(blockHash=block, blockNumber=hex(height))
        rs[3]["result"].update(number=hex(height), hash=block, parentHash=parent)
        rs[4]["result"].update(number=hex(height-1), hash=parent, parentHash=pin(height-2))
        qs[3]["params"][0], qs[4]["params"][0] = block, parent
        for i in range(5, 19):
            qs[i]["params"][-1]["blockHash"] = parent if i < 10 or i in (15, 16) else block
    elif reverse:
        rs[4]["result"] = witnesses(False)[2][3]["result"]
    if reverse and change in ("link", "parent"):
        rs[4]["result"]["parentHash"] = pin(44)
    if reverse and change == "base":
        rs[4]["result"]["baseFeePerGas"] = "0x1"
    if reverse and change == "position":
        rs[4]["result"]["transactions"] = []
    if reverse and change == "failed":
        rs[2]["result"]["status"] = "0x0"
    if reverse and change == "selector":
        qs[5]["params"][-1]["requireCanonical"] = False
    if not reverse and change == "chain":
        rs[0]["result"] = "0x1"
    with path.open("w") as f:
        for pair in zip(qs, rs, strict=True):
            for item in pair:
                item["id"] += offset
                print(json.dumps(item, separators=(",", ":")), file=f)


def check(code, *changes, args=ARGS):
    with TemporaryDirectory() as tmp:
        paths = []
        for n, change in enumerate(changes):
            for reverse in (False, True):
                path = Path(tmp, str(len(paths)))
                record(path, reverse, n*100, change)
                paths.append(path)
        proc = subprocess.run([sys.executable, HOST, *args, *paths], capture_output=True, timeout=40)
    assert proc.returncode == code, (changes, proc.stderr)
    assert b"02f874" not in proc.stdout + proc.stderr
    if code == 1:
        assert not proc.stdout
        return
    return json.loads(proc.stdout)


pair = check(0, "", "")
assert pair["agree"] and pair["first"] == pair["second"]
journey = pair["first"]
assert journey["received"]["hash"] == IN and journey["returned"]["hash"] == OUT
assert journey["interveningBlocks"] == 0 and journey["totalFeeWei"] == str(2 * FEE)
assert journey["aliceGapWei"] == journey["bobGapWei"] == journey["aliceGapNonce"] == "0"
assert check(0, "one")["interveningBlocks"] == 1
gap = check(0, "gap")
assert gap["interveningBlocks"] == 15
assert not check(2, "", "gap")["agree"]
for bad in ("parent", "base", "position", "link", "fork", "reuse", "backwards", "chain", "failed", "selector"):
    check(1, bad)
for index, value in [(1, OUT), (2, BOB), (5, IN), (6, "9000000000000001")]:
    fields = ARGS.copy()
    fields[index] = value
    check(1, "", args=fields)
print("PASS: both directions, paired agreement, height gap, disagreement and 14 refusals")


def preview(cap):
    cmd = [sys.executable, HOST, "--linked", "--return", ARGS[-1], "1000000000",
           str(cap), *ARGS[1:5], VECTORS / "sepolia-return.jsonl"]
    return json.loads(subprocess.check_output(cmd, timeout=30))["plan"]


original = preview(3_000_000_000)
changed = preview(3_000_000_001)
assert original["estimatedFeeWei"] == changed["estimatedFeeWei"]
assert original["signingHash"] != changed["signingHash"]
assert "returnSigningHashMatched" not in journey
assert journey["returned"]["signingHash"] == original["signingHash"]
bound = check(0, "", "", args=["--reviewed", original["signingHash"], *ARGS])
assert bound["agree"] and bound["first"]["returnSigningHashMatched"]
for bad in (changed["signingHash"], OUT, original["signingHash"][:-1], "0x" + "gg"*32):
    check(1, "", args=["--reviewed", bad, *ARGS])
print("PASS: matched reviewed return and refused altered fee cap, transaction hash and malformed digests")
