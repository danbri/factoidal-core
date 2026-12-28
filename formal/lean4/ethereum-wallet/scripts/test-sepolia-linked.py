"""Paired execution header checks through the offline two-way transfer reader."""
from copy import deepcopy
import json
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory

from sepolia_ordered import assemble
from sepolia_fixtures import ALICE, BOB, IN, OUT, RAW_IN, RAW_OUT, MINER, execution, pin

HERE = Path(__file__).resolve().parent
FIELDS = [IN, ALICE, BOB, "10000000000000000", OUT, "9000000000000000"]


def complete(block, parent_hash, txs, prague):
    block.update(logsBloom="0x" + "00"*256, extraData="0x0000ff" if prague else "0x",
                 parentHash=parent_hash)
    proc = subprocess.run(["node", HERE / "differential/sepolia-block.mjs"],
                          input=json.dumps(dict(block=block, transactions=txs, prague=prague)),
                          capture_output=True, text=True, check=True, timeout=10)
    evidence = json.loads(proc.stdout)
    block.update(evidence["fields"], hash=evidence["hash"], transactions=evidence["hashes"])
    return evidence


def chain():
    _, qa, ra = execution("first")
    _, qb, rb = execution("second")
    p, a, b = ra[4]["result"], ra[3]["result"], rb[3]["result"]
    p.update(miner=MINER, timestamp="0x64fffff4", gasLimit="0x1c9c380", gasUsed="0x0",
             mixHash=pin(27), transactionsRoot=pin(88), receiptsRoot=pin(89))
    complete(p, p["parentHash"], [], False)
    incoming = complete(a, p["hash"], [RAW_IN], False)
    ra[19]["headerRlp"] = incoming["header"]
    b["timestamp"] = "0x6500000c"
    rb[19]["headerRlp"] = complete(b, a["hash"], ["0xc180", RAW_OUT], True)["header"]
    rb[4]["result"] = deepcopy(a)
    for qs, rs in [(qa, ra), (qb, rb)]:
        for i, (q, r) in enumerate(zip(qs, rs, strict=True)):
            child, parent = rs[3]["result"]["hash"], rs[4]["result"]["hash"]
            if i == 2:
                r["result"]["blockHash"] = child
            elif i in (3, 4):
                q["params"][0] = child if i == 3 else parent
            elif "local" in q:
                q["blockHash"] = child
            elif i >= 5:
                q["params"][-1]["blockHash"] = parent if i < 10 or i in (15, 16, 20) else child
    return ((qa, ra), (qb, rb)), incoming["raw"]


def write(path, leg, count, offset=0):
    with path.open("w") as f:
        for q, r in list(zip(*deepcopy(leg), strict=True))[:count]:
            if "id" in q:
                q["id"] += offset
                r["id"] += offset
            for item in (q, r):
                print(json.dumps(item, separators=(",", ":")), file=f)


def run(args, ok=True):
    p = subprocess.run([sys.executable, HERE / "sepolia-capture.py", "--linked", *args],
                       capture_output=True, timeout=40)
    assert p.returncode == (0 if ok else 1), (p.returncode, p.stderr)
    if not ok:
        assert not p.stdout
        return
    return json.loads(p.stdout)


with TemporaryDirectory() as tmp:
    paths = [Path(tmp, str(i)) for i in range(4)]
    legs, raw = chain()
    block, receipts, primary, secondary = [Path(tmp, n) for n in ("block", "rcs", "one", "two")]
    block.write_text(json.dumps(raw))
    receipts.write_text(json.dumps(["0x02f9010801825208b90100" + "00"*256 + "c0"]))
    write(paths[0], legs[0], 19)
    write(paths[2], legs[0], 19, 100)
    assemble(FIELDS[:4], paths[0], block, receipts, primary, True, linked=True)
    pair = assemble(FIELDS[:4], paths[2], block, receipts, secondary, True, primary, True)
    assert json.loads(pair)["agree"] and secondary.read_bytes().startswith(paths[2].read_bytes())
    secondary.unlink()
    try:
        assemble(FIELDS[:4], paths[0], block, receipts, secondary, True, primary, True)
    except ValueError:
        assert not secondary.exists()
    else:
        raise AssertionError("reused primary IDs")

    for flag, count in [("--accounts", 19), ("--header-proofs", 20), ("--execute", 21)]:
        for i, path in enumerate(paths):
            write(path, legs[i % 2], count, 100 * (i // 2))
        args = ["--journey", flag, *FIELDS, *paths]
        report = run(args)
        assert report["agree"] and report["first"]["interveningBlocks"] == 0
        for direction in ("received", "returned"):
            one = report["first"][direction]
            assert one["linkedHeaderHashesChecked"] and one["trust"] == "rpc-only"
            assert ("childHeaderHashChecked" in one) == (count >= 20)
            assert ("execution" in one) == (count == 21)
        if count == 20:
            page = runpy.run_path(str(HERE / "sepolia-review.py"))["checked_page"](
                ["--linked", *args])
            assert page.count(b"recomputed both block hashes") == 2
            assert b"unauthenticated" in page
    single = ["--accounts", *FIELDS[:4], paths[0]]
    write(paths[0], legs[0], 19)
    assert run(single)["linkedHeaderHashesChecked"]
    for pos, key, value in [(4, "stateRoot", pin(44)), (4, "nonce", "0x00"),
                            (4, "gasUsed", "0x1"), (4, "extraData", "0x" + "00"*33),
                            (4, "requestsHash", pin(51)), (3, "transactionsRoot", pin(45)),
                            (3, "withdrawalsRoot", None), (3, "difficulty", "0x00"),
                            (3, "blobGasUsed", "0x10000000000000000"),
                            (3, "parentBeaconBlockRoot", pin(56))]:
        changed = deepcopy(legs[0])
        changed[1][pos]["result"][key] = value
        write(paths[0], changed, 19)
        run(single, False)
    # The second source must pass the same checks, even on the last leg.
    for i, path in enumerate(paths):
        leg = deepcopy(legs[i % 2])
        if i == 3:
            del leg[1][3]["result"]["requestsHash"]
        write(path, leg, 19, 100 * (i // 2))
    run(["--journey", *FIELDS, *paths], False)
    run(FIELDS[:4] + [paths[0]], False)
print("PASS: linked parent and child headers, two providers, both directions, proofs and execution")
