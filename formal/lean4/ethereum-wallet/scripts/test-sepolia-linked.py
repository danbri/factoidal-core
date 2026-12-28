"""Paired execution header checks through the offline two-way transfer reader."""
from copy import deepcopy
import json
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory

from sepolia_ordered import assemble
from sepolia_fixtures import ALICE, BOB, IN, OUT, VECTORS, pin
from sepolia_headers import chain, headers

HERE = Path(__file__).resolve().parent
FIELDS = [IN, ALICE, BOB, "10000000000000000", OUT, "9000000000000000"]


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
    quote_path = Path(tmp, "quote")
    quote_args = ["--return", FIELDS[5], "1000000000", "3000000000", *FIELDS[:4], quote_path]
    quote_data = (VECTORS / "sepolia-return.jsonl").read_bytes()
    quote_path.write_bytes(quote_data)
    report = run(quote_args)
    assert report["quoteHeaderHashesChecked"] and report["incoming"]["linkedHeaderHashesChecked"]
    review = runpy.run_path(str(HERE / "sepolia-review.py"))["checked_page"]
    assert b"both latest header hashes" in review(["--linked", *quote_args])
    for pos in (20, 21, 28):
        for field, value in [("timestamp", "0x65000001"), ("transactions", [])]:
            rows = quote_data.splitlines(keepends=True)
            obj = json.loads(rows[2*pos-1])
            obj["result"][field] = value
            rows[2*pos-1] = json.dumps(obj, separators=(",", ":")).encode() + b"\n"
            quote_path.write_bytes(b"".join(rows))
            run(quote_args, False)
    legs, raw = chain()
    assert headers(legs) == json.loads((VECTORS / "sepolia-headers.json").read_bytes())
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

# A higher limit changes the envelope, transaction trie and headers.
# The receipt and state roots should be unchanged for the simple payment.
with TemporaryDirectory() as tmp:
    padded = json.loads(subprocess.check_output(["node", HERE / "differential/sepolia-gas.mjs"]))
    legs, _ = chain(padded)
    fields = [padded["hash"], *FIELDS[1:]]
    paths = [Path(tmp, name) for name in ("incoming", "return")]
    for leg, path in zip(legs, paths, strict=True):
        write(path, leg, 21)
    args = ["--journey", "--execute", *fields, *paths]
    report = run(args)
    incoming = report["received"]
    assert incoming["gasLimit"] == "30000" and incoming["gasUsed"] == 21000
    assert incoming["feeWei"] == "52500000000000" and incoming["execution"]["matchesEndAccounts"]
    assert report["returned"]["gasLimit"] == "21000" and report["totalFeeWei"] == "105000000000000"
    page = runpy.run_path(str(HERE / "sepolia-review.py"))["checked_page"](["--linked", *args])
    assert b"Signed gas limit 30000" in page and b"Gas used 21000" in page
    for leg, path in zip(legs, paths, strict=True):
        write(path, leg, 19)
    oracle = json.loads(subprocess.check_output(
        ["node", HERE / "differential/sepolia-journey.mjs", *fields, *paths], timeout=40))
    assert oracle["matched"] and oracle["report"]["received"]["gasLimit"] == "30000"
    for key in ("gasUsed", "transactionHash"):
        changed = deepcopy(legs[0])
        changed[1][2]["result"][key] = hex(30000) if key == "gasUsed" else IN
        write(paths[0], changed, 19)
        run(["--accounts", *fields[:4], paths[0]], False)
print("PASS: 30000 signed gas, 21000 charged, linked execution, paired fees, viewer and EthereumJS")

with TemporaryDirectory() as tmp:
    path = Path(tmp, "balance")
    before = int(fields[3]) + 30000 * 3000000000
    for shortfall in (0, 1):
        changed = deepcopy(legs[0])
        changed[1][5]["result"] = hex(before - shortfall)
        changed[1][10]["result"] = hex(before - shortfall - int(fields[3]) - 52500000000000)
        write(path, changed, 15)
        proc = subprocess.run([sys.executable, HERE / "sepolia-capture.py", *fields[:4], path],
                              capture_output=True, timeout=20)
        assert proc.returncode == 2 * shortfall
        report = json.loads(proc.stdout)
        assert report["senderResidualWei"] == "0"
        assert report["balancesAgree"] == report["parentCoversMaxDebit"] == (shortfall == 0)
    for limit in (hex(29999), None):
        changed = deepcopy(legs[0])
        changed[1][3]["result"]["gasLimit"] = limit
        write(path, changed, 15)
        proc = subprocess.run([sys.executable, HERE / "sepolia-capture.py", *fields[:4], path],
                              capture_output=True, timeout=20)
        assert proc.returncode == 1 and not proc.stdout
print("PASS: full signed maximum funding boundary and missing or insufficient block gas limit")


def pair(parent, child, ok=True, suffix=b""):
    framed = bytearray()
    for obj in parent, child:
        raw = json.dumps(obj, separators=(",", ":")).encode()
        framed.extend(len(raw).to_bytes(4, "big") + raw)
    proc = subprocess.run([HERE.parent / ".lake/build/bin/sepolia-replay", "--header-pair"],
                          input=framed + suffix, capture_output=True, timeout=15)
    assert proc.returncode == (0 if ok else 1), proc.stderr
    if not ok:
        assert not proc.stdout
        return
    assert json.loads(proc.stdout) == dict(trust="supplied-headers", hash=child["hash"],
                                          parentHash=parent["hash"], height=int(child["number"], 16))


# Recorded public headers only. No transfer or execution claim for this pair.
saved = HERE.parents[1] / "evm-cleanroom/scripts/rpc/evidence/ethereum-sepolia-12191766-swaprouter02-factory.json"
provider = json.loads(saved.read_bytes())["providerAssertions"]
parent, child = provider["parentBlock"], provider["block"]
assert parent["hash"] == "0x9f73cc7f4e2d5406aa2f270b89b8447e017c205e207bee77e56ddf9516b93ae4"
assert child["hash"] == "0x85c55d7b39f6502ded5488a1f5b717ba49a9ab9bf83a88603dc88e2f42bea255"
pair(parent, child)
pair(child, parent, False)
pair(parent, child, False, b"x")
for key in ("slotNumber", "blockAccessListHash", "requestsHash"):
    pair(parent, {k: v for k, v in child.items() if k != key}, False)
    pair(parent, child | {key: None}, False)
for slot in ("0xb19482", "0x0b19481", "0x10000000000000000"):
    pair(parent | {"slotNumber": slot}, child, False)
for commitment in (pin(82), "0x00", pin(82) + "00"):
    pair(parent, child | {"blockAccessListHash": commitment}, False)
print("PASS: saved Sepolia headers 12191765 and 12191766, changed and malformed pairs refused")

with TemporaryDirectory() as tmp:
    legs, _ = chain(amsterdam=True)
    paths = [Path(tmp, name) for name in ("incoming", "return")]
    for leg, path in zip(legs, paths, strict=True):
        write(path, leg, 20)
    report = run(["--journey", "--header-proofs", *FIELDS, *paths])
    for leg in ("received", "returned"):
        assert report[leg]["linkedHeaderHashesChecked"] and report[leg]["childHeaderHashChecked"]
        assert report[leg]["systemTransferLogChecked"] is True
    assert report["totalFeeWei"] == "105000000000000"
    page = review(["--linked", "--journey", "--header-proofs", *FIELDS, *paths])
    assert page.count(b"ETH transfer log") == 2
    for leg, path in zip(legs, paths, strict=True):
        write(path, leg, 21)
    executed = run(["--journey", "--execute", *FIELDS, *paths])
    for leg in ("received", "returned"):
        assert executed[leg]["execution"]["matchesEndAccounts"]
        assert executed[leg]["systemTransferLogChecked"] is True
    for field in ("empty", "extra", "emitter", "removed", "signature", "sender", "recipient",
                  "amount", "bloom", "proof"):
        changed = deepcopy(legs[0])
        receipt = changed[1][2]["result"]
        entry = receipt["logs"][0]
        if field == "empty":
            receipt["logs"] = []
        elif field == "extra":
            receipt["logs"].append(entry)
        elif field == "emitter":
            entry["address"] = BOB
        elif field == "removed":
            entry["removed"] = True
        elif field in ("signature", "sender", "recipient"):
            entry["topics"][("signature", "sender", "recipient").index(field)] = pin(55)
        elif field == "amount":
            entry["data"] = pin(0)
        elif field == "bloom":
            receipt["logsBloom"] = "0x" + "00"*256
        else:
            changed[1][19]["receiptProof"] = legs[1][1][19]["receiptProof"]
        write(paths[0], changed, 20)
        run(["--header-proofs", *FIELDS[:4], paths[0]], False)
    for leg, path in zip(legs, paths, strict=True):
        write(path, leg, 19)
    oracle = json.loads(subprocess.check_output(
        ["node", HERE / "differential/sepolia-journey.mjs", *FIELDS, *paths], timeout=40))
    assert oracle["matched"]
    # The raw-header path must enforce the extension even without --linked.
    for key, value in [("slotNumber", "0x5"), ("blockAccessListHash", pin(38))]:
        changed = deepcopy(legs[0])
        changed[1][3]["result"][key] = value
        write(paths[0], changed, 20)
        p = subprocess.run([sys.executable, HERE / "sepolia-capture.py", "--header-proofs",
                            *FIELDS[:4], paths[0]], capture_output=True, timeout=40)
        assert p.returncode == 1 and not p.stdout
    # A pre-extension hash must not hide an incomplete or unexpected tail.
    legacy, _ = chain()
    old = legacy[1][1][3]["result"]
    old_parent = legacy[0][1][3]["result"]
    pair(old_parent, old)
    pair(old_parent, old | {"slotNumber": "0x1"}, False)
    pair(old_parent, old | {"blockAccessListHash": pin(21)}, False)
print("PASS: synthetic Amsterdam header pairs in both directions, raw bindings and EthereumJS")
