"""Replay synthetic raw execution blocks. Offline differential oracle only."""
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

from sepolia_fixtures import inclusion, RAW_IN, RAW_OUT, MINER, pin
from sepolia_ordered import assemble, build, HERE


def export(name, index):
    args, qs, rs = inclusion(name)
    block = rs[3]["result"]
    block.update(miner=MINER, timestamp="0x65000000", gasLimit="0x1c9c380",
                 gasUsed=rs[2]["result"]["cumulativeGasUsed"], mixHash=pin(28),
                 logsBloom="0x" + "00"*256)
    txs = ["0xc180" if not i else "0xc1%02x" % i for i in range(index)]
    if name == "large":
        txs[0] = "0xf92003b92000" + "00"*8192
    txs.append(RAW_OUT if index == 1 else RAW_IN)
    proc = subprocess.run(["node", HERE / "differential/sepolia-block.mjs"],
                          input=json.dumps(dict(block=block, transactions=txs, prague=index != 1)),
                          capture_output=True, text=True, check=True, timeout=10)
    result = json.loads(proc.stdout)
    block["transactions"] = result["hashes"]
    assert block["transactions"][index] == args[1]
    data = "".join(json.dumps(x, separators=(",", ":")) + "\n"
                   for pair in zip(qs[:-1], rs[:-1]) for x in pair)
    data = data.replace(block["hash"], result["hash"]).encode()
    receipts = []
    for i in range(index+1):
        kind = "" if index == 1 and not i else "03" if index == 128 and i == 127 else "02"
        gas = 21000 * (i+1)
        field = "080182%04x" % gas if gas <= 65535 else "090183%06x" % gas
        receipts.append("0x" + kind + "f901" + field + "b90100" + "00"*256 + "c0")
    return args[1:], data, result, receipts, rs[-1]


def refuse(call):
    try:
        call()
    except ValueError:
        return
    raise AssertionError("invalid block accepted")


for name, index in [("first", 0), ("second", 1), ("wide", 128), ("large", 1)]:
    fields, data, result, receipts, packet = export(name, index)
    raw = result["raw"]
    if name == "large":
        assert len(raw) > 8194
    with tempfile.TemporaryDirectory() as tmp:
        a, t, r, out = [Path(tmp) / p for p in ("accounts", "block", "receipts", "out")]
        a.write_bytes(data)
        t.write_text(json.dumps(raw))
        r.write_text(json.dumps(receipts))
        run = lambda: assemble(fields, a, t, r, out, True)
        report = json.loads(run())
        assert report["childHeaderHashChecked"] and report["trust"] == "rpc-only"
        assert report["block"]["hash"] == result["hash"]
        saved = out.read_bytes()
        assert saved.startswith(data)
        assert json.loads(saved.splitlines()[-1]) == dict(packet, headerRlp=result["header"])
        if name != "second":
            continue
        review = runpy.run_path(str(HERE / "sepolia-review.py"))["checked_page"]
        page = review(["--header-proofs", *fields, out])
        assert b"recomputed the inclusion block hash" in page
        assert b"expected hash came from RPC" in page and b"unauthenticated" in page
        assert result["header"].encode() not in page
        out.unlink()
        for broken in [raw[:-2], raw + "00", "0xc0", raw[:-4] + "80c0",
                       raw.replace("c180", "c181", 1), raw.replace("65000000", "66000000", 1)]:
            assert broken != raw
            t.write_text(json.dumps(broken))
            refuse(run)
            assert not out.exists()
        t.write_text(json.dumps(raw))
        for old, new in [(MINER, pin(44)[:42]), ("0x65000000", "0x65000001"),
                         ("0x1c9c380", "0x1c9c381"), (result["hash"], pin(60))]:
            assert old.encode() in data
            a.write_bytes(data.replace(old.encode(), new.encode()))
            refuse(run)
            assert not out.exists()
        refuse(lambda: build(0, raw, receipts[:1], True))
        # Removing or changing the retained header must fail strict replay.
        for changed in [packet, dict(packet, headerRlp=None), dict(packet, headerRlp="0xc0")]:
            out.write_bytes(saved.rsplit(b"\n", 2)[0] + b"\n" + json.dumps(changed).encode() + b"\n")
            proc = subprocess.run([sys.executable, HERE / "sepolia-capture.py", "--header-proofs",
                                   *fields, out], capture_output=True, timeout=30)
            assert proc.returncode == 1 and not proc.stdout
print("PASS: raw block extraction, child header bindings and strict evidence replay")
