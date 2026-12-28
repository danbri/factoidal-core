"""Independent ordered trie vectors, ordered packet generation and offline replay."""
import json
from pathlib import Path
import subprocess
import tempfile

from sepolia_fixtures import inclusion, RAW_IN, RAW_OUT
from sepolia_ordered import assemble, build, BINARY


def receipt(gas, kind="02"):
    return "0x" + kind + "f901080182" + format(gas, "04x") + "b90100" + "00"*256 + "c0"


def reject(action):
    try:
        action()
    except (ValueError, FileExistsError):
        return
    raise AssertionError("invalid input accepted")


for name, n in [("first", 0), ("second", 1), ("wide", 128), ("middle", 256)]:
    args, qs, rs = inclusion(name)
    count = len(rs[3]["result"]["transactions"])
    txs = ["0xc180" if i == 0 else "0xc1%02x" % i if i < 128 else
           "0xc281%02x" % i if i < 256 else "0xc382%04x" % i for i in range(count)]
    txs[n] = RAW_OUT if n == 1 else RAW_IN
    rcs = []
    for i in range(count):
        gas = 21000 * (i+1)
        kind = "" if n == 1 and not i else "03" if n >= 128 and i == n-1 else "02"
        if gas < 65536:
            rcs.append(receipt(gas, kind))
        else:
            rcs.append("0x" + kind + "f901090183" + format(gas, "06x") + "b90100" + "00"*256 + "c0")
    with tempfile.TemporaryDirectory() as tmp:
        a, t, r, out = [Path(tmp) / p for p in ("accounts", "txs", "receipts", "out")]
        data = b"".join((json.dumps(x, separators=(",", ":")) + "\n").encode()
                        for pair in zip(qs[:-1], rs[:-1]) for x in pair)
        a.write_bytes(data)
        t.write_text(json.dumps(txs))
        r.write_text(json.dumps(rcs))
        run = lambda: assemble(args[1:], a, t, r, out)
        report = json.loads(run())
        assert report["inclusionEvidence"]["transactionsRoot"] == rs[3]["result"]["transactionsRoot"]
        assert out.read_bytes().startswith(data)
        assert json.loads(out.read_bytes().splitlines()[-1]) == rs[-1]
        if n == 1:
            reject(run)
            out.unlink()
            for path, values in [(t, txs), (r, rcs)]:
                path.write_text(json.dumps(["0xff", values[1]]))
                reject(run)
                assert not out.exists()
                path.write_text(json.dumps(values))
            for key in ("transactionsRoot", "receiptsRoot"):
                old = rs[3]["result"][key].encode()
                assert old in data
                a.write_bytes(data.replace(old, b"0x" + b"00"*32))
                reject(run)
                assert not out.exists()
            a.write_bytes(data)
            t.write_text(json.dumps(txs[::-1]))
            reject(run)
            assert not out.exists()

for args in [(0, [], []), (1, [RAW_IN], [RAW_IN]), (0, [RAW_IN], []),
             (0, ["0x"], [RAW_IN]), (0, ["0x0a  00"], [RAW_IN]),
             (0, ["0x" + "01"*4096], [RAW_IN])]:
    reject(lambda: build(*args))
for wire in [b"", b"\0\0\0\2a", b"\0\0\0\1a"*2 + b"x", b"\0\4\0\1"]:
    proc = subprocess.run([BINARY, "--ordered", "0", "1"], input=wire, capture_output=True, timeout=5)
    assert proc.returncode == 1 and not proc.stdout
print("PASS: Lean ordered proofs match EthereumJS, replay both roots and refuse changed exports")
