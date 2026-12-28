"""Loopback-only Foafnaut review, using the compiled reader and public fixtures."""
from http.client import HTTPConnection
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from urllib.parse import urlsplit

from sepolia_fixtures import ALICE, BOB, IN, OUT, RAW_IN, VECTORS, pin, execution, fixture, return_capture

SCRIPT = Path(__file__).with_name("sepolia-review.py")


def check(args, *paths):
    p = subprocess.Popen([sys.executable, SCRIPT, *args, *paths],
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    try:
        url = urlsplit(p.stdout.readline().strip())
        assert url.hostname == "127.0.0.1" and len(url.path) == 33

        def fetch(status, route=url.path, method="GET", **headers):
            connection = HTTPConnection(url.hostname, url.port, timeout=5)
            connection.request(method, route, headers=headers)
            response = connection.getresponse()
            content = response.read().decode()
            connection.close()
            assert response.status == status
            if status == 200:
                assert "form-action 'none'" in response.getheader("Content-Security-Policy")
                assert response.getheader("Cache-Control") == "no-store"
            return content

        page = fetch(200)
        assert "Saved evidence only" in page and ALICE in page and BOB in page
        for text in ("<form", "<script", "0x02f874", "http:", "https:", "RPC_SENTINEL"):
            assert text not in page
        fetch(404, "/")
        fetch(404, url.path + "?capture=other")
        fetch(404, Host="example.invalid")
        fetch(404, Origin="https://example.invalid")
        fetch(501, method="POST")
        assert fetch(200) == page
        return page
    finally:
        p.terminate()
        p.wait(timeout=5)


args, _, _ = return_capture()
page = check(args, VECTORS / "sepolia-return.jsonl")
digest = "0x14390644d016a1fb5c87e7745b8fbb3f44ddb48c5cfa7ffedec6acbae21c51fd"
assert digest in page and "Tip cap 1 gwei · Fee cap 3 gwei" in page
for text in (IN, "Receipt succeeded", "Fee 0.0000525", "Recipient 0.01 test ETH",
             "Unsigned return · 0.009", "Maximum debit 0.009063", "rely on RPC"):
    assert text in page
args, _, _ = execution("second")
page = check(args, VECTORS / "sepolia-second.jsonl")
assert OUT in page and "Simple transfer replay matched using supplied-intermediate" in page
assert "Sender 0.0009475" in page and "Recipient 0.0189475" in page


page = check(["--track", OUT, BOB, ALICE, "9000000000000000"], VECTORS / "sepolia-track.jsonl")
assert "Finalized according to RPC" in page and "Observed receipt succeeded · Block 17" in page
assert "Lean checked the signed bytes" in page and "No balance evidence" in page


def write(path, rows):
    path.write_text("".join(json.dumps(x, separators=(",", ":")) + "\n" for x in rows))


with TemporaryDirectory() as tmp:
    one, two = Path(tmp, "one"), Path(tmp, "two")
    for path, name in [(one, "first"), (two, "second")]:
        rows = (VECTORS / f"sepolia-{name}.jsonl").read_bytes().splitlines(keepends=True)
        path.write_bytes(b"".join(rows[:38]))
    trip = ["--journey", IN, ALICE, BOB, "10000000000000000", OUT, "9000000000000000"]
    page = check(trip, one, two)
    assert digest in page and "matches the supplied preview" not in page
    page = check(["--linked", "--reviewed", digest, *trip], one, two)
    assert "Return signing hash matches the supplied preview" in page and digest in page
    assert "Shared block hash and state root" in page and "Combined fees 0.000105" in page
    assert IN in page and OUT in page and "Unsigned return" not in page
    args, qs, rs = fixture()
    rs[3]["result"]["other"] = "<script>RPC_SENTINEL</script>"
    rows = [row for pair in zip(qs, rs, strict=True) for row in pair]
    write(one, rows)
    for row in rows:
        row["id"] += 100
    write(two, rows)
    assert "Two recordings agree" in check(args, one, two)
    rs[2]["result"] = None
    write(two, rows[:6])
    page = check(args, one, two)
    assert "Recordings disagree" in page and "No receipt" in page and "Receipt succeeded" in page
    assert "Unsigned return" not in page
    fields, quotes, answers = return_capture()
    for row in quotes + answers:
        row["id"] += 100
    for i in (20, 27):
        answers[i]["result"].update(number="0x11", hash=pin(17), parentHash=pin(16),
                                    baseFeePerGas="0x59682f01")
    for q in quotes[21:26]:
        q["params"][-1]["blockHash"] = pin(17)
    write(two, [row for pair in zip(quotes, answers, strict=True) for row in pair])
    page = check(fields, VECTORS / "sepolia-return.jsonl", two)
    assert "Recordings disagree" in page and "Unsigned return" not in page
    args, qs, rs = fixture()
    rs[2]["result"]["status"] = "0x0"
    write(one, [row for pair in zip(qs, rs, strict=True) for row in pair])
    page = check(args, one)
    assert "Receipt failed" in page and "do not match" in page
    assert "Sender -10000000000000000 · Recipient 10000000000000000" in page
    assert "Unexpected sender nonce" not in page and "Unsigned return" not in page
    args, qs, rs = fixture()
    rs[12]["result"] = "0x9"
    write(one, [row for pair in zip(qs, rs, strict=True) for row in pair])
    page = check(args, one)
    assert "Unexpected sender nonce · Before 7 · After 9" in page
    assert "Unexplained change in wei · Sender 0 · Recipient 0" in page
    assert "Unsigned return" not in page
    rs[5]["result"] = "0x0"
    write(one, [row for pair in zip(qs, rs, strict=True) for row in pair])
    assert "cannot cover the maximum debit" in check(args, one)
    args, qs, rs = fixture()
    packet = [qs[0], rs[0], {"local": "status-envelopes", "hash": IN},
              {"raw": RAW_IN, "candidateRaw": None}, qs[2] | {"id": 2}, rs[2] | {"id": 2}]
    for i, method, params, result in [
        (5, "eth_getBlockByNumber", ["finalized", False], {"hash": pin(16), "number": "0x10"}),
        (6, "eth_getBlockByNumber", ["0x10", False], rs[3]["result"]),
        (7, "eth_getTransactionReceipt", [IN], rs[2]["result"]),
    ]:
        packet += [dict(jsonrpc="2.0", id=i, method=method, params=params),
                   dict(jsonrpc="2.0", id=i, result=result)]
    write(one, packet)
    page = check(["--status", *args], one)
    assert "Finalized according to RPC" in page and "No balance evidence" in page
    invalid = subprocess.run([sys.executable, SCRIPT, *args, two],
                             timeout=40, capture_output=True)
    assert invalid.returncode == 1 and not invalid.stdout and b"Recording refused" in invalid.stderr
print("PASS: checked recordings, rendered balances, disagreements, refused input and read-only HTTP")
