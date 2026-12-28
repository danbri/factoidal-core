"""Compiled Lean reader and fake HTTPS peers. No sockets or credentials."""
import json
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

import sepolia_observe as host
from sepolia_fixtures import fixture, witnesses, return_capture, pin, RAW_IN, RAW_OUT, IN, OUT

A, B = "a.invalid", "b.invalid"


def refused(fn):
    try:
        fn()
    except (ValueError, TimeoutError):
        return
    raise AssertionError("accepted invalid input")


class Peer:
    def __init__(self, name, timeout):
        assert timeout == 10 and name in (A, B)
        self.name = name
        self.status = 200
        self.headers = {"Content-Type": "application/json; charset=utf-8"}

    def request(self, method, path, body, headers):
        assert (method, path) == ("POST", "/")
        assert headers["Accept-Encoding"] == "identity"
        expected, self.data = queue[self.name].pop(0)
        assert body == expected, (body, expected)
        seen.append(self.name)
        self.headers["Content-Length"] = str(len(self.data))
        if fault == "redirect":
            self.status = 307
        if fault == "oversize":
            self.headers["Content-Length"] = "513"
        if fault == "truncated":
            self.data = self.data[:-1]
        if fault == "compression":
            self.headers["Content-Encoding"] = "gzip"
        if fault == "multiline":
            self.data = self.data.replace(b"{", b"\n", 1)

    def getresponse(self):
        if fault == "timeout":
            raise TimeoutError
        return self

    def getheader(self, key, default=None):
        return self.headers.get(key, default)

    def read(self, limit):
        return self.data[:limit]

    def close(self):
        closed.append(self.name)


def encoded(item):
    return json.dumps(item, separators=(",", ":")).encode()


def check(mode, hosts, code=0, issue="", reverse=False):
    global seen, closed, queue, fault
    seen, closed, queue, fault = [], [], {}, issue
    for offset, name in enumerate(hosts):
        args, qs, rs = (return_capture() if mode == "return" else
                        {"rpc": fixture, "accounts": witnesses}[mode](reverse))
        for row in qs + rs:
            row["id"] += offset * 100
        if issue == "chain":
            rs[0]["result"] = "0x1"
        if issue == "pending" and name == B:
            rs[2]["result"] = None
            qs, rs = qs[:3], rs[:3]
        queue[name] = [(encoded(q), encoded(r) + b"\r\n") for q, r in zip(qs, rs, strict=True)]
        if issue == "duplicate":
            q, r = queue[name][0]
            queue[name][0] = q, r.replace(b"{", b'{"id":1,', 1)
    fields = args if mode == "rpc" else args[1:]
    with TemporaryDirectory() as tmp, patch.object(host.http.client, "HTTPSConnection", Peer):
        out = Path(tmp) / "capture"
        if code == 1:
            refused(lambda: host.observe(hosts, mode, fields, out))
            assert seen == closed == [A] and not list(Path(tmp).iterdir())
            return
        status, line = host.observe(hosts, mode, fields, out)
        assert status == code and seen == closed and not any(queue.values())
        assert (out.stat().st_mode & 0o777) == 0o700
        replay = subprocess.run([sys.executable, Path(__file__).with_name("sepolia-capture.py"),
                                 *args, *sorted(out.iterdir())], capture_output=True, timeout=35)
        assert replay.returncode == code and replay.stdout == line, replay.stderr
        require_no_change = list(seen)
        refused(lambda: host.observe(hosts, mode, fields, out))
        assert seen == require_no_change
        if len(hosts) == 2:
            assert json.loads(line)["agree"] == (code == 0)


for invalid in ("https://a.invalid", "a.invalid:443", "token@a.invalid", "a.invalid/x",
                "a.invalid?key", "a.invalid\n", "127.0.0.1", "localhost", "a..invalid"):
    refused(lambda: host.check_host(invalid))
for method in ("eth_sendRawTransaction", "eth_sendTransaction", "eth_sign", "personal_sign"):
    line = encoded(dict(jsonrpc="2.0", id=2, method=method, params=[])) + b"\n"
    with patch.object(host.http.client, "HTTPSConnection", Peer):
        refused(lambda: host.post(A, line, 2))
    refused(lambda: host.request_limit(line.replace(b'"method"', b'"method":"eth_getCode","method"'), 2))
for problem in ("timeout", "redirect", "oversize", "truncated", "compression", "multiline", "chain", "duplicate"):
    check("rpc", [A], 1, problem)
check("rpc", [A, B], 2, "pending")
check("accounts", [A, B])
check("accounts", [A, B], reverse=True)
check("return", [A])
print("PASS: offline HTTPS simulation, paired accounts, disagreement, return quote and exact replay")


def tracking(case, offset, reverse):
    fields, qs, rs = fixture(reverse)
    tx, sender, recipient, value = fields
    receipt, block = rs[2]["result"], rs[3]["result"]
    raw = rs[1]["result"]
    calls = []

    def add(method, params, result):
        n = len(calls) + offset + 1
        q = dict(jsonrpc="2.0", id=n, method="eth_" + method, params=params)
        assert raw.encode() not in encoded(q)
        calls.append((encoded(q), encoded(dict(jsonrpc="2.0", id=n, result=result))))

    add("chainId", [], "0xaa36a7")
    if case == "wrong":
        add("getRawTransactionByHash", [tx], RAW_IN if reverse else RAW_OUT)
        return fields, calls
    add("getRawTransactionByHash", [tx], None if case.startswith("empty") else raw)
    if case == "failed":
        receipt["status"] = "0x0"
    if case in ("empty", "empty-pending", "pending", "unknown", "nonce"):
        add("getTransactionReceipt", [tx], None)
        pending = {"hash": tx, "from": sender, "to": recipient, "type": "0x2",
                   "chainId": "0xaa36a7", "nonce": "0x2" if case == "nonce" else "0x0" if reverse else "0x7",
                   "gas": "0x5208", "value": hex(int(value)), "input": "0x", "accessList": [],
                   "maxFeePerGas": "0xb2d05e00", "maxPriorityFeePerGas": "0x3b9aca00",
                   "blockNumber": None, "blockHash": None, "transactionIndex": None}
        add("getTransactionByHash", [tx], None if case in ("empty", "unknown") else pending)
        return fields, calls
    add("getTransactionReceipt", [tx], receipt)
    if case == "empty-receipt":
        return fields, calls
    add("getBlockByNumber", ["finalized", False],
        {"number": "0xf", "hash": pin(15)} if case == "included" else block)
    add("getBlockByNumber", [block["number"], False], block)
    add("getTransactionReceipt", [tx], None if case == "unstable" else receipt)
    return fields, calls


def follow(cases, code, status=None, reverse=False):
    global seen, closed, queue, fault
    seen, closed, queue, fault = [], [], {}, ""
    for i, case in enumerate(cases):
        fields, queue[(A, B)[i]] = tracking(case, i*100, reverse)
    with TemporaryDirectory() as tmp, patch.object(host.http.client, "HTTPSConnection", Peer):
        out = Path(tmp) / "capture"
        if code == 1:
            refused(lambda: host.observe(list(queue), "track", fields, out))
            assert not out.exists() and not any(queue.values()) and seen == closed
            return
        actual, line = host.observe(list(queue), "track", fields, out)
        assert actual == code and seen == closed and not any(queue.values())
        args = ["--track", *fields, *sorted(out.iterdir())]
        replay = subprocess.run([sys.executable, Path(__file__).with_name("sepolia-capture.py"), *args],
                                capture_output=True, timeout=35)
        assert replay.returncode == code and replay.stdout == line
        assert RAW_IN.encode() not in line and RAW_OUT.encode() not in line
        result = json.loads(line)
        if len(cases) == 2:
            assert result["agree"] == (cases[0] == cases[1])
            result = result["first"]
        assert result["observation"] == status
        if cases[0] == "empty":
            assert result["envelopeChecked"] is False and "nonce" not in result and "sender" not in result
            view = runpy.run_path(str(Path(__file__).with_name("sepolia-review.py")))["checked_page"]
            page = view(args)
            assert b"unverified" in page and b"Do not resubmit automatically" in page
            assert fields[1].encode() not in page and fields[2].encode() not in page
        else:
            assert result["nonce"] == ("0" if reverse else "7")
        if cases[0] == "failed":
            assert result["observedSuccess"] is False


follow(["final", "final"], 0, "rpc-finalized")
follow(["pending", "pending"], 2, "pending", True)
follow(["empty"], 2, "unknown", True)
follow(["unknown"], 2, "unknown")
follow(["unstable"], 2, "unstable")
follow(["failed"], 2, "rpc-finalized")
follow(["included"], 2, "included")
follow(["final", "empty"], 2, "rpc-finalized", True)
for case in ("wrong", "empty-pending", "empty-receipt", "nonce"):
    follow([case], 1)
for n, method, params in [(2, "eth_getRawTransactionByHash", [OUT]), (3, "eth_getTransactionReceipt", [RAW_IN]),
                          (4, "eth_sendRawTransaction", [RAW_IN]), (5, "eth_getBlockByNumber", ["latest", False]),
                          (5, "eth_getBlockByNumber", ["0x10", True])]:
    refused(lambda: host.track_request(encoded(dict(method=method, params=params)), n, IN))
print("PASS: hash-only tracking, verified pending and inclusion, absent bytes, refusals and two providers")


def journey(hosts, fault_case=""):
    """Feed the same unedited HTTPS captures to Lean, Foafnaut and EthereumJS."""
    from sepolia_fixtures import ALICE, BOB, VECTORS
    global seen, closed, queue, fault
    seen, closed, queue, fault = [], [], {}, ""
    fields = [IN, ALICE, BOB, "10000000000000000", OUT, "9000000000000000"]
    saved = {}
    for i, name in enumerate(hosts):
        queue[name] = []
        for leg, suffix in [("first", "in"), ("second", "out")]:
            data = (VECTORS / f"sepolia-{leg}.jsonl").read_bytes()
            rows = [json.loads(s) for s in data.splitlines()[:38]]
            for row in rows:
                row["id"] += 100 * i
            if name == B and leg == "second":
                if fault_case == "chain":
                    rows[1]["result"] = "0x1"
                if fault_case == "header":
                    rows[7]["result"]["timestamp"] = "0x65000001"
                if fault_case == "missing":
                    rows[5]["result"] = None
                if fault_case == "proof":
                    rows[-1]["result"]["balance"] = "0x1"
                if fault_case == "fork":
                    from sepolia_headers import complete
                    block = rows[7]["result"]
                    old = block["hash"]
                    block["timestamp"] = "0x65000018"
                    complete(block, block["parentHash"], ["0xc180", RAW_OUT], True)
                    assert old != block["hash"]
                    rows = json.loads(json.dumps(rows).replace(old, block["hash"]))
            pairs = [(encoded(q), encoded(r)) for q, r in zip(rows[::2], rows[1::2], strict=True)]
            queue[name].extend(pairs)
            saved[f"{i+1}-{suffix}.jsonl"] = b"".join(q + b"\n" + r + b"\n" for q, r in pairs)
    with TemporaryDirectory() as tmp, patch.object(host.http.client, "HTTPSConnection", Peer):
        out = Path(tmp) / "round-trip"
        if fault_case in ("chain", "header", "missing", "proof"):
            refused(lambda: host.observe(hosts, "journey", fields, out))
            assert seen == closed and len(seen) > 57 and not list(Path(tmp).iterdir())
            return
        code, line = host.observe(hosts, "journey", fields, out)
        assert seen == closed == [name for name in hosts for _ in range(38)]
        assert not any(queue.values()) and code == (2 if fault_case else 0)
        assert {p.name: p.read_bytes() for p in out.iterdir()} == saved
        paths = [out / key for key in saved]
        args = ["--linked", "--journey", *fields, *paths]
        here = Path(__file__).parent
        replay = subprocess.run([sys.executable, here / "sepolia-capture.py", *args],
                                capture_output=True, timeout=35)
        assert replay.returncode == code and replay.stdout == line
        view = runpy.run_path(str(here / "sepolia-review.py"))["checked_page"]
        page = view(args)
        assert b"Unsigned return" not in page
        assert page.count(b"recomputed both block hashes") == (4 if fault_case else 2)
        oracle = subprocess.run(["node", here / "differential/sepolia-journey.mjs", *fields, *paths],
                                capture_output=True, timeout=50)
        if fault_case:
            assert b"Recordings disagree" in page and not json.loads(line)["agree"]
            summary = page.split(b"<h2>Recording 1</h2>")[0]
            assert "Bob to Alice · Different inclusion blocks".encode() in summary
            assert b"Alice to Bob" not in summary
            for key in ("first", "second"):
                assert json.loads(line)[key]["returned"]["block"]["hash"].encode() in summary
            assert oracle.returncode == 1 and not oracle.stdout
        else:
            assert b"Combined fees 0.000105" in page and oracle.returncode == 0
            assert b"Different inclusion blocks" not in page
            report = json.loads(line)
            assert json.loads(oracle.stdout)["matched"]
            if len(hosts) == 2:
                assert report["agree"] and report["first"] == report["second"]
                report = report["first"]
            assert report["received"]["hash"] == IN and report["returned"]["hash"] == OUT


journey([A])
for issue in ("", "chain", "header", "missing", "proof", "fork"):
    journey([A, B], issue)
print("PASS: paired read-only collection, exact replay, viewer, EthereumJS and disputed return")
