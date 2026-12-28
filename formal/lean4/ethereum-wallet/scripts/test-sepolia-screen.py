"""Black-box form tests with the compiled Lean process and no public RPC."""
import http.client
import re
import subprocess
import sys
from pathlib import Path
from urllib.parse import urlsplit

# Fail before exercising the form if an older screen binary is installed.
binary = Path(__file__).resolve().parents[1] / ".lake/build/bin/sepolia-screen"
probe = subprocess.run([binary, "--check-fixtures"], stdin=subprocess.DEVNULL,
                       capture_output=True, timeout=30, check=True)
assert probe.stdout == (b"HACL* Sepolia fixtures passed in both directions, including "
                        b"linked execution, session, renewed consent, simulated submission and refusal checks\n")
assert probe.stderr == (b"EXPERIMENTAL UNDER-REVIEWED CODE - USE WITH CARE - DO NOT CREATE "
                        b"PUBLIC SERVICES USING THIS WITHOUT CAREFUL INDEPENDENT EXPERT REVIEW.\n")
# These CLI and HTTP surfaces must remain limited to the offline demo.
for option in ("--create", "--interactive", "--sign", "--send"):
    denied = subprocess.run([binary, option], stdin=subprocess.DEVNULL,
                            capture_output=True, timeout=5)
    assert denied.returncode == 2 and not denied.stdout and denied.stderr == probe.stderr

server = subprocess.Popen([sys.executable, str(Path(__file__).with_name("sepolia-screen.py"))],
                          stdout=subprocess.PIPE, text=True)
try:
    url = urlsplit(server.stdout.readline().strip())
    assert url.hostname == "127.0.0.1"

    def call(path, body=None, origin=None, status=200):
        conn = http.client.HTTPConnection(url.hostname, url.port, timeout=10)
        headers = {"Content-Type": "application/x-www-form-urlencoded"}
        if origin:
            headers["Origin"] = origin
        conn.request("GET" if body is None else "POST", path, body, headers)
        reply = conn.getresponse()
        page = reply.read().decode()
        conn.close()
        assert reply.status == status, (path, reply.status)
        if status == 200:
            assert "Offline simulation" in page and "0x02f874" not in page
        return page

    data = "to=0x9d8a62f656a8d1615c1294fd71e9cfb3e4855a4f&amount=0.009"

    def review():
        page = call("/review", data)
        assert "Quote at simulated block 16 · Pending nonce 0 · Base fee 1.5 gwei" in page
        assert "Maximum debit 0.009063" in page
        return "ticket=" + re.search("name=ticket value='([a-f0-9]{32})'", page)[1]

    def evidence(page, height, index, source):
        assert "Receipt succeeded" in page and f"Simulated block {height} · Index {index}" in page
        assert "Gas used 21000 at 2.5 gwei · Fee 0.0000525 test ETH" in page
        assert "Burned 0.0000315 · Beneficiary tip 0.000021 test ETH" in page
        assert "Linked block headers" in page
        assert "Execution from " + source + " matched" in page
        assert "Proofs depend on the supplied roots" in page and "/confirm" not in page

    home = call("/")
    assert "Received 0.01" in home and "href='/evidence'" in home
    old = review()
    credit = call("/evidence")
    evidence(credit, 16, 0, "parent accounts")
    assert "0x0cc7ff5716e3af61a50b83250287265ef9bb6a42c439590ad7bce8e2aab0f2b7" in credit
    assert "expired" in call("/confirm", old)
    call("/evidence?file=other", status=404)
    for path in ("/create", "/interactive", "/sign", "/send"):
        call(path, status=404)
        page = call(path, "")
        assert "Check the address" in page and "/confirm" not in page
    call("/confirm", "ticket=wrong", origin="https://example.invalid", status=403)
    call("/review", "x" * 257, status=400)
    assert "Check the address" in call("/review", data + "&amount=1")
    assert "Check the address" in call("/review", data.replace("0.009", "0.01"))
    preview = call("/review", data.replace("0.009", "0.008"))
    assert "Preview only" in preview and "/confirm" not in preview
    old = review()
    assert "Cancelled" in call("/cancel", "")
    assert "expired" in call("/confirm", old)
    old = review()
    assert review() != old
    assert "expired" in call("/confirm", old)
    def sign():
        ticket = review()
        page = call("/confirm", ticket)
        assert "Signed offline" in page and "Simulate submission" in page
        assert "Discard signed transfer" in page and "/confirm" not in page
        assert "Receipt succeeded" not in page and "0.01 test ETH" in page
        assert "0x32464e15162a329c94a245177576d6157448caf01adc4e682e2eb05bb08e44c8" in page
        simulation = "ticket=" + re.search("name=ticket value='([a-f0-9]{32})'", page)[1]
        assert simulation != ticket
        return ticket, simulation

    assert "expired" in call("/simulate", review())
    signed, discarded = sign()
    assert "Signed transfer discarded" in call("/cancel", "")
    assert "expired" in call("/simulate", discarded)
    signed, stale = sign()
    assert "expired" in call("/simulate", signed)
    assert "expired" in call("/simulate", stale)
    signed, stale = sign()
    assert "expired" in call("/confirm", stale)
    assert "expired" in call("/simulate", stale)
    current, simulation = sign()
    done = call("/simulate", simulation)
    assert "0.0009475 test ETH" in done and "Nonce 1" in done and "Nothing was broadcast" in done
    evidence(done, 17, 1, "supplied intermediate state")
    assert "0x32464e15162a329c94a245177576d6157448caf01adc4e682e2eb05bb08e44c8" in done
    assert "expired" in call("/simulate", simulation)
    assert "expired" in call("/confirm", current)
    print("PASS: offline review, signature, discard, separate simulation and replay refusal")
finally:
    server.terminate()
    server.wait(timeout=5)
