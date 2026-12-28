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
                       stdout=subprocess.PIPE, timeout=30, check=True)
assert b"HACL* Sepolia fixtures passed" in probe.stdout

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
        assert "Maximum debit 0.009063" in page
        return "ticket=" + re.search("name=ticket value='([a-f0-9]{32})'", page)[1]

    assert "Received 0.01" in call("/")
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
    current = review()
    done = call("/confirm", current)
    assert "0.0009475 test ETH" in done and "Nonce 1" in done and "Nothing was broadcast" in done
    assert "expired" in call("/confirm", current)
    print("PASS: offline review, edits, cancellation, stale and replayed tickets, signed return")
finally:
    server.terminate()
    server.wait(timeout=5)
