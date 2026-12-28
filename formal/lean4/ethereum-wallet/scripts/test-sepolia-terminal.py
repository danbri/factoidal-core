"""Exercise real TTY reads against public fixtures and an in-memory peer only."""
import http.client
import os
from pathlib import Path
import pty
import re
import select
import signal
import subprocess
import sys
import time

from sepolia_fixtures import ALICE, BOB, OUT, RAW_OUT

ROOT = Path(__file__).resolve().parents[1]
HOST = [sys.executable, str(ROOT / "scripts/sepolia-screen.py"), "--terminal-fixture"]
BINARY = [str(ROOT / ".lake/build/bin/sepolia-screen"), "--terminal-fixture"]
DIGEST = "0x14390644d016a1fb5c87e7745b8fbb3f44ddb48c5cfa7ffedec6acbae21c51fd"
for cmd in (HOST, BINARY):
    rejected = subprocess.run(cmd, input=b"yes\n", capture_output=True, timeout=5)
    assert rejected.returncode and not rejected.stdout and b"Type " not in rejected.stderr

pid, tty = pty.fork()
if not pid:
    os.execv(sys.executable, HOST)


def until(pattern):
    buf = b""
    deadline = time.monotonic() + 25
    while len(buf) < 8192:
        if not select.select([tty], [], [], max(deadline - time.monotonic(), 0))[0]:
            raise TimeoutError("fixture prompt")
        chunk = os.read(tty, 2048)
        assert chunk
        buf += chunk
        m = re.search(pattern, buf)
        if m:
            assert RAW_OUT.encode() not in buf
            return buf, m[1]
    raise ValueError("oversized prompt")


def request(path, body):
    conn = http.client.HTTPConnection("127.0.0.1", port, timeout=30)
    conn.request("POST", path, body, {"Content-Type": "application/x-www-form-urlencoded"})
    return conn


def response(conn):
    result = conn.getresponse()
    page = result.read().decode()
    conn.close()
    assert result.status == 200 and "launch terminal" in page
    assert RAW_OUT not in page and "TEST SIGN" not in page and "TEST SIMULATE" not in page
    return page


def ticket(page):
    return "ticket=" + re.search("name=ticket value='([0-9a-f]{32})'", page)[1]


def review():
    return ticket(response(request("/review", f"to={ALICE}&amount=0.009")))


def decide(path, token, action, digest, answer=None):
    conn = request(path, token)
    text, line = until(rb"Type (TEST [A-Z]+ SEPOLIA [a-f0-9]{8} 16 [a-f0-9]{8}) to proceed")
    assert line.startswith(f"TEST {action} SEPOLIA {digest[-8:]} 16 ".encode())
    for expected in ["OFFLINE REHEARSAL", BOB, ALICE, digest, "Value in wei 9000000000000000",
                     "Nonce 0", "Estimated fee in wei 52500000000000",
                     "Maximum debit in wei 9063000000000000", "RPC-supplied block 16"]:
        assert expected.encode() in text
    os.write(tty, (line if answer is None else answer) + b"\n")
    page = response(conn)
    assert line.decode() not in page
    return page, line


try:
    _, number = until(rb"http://127\.0\.0\.1:(\d+)/")
    port = int(number)
    # A form cannot append a terminal response to the ticket.
    assert "expired" in response(request("/confirm", review() + "&answer=yes"))
    page, old = decide("/confirm", review(), "SIGN", DIGEST, b"cancel")
    assert "signature refused" in page
    page, fresh = decide("/confirm", review(), "SIGN", DIGEST, old)
    assert fresh != old and "signature refused" in page
    page, signed = decide("/confirm", review(), "SIGN", DIGEST)
    assert "Signed offline" in page
    refused, _ = decide("/simulate", ticket(page), "SIMULATE", OUT, signed)
    assert "expired or refused" in refused and "Receipt succeeded" not in refused
    assert "expired" in response(request("/simulate", ticket(page)))
    page, _ = decide("/confirm", review(), "SIGN", DIGEST)
    done, _ = decide("/simulate", ticket(page), "SIMULATE", OUT)
    assert "Receipt succeeded" in done and "Nothing was broadcast" in done
    assert "0.0009475 test ETH" in done and "Nonce 1" in done
    print("PASS: TTY-only fixture approvals, cancellation, stale and cross-stage refusals")
finally:
    try:
        os.killpg(pid, signal.SIGTERM)
    except ProcessLookupError:
        pass
    os.close(tty)
    os.waitpid(pid, 0)
