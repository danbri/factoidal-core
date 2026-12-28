"""Replay one or two offline captures. No network, keys or signing.

Usage: python3 scripts/sepolia-capture.py [--accounts|--proofs|--execute|--status] HASH SENDER RECIPIENT WEI CAPTURE [OTHER]
For --return insert RETURN_WEI TIP_CAP_WEI FEE_CAP_WEI before HASH.
Each capture alternates exact request and response lines (UTF-8, LF).
The second capture uses request IDs starting at 101. Do not rewrite the
requests or parse and reserialise the responses before checking them.
"""
from pathlib import Path
import struct
import subprocess
import sys

BINARY = Path(__file__).resolve().parents[1] / ".lake/build/bin/sepolia-replay"


LIMITS = {None: 15, "--accounts": 19, "--proofs": 20, "--execute": 21, "--status": 9, "--return": 28}


def replay(fields, captures, flag):
    wire = bytearray()
    expected = []
    for index, path in enumerate(captures):
        if index:
            expected.append(b'{"capture":2}\n')
        with open(path, "rb") as source:
            for _ in range(LIMITS[flag]):
                request = source.readline(1025)
                if not request:
                    break
                reply = source.readline(262146)
                if (not request.endswith(b"\n") or not reply.endswith(b"\n")
                        or len(request) > 1024 or len(reply) > 262145):
                    raise ValueError("invalid or oversized capture line")
                expected.append(request)
                wire.extend(struct.pack(">I", len(reply) - 1))
                wire.extend(reply[:-1])
            if source.read(1):
                raise ValueError("extra capture data")
    mode = ["--compare"] if len(captures) == 2 else []
    if flag:
        mode.insert(0, flag)
    proc = subprocess.run([BINARY, *mode, *fields], input=wire, capture_output=True, timeout=30)
    lines = proc.stdout.splitlines(keepends=True)
    if proc.returncode not in (0, 2) or not lines:
        raise ValueError("invalid transfer or response")
    if lines[:-1] != expected:
        raise ValueError("capture request differs from the generated request")
    sys.stdout.buffer.write(lines[-1])
    return proc.returncode


if __name__ == "__main__":
    flag = sys.argv.pop(1) if len(sys.argv) > 1 and sys.argv[1] in LIMITS else None
    end = 8 if flag == "--return" else 5
    if len(sys.argv) not in (end + 1, end + 2):
        sys.exit("expected HASH SENDER RECIPIENT WEI CAPTURE [OTHER]")
    try:
        sys.exit(replay(sys.argv[1:end], sys.argv[end:], flag))
    except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
        sys.exit(str(exc) if isinstance(exc, ValueError) else "could not read or replay capture")
