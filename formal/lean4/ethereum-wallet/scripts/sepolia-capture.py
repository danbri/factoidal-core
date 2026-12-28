"""Replay one or two offline captures. No network, keys or signing.

Usage: python3 scripts/sepolia-capture.py [--accounts|--proofs|--header-proofs|--execute|--status|--track] HASH SENDER RECIPIENT WEI CAPTURE [OTHER]
For --return insert RETURN_WEI TIP_CAP_WEI FEE_CAP_WEI before HASH.
Prefix account, proof, execution, return or journey modes with --linked to check both header hashes.
For --journey [--proofs|--header-proofs|--execute] use IN_HASH ALICE BOB IN_WEI OUT_HASH OUT_WEI IN1 OUT1 [IN2 OUT2].
Immediately before --journey, --reviewed SIGNING_HASH checks the return against an unsigned preview.
Each capture alternates exact request and response lines (UTF-8, LF).
The second capture uses request IDs starting at 101. Do not rewrite the
requests or parse and reserialise the responses before checking them.
"""
from pathlib import Path
import struct
import subprocess
import sys

BINARY = Path(__file__).resolve().parents[1] / ".lake/build/bin/sepolia-replay"


LIMITS = {None: 15, "--accounts": 19, "--proofs": 20, "--header-proofs": 20, "--execute": 21, "--status": 9, "--track": 6, "--return": 28,
          "--journey": 19}


def replay(fields, captures, flag, linked=False, leg=None, reviewed=None):
    wire = bytearray()
    expected = []
    width = 2 if flag == "--journey" else 1
    for index, path in enumerate(captures):
        if index % width:
            expected.append(b'{"direction":2}\n')
        elif index:
            expected.append(b'{"capture":2}\n')
        with open(path, "rb") as source:
            for _ in range(LIMITS[leg or flag]):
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
    mode = ["--compare"] if len(captures) == 2 * width else []
    if leg:
        mode.insert(0, leg)
    if flag:
        mode.insert(0, flag)
    if reviewed is not None:
        mode[:0] = ["--reviewed", reviewed]
    if linked:
        mode.insert(0, "--linked")
    proc = subprocess.run([BINARY, *mode, *fields], input=wire, capture_output=True, timeout=30)
    lines = proc.stdout.splitlines(keepends=True)
    if proc.returncode not in (0, 2) or not lines:
        raise ValueError("invalid transfer or response")
    if lines[:-1] != expected:
        raise ValueError("capture request differs from the generated request")
    sys.stdout.buffer.write(lines[-1])
    return proc.returncode


if __name__ == "__main__":
    linked = sys.argv[1:2] == ["--linked"]
    if linked:
        sys.argv.pop(1)
    reviewed = None
    if sys.argv[1:2] == ["--reviewed"]:
        if sys.argv[3:4] != ["--journey"]:
            sys.exit(__doc__)
        reviewed = sys.argv[2]
        del sys.argv[1:3]
    flag = sys.argv.pop(1) if len(sys.argv) > 1 and sys.argv[1] in LIMITS else None
    leg = None
    if flag == "--journey" and len(sys.argv) > 1 and sys.argv[1] in (
            "--accounts", "--proofs", "--header-proofs", "--execute"):
        leg = sys.argv.pop(1)
    end = {"--return": 8, "--journey": 7}.get(flag, 5)
    width = 2 if flag == "--journey" else 1
    if len(sys.argv) not in (end + width, end + 2 * width):
        sys.exit(__doc__)
    try:
        sys.exit(replay(sys.argv[1:end], sys.argv[end:], flag, linked, leg, reviewed))
    except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
        sys.exit(str(exc) if isinstance(exc, ValueError) else "could not read or replay capture")
