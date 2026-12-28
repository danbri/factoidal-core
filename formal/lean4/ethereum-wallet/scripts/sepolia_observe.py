"""Linux read-only host for sepolia-replay. No wallet access or submission."""
import argparse
import http.client
import json
import os
from pathlib import Path
import re
import signal
import struct
import subprocess
import sys
import tempfile

BINARY = Path(__file__).resolve().parents[1] / ".lake/build/bin/sepolia-replay"
LIMIT = {
    "eth_chainId": 512, "eth_getRawTransactionByHash": 2048,
    "eth_getTransactionByHash": 8192, "eth_getTransactionReceipt": 8192, "eth_getBlockByHash": 262144,
    "eth_getBlockByNumber": 262144, "eth_getBalance": 512,
    "eth_getTransactionCount": 512, "eth_getCode": 512, "eth_getProof": 131072,
}
# Maximum calls per leg and number of expected fields.
MODES = {"track": (6, 4), "rpc": (15, 4), "accounts": (19, 4), "return": (28, 7),
         "journey": (19, 6)}
WARNING = ("EXPERIMENTAL UNDER-REVIEWED CODE - USE WITH CARE - DO NOT CREATE PUBLIC "
           "SERVICES USING THIS WITHOUT CAREFUL INDEPENDENT EXPERT REVIEW.")


def require(ok):
    if not ok:
        raise ValueError("observation refused")


def check_host(name):
    # No URL, credentials, port, path, query or environment proxy.
    require(0 < len(name) <= 253 and "." in name and name.split(".")[-1].isalpha())
    for label in name.split("."):
        require(re.fullmatch(r"[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?", label))


def post(host, line, expected_id):
    limit = request_limit(line, expected_id)
    check_host(host)
    connection = http.client.HTTPSConnection(host, timeout=10)
    try:
        connection.request("POST", "/", body=line[:-1], headers={
            "Content-Type": "application/json", "Accept": "application/json",
            "Accept-Encoding": "identity", "Connection": "close"})
        response = connection.getresponse()
        require(response.status == 200 and response.getheader("Content-Encoding", "identity") == "identity")
        require(response.getheader("Content-Type", "").split(";")[0].strip().lower() == "application/json")
        length = response.getheader("Content-Length")
        if length is not None:
            require(length.isascii() and length.isdecimal() and 0 < int(length) <= limit
                    and response.getheader("Transfer-Encoding") is None)
        body = response.read(limit + 1)
        require(0 < len(body) <= limit and (length is None or len(body) == int(length)))
        # Preserve response bytes and duplicate keys in the JSONL recording.
        body = body.rstrip(b"\r\n")
        require(body and b"\n" not in body and b"\r" not in body)
        return body
    finally:
        connection.close()


def request_limit(line, expected_id):
    require(len(line) <= 1024 and line.endswith(b"\n"))
    q = json.loads(line)
    require(isinstance(q, dict) and list(q) == ["jsonrpc", "id", "method", "params"])
    require(q["jsonrpc"] == "2.0" and type(q["id"]) is int and q["id"] == expected_id)
    require(isinstance(q["params"], list) and q["method"] in LIMIT)
    require((expected_id % 100 == 1) == (q["method"] == "eth_chainId"))
    require(json.dumps(q, separators=(",", ":")).encode() + b"\n" == line)
    return LIMIT[q["method"]]


def track_request(line, n, target):
    # Only the public hash and two block selectors can leave this mode.
    require(len(line) <= 1024 and re.fullmatch(r"0x[0-9a-fA-F]{64}", target))
    q = json.loads(line)
    require(isinstance(q, dict))
    method, params = q.get("method"), q.get("params")
    require(isinstance(params, list))
    if n == 1:
        require(method == "eth_chainId" and params == [])
    elif n == 4 and method == "eth_getBlockByNumber":
        require(params == ["finalized", False] and params[1] is False)
    elif n == 5:
        require(method == "eth_getBlockByNumber" and len(params) == 2 and params[1] is False
                and isinstance(params[0], str) and re.fullmatch("0x(?:0|[1-9a-f][0-9a-f]{0,15})", params[0]))
    else:
        methods = {2: "eth_getRawTransactionByHash", 3: "eth_getTransactionReceipt",
                   4: "eth_getTransactionByHash", 6: "eth_getTransactionReceipt"}
        require(n in methods and method == methods[n] and params == [target.lower()])


def drive(hosts, mode, fields, files):
    count, arity = MODES[mode]
    require(len(fields) == arity and all(not f.startswith("-") for f in fields))
    args = [] if mode == "rpc" else ["--" + mode]
    paired = mode == "journey"
    if paired:
        args.insert(0, "--linked")
    if len(hosts) == 2:
        args.append("--compare")
    with subprocess.Popen([BINARY, *args, *fields], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, stderr=subprocess.DEVNULL) as proc:
        try:
            index = leg = n = 0
            while True:
                line = proc.stdout.readline(65537)
                require(line.endswith(b"\n") and len(line) <= 65536)
                if line == b'{"direction":2}\n':
                    require(paired and leg == 0 and n == count)
                    leg, n = 1, 0
                    continue
                if line == b'{"capture":2}\n':
                    require(len(hosts) == 2 and index == 0 and n > 0)
                    require(not paired or (leg == 1 and n == count))
                    index, leg, n = 1, 0, 0
                    continue
                if not line.startswith(b'{"jsonrpc":'):
                    require(index + 1 == len(hosts) and n > 0)
                    require(not paired or (leg == 1 and n == count))
                    proc.stdin.close()
                    code = proc.wait(timeout=5)
                    require(code in (0, 2) and not proc.stdout.read(1))
                    return code, line
                n += 1
                require(n <= count)
                if mode == "track":
                    track_request(line, n, fields[0])
                if paired and n in (2, 3):
                    track_request(line, n, fields[4 if leg else 0])
                reply = post(hosts[index], line, 100 * index + n)
                files[index, leg].write(line + reply + b"\n")
                proc.stdin.write(struct.pack(">I", len(reply)) + reply)
                proc.stdin.flush()
        finally:
            if proc.poll() is None:
                proc.kill()


def expired(*_):
    raise TimeoutError("observation deadline")


def observe(hosts, mode, fields, directory):
    require(not directory.exists() and not directory.is_symlink())
    require(len(hosts) in (1, 2) and len(set(hosts)) == len(hosts))
    for host in hosts:
        check_host(host)
    # Linux standalone process only. Cap the entire run, including slow reads.
    signal.signal(signal.SIGALRM, expired)
    signal.alarm(180)
    try:
        with tempfile.TemporaryDirectory(dir=directory.parent) as tmp:
            files = {}
            try:
                for i in range(len(hosts)):
                    suffixes = ("-in", "-out") if mode == "journey" else ("",)
                    for leg, suffix in enumerate(suffixes):
                        files[i, leg] = (Path(tmp) / f"{i+1}{suffix}.jsonl").open("xb")
                result = drive(hosts, mode, fields, files)
            finally:
                for f in files.values():
                    f.close()
            # Publish only complete captures. Never overwrite existing evidence.
            directory.mkdir(mode=0o700)
            for f in files.values():
                os.link(f.name, directory / Path(f.name).name)
            return result
    finally:
        signal.alarm(0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--read-sepolia", required=True, action="store_true")
    parser.add_argument("--host", action="append", required=True)
    parser.add_argument("directory", type=Path)
    parser.add_argument("mode", choices=MODES)
    parser.add_argument("fields", nargs="+")
    args = parser.parse_args()
    print(WARNING, file=sys.stderr)
    try:
        code, line = observe(args.host, args.mode, args.fields, args.directory)
    except (ValueError, OSError, http.client.HTTPException, subprocess.SubprocessError):
        sys.exit("Sepolia observation refused or incomplete")
    sys.stdout.buffer.write(line)
    return code


if __name__ == "__main__":
    sys.exit(main())
