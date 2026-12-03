#!/usr/bin/env python3
"""A small WebDriver client for the iPhone test app's endpoint over Wi-Fi
(https://github.com/danbri/factoidal-core/issues/1386, BubblePopView: remote debugging and automation).

Start the app with `-BubblePopDangerouslyEnableWebDriverOverNetwork CLIENT` (CLIENT: this Mac's
address on the same Wi-Fi network). The app prints one line
{"bubblepopWebDriver":{"mode":"network","address":A,"port":P,"client":C,"secret":S}}. Give that
line (or the console log that has it) with --log, or give --address, --port and --secret.

    python3 tools/ios/wd.py --log console.txt status
    python3 tools/ios/wd.py --log console.txt new-session
    python3 tools/ios/wd.py --log console.txt --session ID title
    python3 tools/ios/wd.py --log console.txt --session ID tap 201 389
    python3 tools/ios/wd.py --log console.txt --session ID screenshot out.png
    python3 tools/ios/wd.py --log console.txt --session ID navigate URL

HTTP in clear text: the secret and the page's answers can be read by a device that can capture
the network's traffic. Use it only on a network where each device is trusted.
Prints the JSON answer; exits 1 when the status is not 200.
"""
import argparse
import base64
import ipaddress
import json
import sys
import urllib.error
import urllib.request

LINE_KEY = "bubblepopWebDriver"


def endpoint_from_log(text):
    """The last {"bubblepopWebDriver":{... "secret" ...}} line of a console log, as a dict with
    address, port and secret; None when there is none."""
    found = None
    for line in text.splitlines():
        start = line.find('{"%s"' % LINE_KEY)
        if start < 0:
            continue
        try:
            value = json.loads(line[start:])[LINE_KEY]
        except (ValueError, KeyError, TypeError):
            continue
        if isinstance(value, dict) and all(k in value for k in ("address", "port", "secret")):
            found = value
    return found


def check_address(address):
    """The endpoint's address must be one IPv4 address, never the wildcard address."""
    ip = ipaddress.IPv4Address(address)
    if ip.is_unspecified:
        raise ValueError("0.0.0.0 is not an endpoint address")
    return str(ip)


def url(address, port, secret, path):
    """http://ADDRESS:PORT/SECRET/PATH (the gate reads the secret as the first segment)."""
    return "http://%s:%d/%s/%s" % (check_address(address), int(port), secret, path.lstrip("/"))


def call(address, port, secret, method, path, body=None, timeout=35.0):
    """(status, JSON answer). No Origin header is sent (the gate refuses one)."""
    data = None if body is None else json.dumps(body).encode()
    request = urllib.request.Request(url(address, port, secret, path), data=data, method=method)
    if data is not None:
        request.add_header("Content-Type", "application/json; charset=utf-8")
    try:
        with urllib.request.urlopen(request, timeout=timeout) as response:
            return response.status, json.loads(response.read() or b"null")
    except urllib.error.HTTPError as e:
        raw = e.read()
        try:
            return e.code, json.loads(raw or b"null")
        except ValueError:
            return e.code, {"raw": raw.decode("utf-8", "replace")}


def tap_actions(x, y):
    """Perform Actions for one touch tap at (x, y), CSS pixels of the viewport."""
    return {"actions": [{"type": "pointer", "id": "touch1", "parameters": {"pointerType": "touch"},
                         "actions": [{"type": "pointerMove", "x": x, "y": y, "origin": "viewport"},
                                     {"type": "pointerDown", "button": 0},
                                     {"type": "pointerUp", "button": 0}]}]}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--log", help="a console log with the bubblepopWebDriver line ('-': standard input)")
    ap.add_argument("--address")
    ap.add_argument("--port", type=int)
    ap.add_argument("--secret")
    ap.add_argument("--session", help="the WebDriver session id (from new-session)")
    ap.add_argument("command", choices=["status", "new-session", "title", "url", "source", "tap",
                                        "screenshot", "navigate", "delete-session"])
    ap.add_argument("args", nargs="*")
    a = ap.parse_args(argv)
    found = {}
    if a.log:
        text = sys.stdin.read() if a.log == "-" else open(a.log, encoding="utf-8", errors="replace").read()
        found = endpoint_from_log(text) or {}
        if not found:
            sys.exit("wd.py: no %s line with address, port and secret in the log" % LINE_KEY)
    address = a.address or found.get("address")
    port = a.port or found.get("port")
    secret = a.secret or found.get("secret")
    if not (address and port and secret):
        sys.exit("wd.py: give --log, or --address, --port and --secret")
    session = a.session
    needs = {"title", "url", "source", "tap", "screenshot", "navigate", "delete-session"}
    if a.command in needs and not session:
        sys.exit("wd.py: %s needs --session" % a.command)
    s = "session/%s/" % session if session else ""
    if a.command == "status":
        status, answer = call(address, port, secret, "GET", "status")
    elif a.command == "new-session":
        status, answer = call(address, port, secret, "POST", "session", {"capabilities": {}})
    elif a.command in ("title", "url", "source"):
        status, answer = call(address, port, secret, "GET", s + a.command)
    elif a.command == "tap":
        x, y = (int(v) for v in a.args[:2])
        status, answer = call(address, port, secret, "POST", s + "actions", tap_actions(x, y))
    elif a.command == "navigate":
        status, answer = call(address, port, secret, "POST", s + "url", {"url": a.args[0]})
    elif a.command == "delete-session":
        status, answer = call(address, port, secret, "DELETE", "session/%s" % session)
    else:
        status, answer = call(address, port, secret, "GET", s + "screenshot")
        if status == 200 and a.args:
            with open(a.args[0], "wb") as f:
                f.write(base64.b64decode(answer["value"]))
            answer = {"value": "written %s" % a.args[0]}
    print(json.dumps({"status": status, "answer": answer})[:4000])
    return 0 if status == 200 else 1


if __name__ == "__main__":
    sys.exit(main())
