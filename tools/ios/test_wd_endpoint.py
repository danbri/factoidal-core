#!/usr/bin/env python3
"""Tests of the iPhone test app's WebDriver endpoint over Wi-Fi
(https://github.com/danbri/factoidal-core/issues/1386, BubblePopView: remote debugging and automation).

    python3 tools/ios/test_wd_endpoint.py
    python3 tools/ios/test_wd_endpoint.py --lib labs/demos/foafnaut/.build/web-render/engines/libweb-render.so
    python3 tools/ios/test_wd_endpoint.py --phone-log console.txt     (the app runs with the endpoint on)

Always: tools/ios/wd.py (the line of the console log, the URL, no wildcard address, the tap).
With --lib (Linux, the native engine library): the engine's gate in the network mode, through the
ops that the view host sends (actions `webdriverStart` and `webdriver` of the script session, as
tools/ios/wd-listener builds them): the start refusals, the secret, the client address, Origin,
and the lock after 16 refused requests (a device that is not the client can lock the endpoint;
section 5.2 of docs/designissues/2026-12-03-remote-debugging-for-bubblepopview.md).
With --phone-log: live requests to the app over Wi-Fi, from this machine (the client).

Expected failures name issue 1386: they print XFAIL, and the run fails when one passes (then make
it a real check). Prints "N pass, M fail, K expected failures (out of T)"; exits 1 on a failure.
"""
import argparse
import importlib.util
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import wd  # noqa: E402

ISSUE = "https://github.com/danbri/factoidal-core/issues/1386"
RESULTS = []  # "pass", "fail", "xfail"
# Example addresses (private, RFC 1918) and a documentation address (RFC 5737); none is a real machine.
PHONE, MAC, OTHER, PUBLIC = "192.168.1.30", "192.168.1.20", "192.168.1.21", "203.0.113.5"
PORT = 4444


def check(name, ok, detail=""):
    RESULTS.append("pass" if ok else "fail")
    print(("PASS " if ok else "FAIL ") + name + ("" if ok else "  " + detail))


def expected_failure(name, passed, detail=""):
    """A shortfall of issue 1386: XFAIL while it fails; FAIL when it passes."""
    if passed:
        RESULTS.append("fail")
        print("FAIL unexpected pass: %s: make it a real check (%s)" % (name, ISSUE))
    else:
        RESULTS.append("xfail")
        print("XFAIL %s (%s)%s" % (name, ISSUE, ("  " + detail) if detail else ""))


def client_cases():
    log = 'noise\n2026-12-03 {"bubblepopWebDriver":{"warning":"x"}}\n' \
          '{"bubblepopWebDriver":{"mode":"network","address":"%s","port":%d,"client":"%s","secret":"%s"}}\n' \
          % (PHONE, PORT, MAC, "a" * 32)
    found = wd.endpoint_from_log(log)
    check("wd.py reads the endpoint line of a console log (and skips the warning line)",
          found and found["address"] == PHONE and found["port"] == PORT and found["secret"] == "a" * 32, str(found))
    check("wd.py finds no endpoint in a log without the line", wd.endpoint_from_log("{\"bubblepopTouch\":1}") is None)
    check("wd.py URL: the secret is the first path segment",
          wd.url(PHONE, PORT, "s3", "/session/1/title") == "http://%s:%d/s3/session/1/title" % (PHONE, PORT))
    try:
        wd.url("0.0.0.0", PORT, "s", "status")
        refused = False
    except ValueError:
        refused = True
    check("wd.py refuses the wildcard address", refused)
    pointer = wd.tap_actions(10, 20)["actions"][0]
    check("wd.py tap is a touch pointer: move, down, up",
          pointer["parameters"]["pointerType"] == "touch" and [s["type"] for s in pointer["actions"]] ==
          ["pointerMove", "pointerDown", "pointerUp"], json.dumps(pointer))


def engine_cases(lib_path):
    spec = importlib.util.spec_from_file_location("replay_frame_loop", os.path.join(HERE, "replay-frame-loop.py"))
    replay = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(replay)
    lib = replay.load(lib_path)

    def op(session, request):
        answer, _ = replay.query(lib, session, b"", request, 402, 778)
        return answer or {}

    def start(session, address, client, port=PORT):
        request = {"op": "scriptSession", "action": "webdriverStart", "session": 1, "address": address,
                   "port": port, "platform": "ios", "dangerouslyEnable": True}
        if client is not None:
            request.update({"dangerouslyEnableNetwork": True, "client": client})
        return op(session, request)

    def get(session, secret, path, peer=MAC, host="%s:%d" % (PHONE, PORT), origin=None):
        request = {"op": "scriptSession", "action": "webdriver", "session": 1, "method": "GET",
                   "path": "/%s/%s" % (secret, path), "host": host, "peer": peer, "body": ""}
        if origin is not None:
            request["origin"] = origin
        return op(session, request)

    for address, client, why in [("127.0.0.1", MAC, "a loopback address in the network mode"),
                                 ("0.0.0.0", MAC, "the wildcard address"),
                                 (PUBLIC, MAC, "an address that is not private"),
                                 (PHONE, PUBLIC, "a client that is not private")]:
        s = lib.web_session_new()
        answer = start(s, address, client)
        check("network mode refuses " + why, "secret" not in answer and "error" in answer, json.dumps(answer)[:300])
    s = lib.web_session_new()
    answer = start(s, PHONE, None)
    check("without dangerouslyEnableNetwork a private address is refused (loopback mode)",
          "secret" not in answer, json.dumps(answer)[:300])

    s = lib.web_session_new()
    answer = start(s, PHONE, MAC)
    secret = answer.get("secret", "")
    check("network mode starts with a private address and client; the secret is 32 hex digits",
          len(secret) == 32 and all(c in "0123456789abcdef" for c in secret), json.dumps(answer)[:300])
    if not secret:
        return
    ok = get(s, secret, "status")
    check("the client with the secret and Host gets 200 for /status", ok.get("status") == 200, json.dumps(ok)[:300])
    other = get(s, secret, "status", peer=OTHER)
    check("another peer with the secret is refused", other.get("status") not in (None, 200), json.dumps(other)[:300])
    origin = get(s, secret, "status", origin="http://192.168.1.40")
    check("a request with Origin is refused", origin.get("status") not in (None, 200), json.dumps(origin)[:300])
    host = get(s, secret, "status", host="127.0.0.1:%d" % PORT)
    check("a Host that is not the bound address is refused", host.get("status") not in (None, 200), json.dumps(host)[:300])
    wrong = get(s, "0" * 32, "status")
    check("a wrong secret is refused", wrong.get("status") not in (None, 200), json.dumps(wrong)[:300])
    check("the client still gets 200 after 4 refusals", get(s, secret, "status").get("status") == 200)

    # Perform Actions and Release Actions go to the engine's input path (issue 1547); this session
    # has no page, so they answer "no such window". Take Screenshot answers "unsupported operation"
    # (issue 1386): the endpoint does not yet have the host's frame. It passes when it answers 200.
    s = lib.web_session_new()
    secret = start(s, PHONE, MAC).get("secret", "")

    def call(method, path, body=""):
        request = {"op": "scriptSession", "action": "webdriver", "session": 1, "method": method,
                   "path": "/%s/%s" % (secret, path), "host": "%s:%d" % (PHONE, PORT), "peer": MAC, "body": body}
        return op(s, request)

    made = call("POST", "session", json.dumps({"capabilities": {}}))
    try:
        sid = json.loads(made.get("body", "{}")).get("value", {}).get("sessionId")
    except ValueError:
        sid = None
    check("a WebDriver session starts (POST /session)", made.get("status") == 200 and bool(sid), json.dumps(made)[:300])
    if sid:
        for name, method, path, body in [
                ("Perform Actions", "POST", "session/%s/actions" % sid,
                 json.dumps({"actions": [{"type": "none", "id": "n", "actions": [{"type": "pause", "duration": 0}]}]})),
                ("Release Actions", "DELETE", "session/%s/actions" % sid, "")]:
            got = call(method, path, body)
            check(name + " with no page answers 'no such window'", "no such window" in str(got.get("body", "")),
                  json.dumps(got)[:300])
        for name, method, path, body in [
                ("Take Screenshot", "GET", "session/%s/screenshot" % sid, "")]:
            got = call(method, path, body)
            detail = json.dumps(got)[:300]
            expected_failure(name + " answers 200", got.get("status") == 200, detail)
            check(name + " answers the error 'unsupported operation' while it is not done",
                  got.get("status") == 200 or "unsupported operation" in str(got.get("body", "")), detail)

    # A navigation replaces the engine session (the iOS view host): the endpoint's state goes to
    # the new session (actions webdriverCarry and webdriverStart with carry; issue 1473).
    old = lib.web_session_new()
    secret = start(old, PHONE, MAC).get("secret", "")
    made = op(old, {"op": "scriptSession", "action": "webdriver", "session": 1, "method": "POST",
                    "path": "/%s/session" % secret, "host": "%s:%d" % (PHONE, PORT), "peer": MAC,
                    "body": json.dumps({"capabilities": {}})})
    try:
        sid = json.loads(made.get("body", "{}")).get("value", {}).get("sessionId")
    except ValueError:
        sid = None
    get(old, secret, "status", peer=OTHER)
    carried = op(old, {"op": "scriptSession", "action": "webdriverCarry", "session": 1})
    check("webdriverCarry answers the endpoint state with the secret",
          isinstance(carried.get("carry"), dict) and carried["carry"].get("secret") == secret, json.dumps(carried)[:300])
    new = lib.web_session_new()
    request = {"op": "scriptSession", "action": "webdriverStart", "session": 2, "address": PHONE, "port": PORT,
               "platform": "ios", "dangerouslyEnable": True, "dangerouslyEnableNetwork": True, "client": MAC,
               "carry": carried.get("carry"), "url": "https://example.org/next"}
    resumed = op(new, request)
    check("the new engine session takes the carry and keeps the secret",
          resumed.get("carried") is True and resumed.get("secret") == secret, json.dumps(resumed)[:300])
    refused = op(lib.web_session_new(), dict(request, dangerouslyEnable=False))
    check("a carry without dangerouslyEnable is refused (the start checks run again)",
          "secret" not in refused and "error" in refused, json.dumps(refused)[:300])
    bad = op(lib.web_session_new(), dict(request, carry=dict(carried.get("carry") or {}, secret="0" * 8)))
    check("a carry whose secret is not 32 hex digits is refused", "error" in bad, json.dumps(bad)[:300])
    url = op(new, {"op": "scriptSession", "action": "webdriver", "session": 2, "method": "GET",
                   "path": "/%s/session/%s/url" % (secret, sid), "host": "%s:%d" % (PHONE, PORT), "peer": MAC, "body": ""})
    check("the WebDriver session goes on in the new engine session and sees the committed URL",
          bool(sid) and url.get("status") == 200 and "https://example.org/next" in str(url.get("body", "")),
          json.dumps(url)[:300])

    s = lib.web_session_new()
    secret = start(s, PHONE, MAC).get("secret", "")
    for _ in range(16):
        get(s, secret, "status", peer=OTHER)
    locked = get(s, secret, "status")
    check("16 requests of a peer that is not the client lock the endpoint, for the client too "
          "(a denial of service, record section 5.2)", locked.get("status") not in (None, 200), json.dumps(locked)[:300])


def phone_cases(log_path):
    found = wd.endpoint_from_log(open(log_path, encoding="utf-8", errors="replace").read())
    check("the console log has the bubblepopWebDriver line", found is not None)
    if not found:
        return
    a, p, sec = found["address"], found["port"], found["secret"]
    status, answer = wd.call(a, p, sec, "GET", "status")
    check("GET /status over Wi-Fi answers 200", status == 200, json.dumps(answer)[:300])
    status, answer = wd.call(a, p, sec, "POST", "session", {"capabilities": {}})
    session = (answer or {}).get("value", {}).get("sessionId") if status == 200 else None
    check("POST /session answers a session id", bool(session), json.dumps(answer)[:300])
    if not session:
        return
    status, answer = wd.call(a, p, sec, "GET", "session/%s/title" % session)
    check("GET title answers 200", status == 200, json.dumps(answer)[:300])
    status, answer = wd.call(a, p, sec, "POST", "session/%s/actions" % session, wd.tap_actions(201, 389))
    check("a tap through Perform Actions answers 200", status == 200, json.dumps(answer)[:300])
    status, answer = wd.call(a, p, sec, "GET", "session/%s/screenshot" % session)
    check("Take Screenshot answers 200 with a PNG", status == 200 and str((answer or {}).get("value", "")).startswith("iVBOR"),
          json.dumps(answer)[:200])
    # The view host counts an answer with `navigate` and does not load the page yet.
    wd.call(a, p, sec, "POST", "session/%s/url" % session, {"url": "about:blank"})
    status, answer = wd.call(a, p, sec, "GET", "session/%s/title" % session)
    expected_failure("after Navigate To about:blank the page is about:blank (title empty): the iOS host "
                     "does not load a navigate answer yet", status == 200 and (answer or {}).get("value") == "",
                     json.dumps(answer)[:200])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib")
    ap.add_argument("--phone-log")
    a = ap.parse_args()
    client_cases()
    if a.lib:
        engine_cases(a.lib)
    if a.phone_log:
        phone_cases(a.phone_log)
    else:
        print("not run: the live cases on the phone (give --phone-log), including one expected failure")
    n = {k: RESULTS.count(k) for k in ("pass", "fail", "xfail")}
    print("%d pass, %d fail, %d expected failures (out of %d)" % (n["pass"], n["fail"], n["xfail"], len(RESULTS)))
    sys.stdout.flush()
    os._exit(1 if n["fail"] else 0)


if __name__ == "__main__":
    main()
