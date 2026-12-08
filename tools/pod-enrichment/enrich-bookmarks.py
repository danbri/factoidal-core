#!/usr/bin/env python3
"""Stage 2 of the pod enrichment record: enrich the bookmarks of a Foafnaut LWS pod
with a local language model, and write each enrichment back to the pod as its own
resource with provenance.

Design record: docs/designissues/2026-12-08-pod-llm-enrichment.md (sections 3, 5, 8, 11).
Tracking: https://github.com/danbri/factoidal-core/issues/1522.

This is the first, host-side version. The layout, the prompt, the answer check and
the document writer are here in Python; the record puts them in Lean, and the move is
https://github.com/danbri/factoidal-core/issues/1523. Keep the document shapes here
and in the record the same.

What it does, for each bookmark in /foafnaut/bookmarks/:
  1. GET the bookmark (ETag, SHA-256 of the body).
  2. GET /foafnaut/enrichment/bookmarks/<id>.jsonld; if it exists and its `used`
     ETag of the bookmark equals the bookmark's ETag, skip (not stale).
  3. Fetch the bookmarked page (http or https; refuses private, loopback and
     link-local addresses; no credentials; no cookies). The full retrieval record
     (remote address, server certificate in DER) stays on this machine under
     --local-store; the pod document gets the subset of the 2026-10-25 rule.
  4. Call the model (OpenAI-style chat endpoint on 127.0.0.1, temperature 0).
  5. Check the answer: one JSON object, exactly the keys `keywords` and `abstract`,
     3 to 8 keywords of 1 to 40 characters, an abstract of 20 to 400 characters.
     An answer that fails the check gives no resource.
  6. PUT the enrichment (If-None-Match: * for a new one, If-Match for a stale one),
     then GET it back.

It never writes into /foafnaut/bookmarks/ or /foafnaut/history/ (checked before
each PUT), never deletes, and never prints the token.

Usage:
  enrich-bookmarks.py --model-url http://127.0.0.1:PORT [--pod URL] [--token-file F]
                      [--local-store DIR] [--force] [--dry-run]
"""
import argparse, datetime, hashlib, html.parser, http.client, ipaddress, json, os, re
import socket, ssl, sys, time, urllib.parse

MODEL_REPO = "mlx-community/Qwen3.5-4B-4bit"
MODEL_REVISION = "0e7ffd5c629ef7719d4cbc04069232580bfa9d9c"
PROMPT_TEMPLATE = "foafnaut-bookmark-topics-1"
PAGE_TEXT_LIMIT = 6000          # characters of page text given to the model
MAX_TOKENS = 256
NS = "https://danbri.github.io/factoidal/ns/enrichment#"   # local context, record section 3

BOOKMARKS = "/foafnaut/bookmarks/"
ENRICH_BOOKMARKS = "/foafnaut/enrichment/bookmarks/"

# ---------------------------------------------------------------- layout

def enrichment_path(bookmark_path):
    """/foafnaut/bookmarks/<id>.jsonld -> /foafnaut/enrichment/bookmarks/<id>.jsonld"""
    if not bookmark_path.startswith(BOOKMARKS) or "/" in bookmark_path[len(BOOKMARKS):]:
        raise ValueError("not a bookmark path: " + bookmark_path)
    return ENRICH_BOOKMARKS + bookmark_path[len(BOOKMARKS):]

def writable(path):
    """The runner writes only under /foafnaut/enrichment/."""
    return path.startswith("/foafnaut/enrichment/") and ".." not in path

assert enrichment_path("/foafnaut/bookmarks/03e0e6ad14aa088d.jsonld") == \
    "/foafnaut/enrichment/bookmarks/03e0e6ad14aa088d.jsonld"
assert not writable("/foafnaut/bookmarks/03e0e6ad14aa088d.jsonld")
assert not writable("/foafnaut/history/2026-12-08.jsonld")

# ---------------------------------------------------------------- pod I/O

class Pod:
    def __init__(self, base, token):
        u = urllib.parse.urlsplit(base)
        self.scheme, self.host, self.port = u.scheme, u.hostname, u.port or (443 if u.scheme == "https" else 80)
        self.base_path = u.path.rstrip("/")
        self.base = base.rstrip("/")
        self._token = token

    def request(self, method, path, body=None, headers=None):
        h = {"Authorization": "Bearer " + self._token, "Accept": "application/ld+json"}
        h.update(headers or {})
        cls = http.client.HTTPSConnection if self.scheme == "https" else http.client.HTTPConnection
        c = cls(self.host, self.port, timeout=30)
        try:
            c.request(method, self.base_path + path, body=body, headers=h)
            r = c.getresponse()
            return r.status, {k.lower(): v for k, v in r.getheaders()}, r.read()
        finally:
            c.close()

def members(listing):
    out = []
    for key in ("items", "contains", "ldp:contains"):
        v = listing.get(key)
        if isinstance(v, list):
            for m in v:
                if isinstance(m, str):
                    out.append(m)
                elif isinstance(m, dict):
                    out.append(m.get("id") or m.get("@id") or "")
    return [m for m in out if m]

def page_url_of(doc):
    obj = doc.get("object") or doc.get("schema:object") or {}
    if isinstance(obj, dict):
        return obj.get("url") or obj.get("schema:url") or obj.get("@id") or obj.get("id")
    return None

# ---------------------------------------------------------------- page fetch with a retrieval record

DROP_RESPONSE_HEADERS = {"set-cookie", "set-cookie2"}

def public_address(host, port):
    infos = socket.getaddrinfo(host, port, type=socket.SOCK_STREAM)
    addrs = sorted({i[4][0] for i in infos})
    for a in addrs:
        ip = ipaddress.ip_address(a)
        if not ip.is_global:
            raise PermissionError(f"refused: {host} resolves to a non-public address")
    return addrs

class TextOf(html.parser.HTMLParser):
    def __init__(self):
        super().__init__()
        self.skip, self.parts, self.title = 0, [], ""
        self._in_title = False
    def handle_starttag(self, tag, attrs):
        if tag in ("script", "style", "noscript", "template"):
            self.skip += 1
        if tag == "title":
            self._in_title = True
    def handle_endtag(self, tag):
        if tag in ("script", "style", "noscript", "template") and self.skip:
            self.skip -= 1
        if tag == "title":
            self._in_title = False
    def handle_data(self, data):
        if self._in_title:
            self.title += data
        elif not self.skip:
            self.parts.append(data)

def fetch_page(url, max_redirects=5, max_bytes=2_000_000):
    """GET a public page. Returns (record, body). No credentials, no cookies."""
    hops = []
    started = now_iso()
    t0 = time.monotonic()
    for _ in range(max_redirects + 1):
        u = urllib.parse.urlsplit(url)
        if u.scheme not in ("http", "https") or not u.hostname:
            raise PermissionError("refused scheme: " + u.scheme)
        port = u.port or (443 if u.scheme == "https" else 80)
        resolved = public_address(u.hostname, port)
        req_headers = {"User-Agent": "foafnaut-enrichment/1", "Accept": "text/html, text/plain;q=0.8",
                       "Accept-Encoding": "identity"}
        if u.scheme == "https":
            ctx = ssl.create_default_context()
            c = http.client.HTTPSConnection(u.hostname, port, timeout=30, context=ctx)
        else:
            c = http.client.HTTPConnection(u.hostname, port, timeout=30)
        path = (u.path or "/") + (("?" + u.query) if u.query else "")
        c.request("GET", path, headers=req_headers)
        r = c.getresponse()
        hop = {"url": url, "method": "GET", "requestHeaders": req_headers, "status": r.status,
               "responseHeaders": [[k, v] for k, v in r.getheaders() if k.lower() not in DROP_RESPONSE_HEADERS],
               "droppedResponseHeaders": sorted({k.lower() for k, _ in r.getheaders()} & DROP_RESPONSE_HEADERS),
               "resolvedAddresses": resolved}
        sock = c.sock
        try:
            hop["remoteAddress"] = sock.getpeername()[0]
        except Exception:
            pass
        if u.scheme == "https":
            der = sock.getpeercert(binary_form=True)
            hop["tls"] = {"version": sock.version(), "cipherSuite": sock.cipher()[0],
                          "serverName": u.hostname, "verified": True,
                          "serverCertificateSha256": hashlib.sha256(der).hexdigest(),
                          "serverCertificateDerBase64": __import__("base64").b64encode(der).decode()}
        body = r.read(max_bytes + 1)
        c.close()
        hops.append(hop)
        if r.status in (301, 302, 303, 307, 308) and r.getheader("Location"):
            url = urllib.parse.urljoin(url, r.getheader("Location"))
            continue
        break
    else:
        raise RuntimeError("too many redirects")
    record = {"startedAtTime": started, "endedAtTime": now_iso(),
              "durationMs": round((time.monotonic() - t0) * 1000, 1),
              "finalUrl": url, "status": hops[-1]["status"], "hops": hops,
              "bodyBytes": len(body[:max_bytes]), "bodyTruncated": len(body) > max_bytes,
              "bodySha256": hashlib.sha256(body[:max_bytes]).hexdigest()}
    return record, body[:max_bytes]

def shared_subset(record, record_id):
    """What goes to the pod (owner rule 2026-10-25: a small subset by default).
    Not in it: remote and resolved addresses, the certificate bytes."""
    last = record["hops"][-1]
    out = {"@id": record_id, "@type": "prov:Activity",
           "prov:startedAtTime": record["startedAtTime"], "prov:endedAtTime": record["endedAtTime"],
           "finalUrl": record["finalUrl"], "status": record["status"],
           "redirects": len(record["hops"]) - 1,
           "requestHeaders": last["requestHeaders"],
           "responseHeaders": last["responseHeaders"],
           "bodyBytes": record["bodyBytes"], "sha256": record["bodySha256"]}
    if "tls" in last:
        out["tls"] = {k: last["tls"][k] for k in ("version", "cipherSuite", "verified", "serverCertificateSha256")}
    return out

def page_text(body, headers):
    ctype = dict((k.lower(), v) for k, v in headers).get("content-type", "")
    m = re.search(r"charset=([\w-]+)", ctype)
    text = body.decode(m.group(1) if m else "utf-8", errors="replace")
    if "html" in ctype or text.lstrip().lower().startswith(("<!doctype", "<html")):
        p = TextOf(); p.feed(text)
        title, text = p.title.strip(), " ".join(p.parts)
    else:
        title = ""
    text = re.sub(r"\s+", " ", text).strip()
    return title, text[:PAGE_TEXT_LIMIT], len(text) > PAGE_TEXT_LIMIT, len(text)

# ---------------------------------------------------------------- prompt and answer check

SYSTEM = ("You describe web pages for a person's bookmark list. Answer with one JSON object and "
          "nothing else, with exactly two keys: \"keywords\", a list of 3 to 8 short lowercase "
          "topic phrases, and \"abstract\", two or three plain sentences about the page, at most "
          "400 characters. Use only what the page text says. Do not guess facts that are not in it.")

def prompt_messages(bookmark_title, url, page_title, text, truncated):
    user = (f"Bookmark title: {bookmark_title or '(none)'}\n"
            f"Page URL: {url}\n"
            f"Page title: {page_title or '(none)'}\n"
            f"Page text{' (cut)' if truncated else ''}:\n{text}")
    return [{"role": "system", "content": SYSTEM}, {"role": "user", "content": user}]

def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()

def check_answer(raw):
    """Returns (answer, None) or (None, reason)."""
    s = raw.strip()
    try:
        a = json.loads(s)
    except ValueError as e:
        return None, f"not JSON: {e}"
    if not isinstance(a, dict) or set(a) != {"keywords", "abstract"}:
        return None, "keys are not exactly keywords, abstract"
    kw, ab = a["keywords"], a["abstract"]
    if not isinstance(kw, list) or not 3 <= len(kw) <= 8:
        return None, "keywords: not a list of 3 to 8"
    if not all(isinstance(k, str) and 1 <= len(k.strip()) <= 40 for k in kw):
        return None, "keywords: an item is not a string of 1 to 40 characters"
    if not isinstance(ab, str) or not 20 <= len(ab.strip()) <= 400:
        return None, "abstract: not a string of 20 to 400 characters"
    return {"keywords": [k.strip() for k in kw], "abstract": ab.strip()}, None

assert check_answer('{"keywords":["a","b","c"],"abstract":"' + "x" * 20 + '"}')[0] is not None
assert check_answer('```json\n{}\n```')[0] is None
assert check_answer('{"keywords":["a","b"],"abstract":"' + "x" * 20 + '"}')[0] is None

def call_model(model_url, messages):
    body = {"model": "default_model", "messages": messages, "temperature": 0, "max_tokens": MAX_TOKENS,
            "chat_template_kwargs": {"enable_thinking": False}}
    u = urllib.parse.urlsplit(model_url)
    if u.hostname not in ("127.0.0.1", "localhost", "::1"):
        raise PermissionError("model endpoint must be on this machine (record section 4)")
    c = http.client.HTTPConnection(u.hostname, u.port, timeout=600)
    t0 = time.monotonic()
    c.request("POST", "/v1/chat/completions", body=json.dumps(body), headers={"Content-Type": "application/json"})
    r = c.getresponse()
    out = json.loads(r.read())
    dt = time.monotonic() - t0
    c.close()
    if r.status != 200:
        raise RuntimeError(f"model HTTP {r.status}: {out}")
    return out["choices"][0]["message"]["content"], out.get("usage", {}), dt

# ---------------------------------------------------------------- document

def now_iso():
    return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds").replace("+00:00", "Z")

def enrichment_doc(bookmark_path, bookmark_etag, bookmark_sha, page_url, retrieval, answer,
                   started, ended, prompt_sha, truncated, page_chars, runtime):
    name = bookmark_path[len(BOOKMARKS):]
    return {
        "@context": ["https://schema.org/", {
            "prov": "http://www.w3.org/ns/prov#", "fe": NS,
            "etag": "fe:etag", "sha256": "fe:sha256", "retrieval": {"@id": "fe:retrieval", "@type": "@id"},
            "promptTemplate": "fe:promptTemplate", "promptSha256": "fe:promptSha256",
            "decoding": "fe:decoding", "pageText": "fe:pageText",
            "finalUrl": "fe:finalUrl", "status": "fe:status", "redirects": "fe:redirects",
            "requestHeaders": {"@id": "fe:requestHeaders", "@type": "@json"},
            "responseHeaders": {"@id": "fe:responseHeaders", "@type": "@json"},
            "bodyBytes": "fe:bodyBytes", "tls": {"@id": "fe:tls", "@type": "@json"}}],
        "@id": "",
        "@type": ["CreativeWork", "prov:Entity"],
        "about": {"@id": "../../bookmarks/" + name},
        "keywords": answer["keywords"],
        "abstract": answer["abstract"],
        "creativeWorkStatus": "machine-generated",
        "prov:wasGeneratedBy": {
            "@type": "prov:Activity",
            "prov:startedAtTime": started,
            "prov:endedAtTime": ended,
            "prov:wasAssociatedWith": {
                "@type": ["SoftwareApplication", "prov:SoftwareAgent"],
                "name": MODEL_REPO, "softwareVersion": MODEL_REVISION,
                "runtimePlatform": runtime},
            "prov:used": [
                {"@id": "../../bookmarks/" + name, "etag": bookmark_etag, "sha256": bookmark_sha},
                {"@id": page_url, "retrieval": retrieval["@id"], "sha256": retrieval["sha256"]}],
            "promptTemplate": PROMPT_TEMPLATE,
            "promptSha256": prompt_sha,
            "decoding": {"temperature": 0, "maxTokens": MAX_TOKENS, "enableThinking": False},
            "pageText": {"characters": page_chars, "limit": PAGE_TEXT_LIMIT, "cut": truncated}},
        "fe:retrievalRecord": retrieval,
    }

# ---------------------------------------------------------------- main

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pod", default="https://foafos-xmpp.fly.dev:8443/")
    ap.add_argument("--token-file", default=os.path.expanduser("~/.config/foafos-xmpp-fly/token"))
    ap.add_argument("--model-url", required=True)
    ap.add_argument("--runtime", default="mlx-lm on Apple M1")
    ap.add_argument("--local-store", default=os.path.expanduser("~/.local/share/foafnaut-enrichment/retrievals"))
    ap.add_argument("--force", action="store_true")
    ap.add_argument("--dry-run", action="store_true")
    args = ap.parse_args()
    with open(args.token_file) as f:
        pod = Pod(args.pod, f.read().strip())
    os.makedirs(args.local_store, mode=0o700, exist_ok=True)

    st, _, body = pod.request("GET", BOOKMARKS)
    if st != 200:
        sys.exit(f"listing {BOOKMARKS}: HTTP {st}")
    found = members(json.loads(body))
    print(f"listing {BOOKMARKS}: {len(found)} members")
    for m in found:
        path = urllib.parse.urlsplit(m).path if m.startswith("http") else m
        if pod.base_path and path.startswith(pod.base_path):
            path = path[len(pod.base_path):]
        if path.endswith("/"):
            continue
        t_start = time.monotonic()
        st, h, b = pod.request("GET", path)
        if st != 200:
            print(f"  {path}: HTTP {st}, skipped"); continue
        etag, bsha = h.get("etag", ""), hashlib.sha256(b).hexdigest()
        doc = json.loads(b)
        url = page_url_of(doc)
        title = (doc.get("object") or {}).get("name") if isinstance(doc.get("object"), dict) else None
        out_path = enrichment_path(path)
        est, eh, eb = pod.request("GET", out_path)
        if est == 200 and not args.force:
            used = json.loads(eb).get("prov:wasGeneratedBy", {}).get("prov:used", [])
            if any(u.get("etag") == etag for u in used if isinstance(u, dict)):
                print(f"  {path}: enrichment is current, skipped"); continue
        started = now_iso()
        record, page = fetch_page(url)
        rid = "urn:sha256:" + hashlib.sha256(canonical(record)).hexdigest()
        with open(os.path.join(args.local_store, rid.split(":")[-1] + ".json"), "w") as f:
            json.dump(record, f, indent=2)
        ptitle, text, cut, nchars = page_text(page, record["hops"][-1]["responseHeaders"])
        messages = prompt_messages(title, url, ptitle, text, cut)
        psha = hashlib.sha256(canonical(messages)).hexdigest()
        raw, usage, dt = call_model(args.model_url, messages)
        answer, why = check_answer(raw)
        ended = now_iso()
        ctoks = usage.get("completion_tokens", 0)
        print(f"  {path}: page {record['status']} {record['bodyBytes']} bytes in {record['durationMs']} ms; "
              f"model {usage.get('prompt_tokens')} prompt + {ctoks} completion tokens in {dt:.2f} s")
        if answer is None:
            print(f"  answer refused ({why}): {raw[:300]!r}"); continue
        edoc = enrichment_doc(path, etag, bsha, url, shared_subset(record, rid), answer,
                              started, ended, psha, cut, nchars, args.runtime)
        data = json.dumps(edoc, indent=2, ensure_ascii=False).encode()
        if not writable(out_path):
            sys.exit("refused write outside /foafnaut/enrichment/: " + out_path)
        if args.dry_run:
            print(data.decode()); continue
        cond = {"If-Match": eh["etag"]} if est == 200 and eh.get("etag") else {"If-None-Match": "*"}
        pst, ph, _ = pod.request("PUT", out_path, body=data,
                                 headers={"Content-Type": "application/ld+json", **cond})
        print(f"  PUT {out_path}: HTTP {pst}, ETag {ph.get('etag')}")
        gst, gh, gb = pod.request("GET", out_path)
        print(f"  GET {out_path}: HTTP {gst}, ETag {gh.get('etag')}, {len(gb)} bytes, "
              f"same bytes: {gb == data}")
        print(f"  total for this bookmark: {time.monotonic() - t_start:.2f} s")
        print(json.dumps({"timing": {"modelSeconds": round(dt, 3), "promptTokens": usage.get("prompt_tokens"),
                                     "completionTokens": ctoks,
                                     "completionTokensPerSecondOverall": round(ctoks / dt, 2) if dt else None}}))

if __name__ == "__main__":
    main()
