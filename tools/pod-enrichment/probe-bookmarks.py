#!/usr/bin/env python3
"""Read-only probe: list the bookmarks of a Foafnaut LWS pod and read each one.

Design record: docs/designissues/2026-12-08-pod-llm-enrichment.md (stage 0).
It sends GET requests only. It prints the container listing size, and for each
bookmark its path, ETag, byte count, SHA-256, the bookmarked page URL and the
number of keywords. It never prints the token.

Usage: probe-bookmarks.py [POD] [TOKEN_FILE]
Defaults: https://foafos-xmpp.fly.dev:8443/ and ~/.config/foafos-xmpp-fly/token.
"""
import hashlib, json, os, sys, urllib.request

POD = sys.argv[1] if len(sys.argv) > 1 else "https://foafos-xmpp.fly.dev:8443/"
TOKEN_FILE = sys.argv[2] if len(sys.argv) > 2 else os.path.expanduser("~/.config/foafos-xmpp-fly/token")
if not POD.endswith("/"):
    POD += "/"
with open(TOKEN_FILE) as f:
    TOKEN = f.read().strip()

def get(url, accept):
    req = urllib.request.Request(url, method="GET", headers={
        "Authorization": "Bearer " + TOKEN, "Accept": accept})
    with urllib.request.urlopen(req, timeout=30) as r:
        return r.status, r.headers.get("ETag", ""), r.headers.get("Content-Type", ""), r.read()

def ids_in(listing):
    """Member URLs of an LWS container listing (JSON-LD): `items`, `contains`
    or `ldp:contains`, as strings or as objects with `id`/`@id`."""
    out = []
    for key in ("items", "contains", "ldp:contains"):
        v = listing.get(key)
        if isinstance(v, list):
            for m in v:
                if isinstance(m, str):
                    out.append(m)
                elif isinstance(m, dict):
                    out.append(m.get("id") or m.get("@id") or "")
    return [u for u in out if u]

def page_url(doc):
    obj = doc.get("object") or doc.get("schema:object") or {}
    if isinstance(obj, dict):
        return obj.get("url") or obj.get("schema:url") or obj.get("@id") or obj.get("id")
    return None

def main():
    folder = POD + "foafnaut/bookmarks/"
    status, etag, ctype, body = get(folder, "application/ld+json")
    listing = json.loads(body)
    members = ids_in(listing)
    print(f"listing {folder}: HTTP {status}, {ctype}, {len(members)} members")
    for m in members:
        url = m if m.startswith("http") else POD + m.lstrip("/")
        if url.endswith("/"):
            print(f"  {url}: container, not read")
            continue
        st, et, ct, b = get(url, "application/ld+json")
        try:
            doc = json.loads(b)
        except ValueError:
            print(f"  {url}: HTTP {st}, not JSON ({ct})")
            continue
        kw = doc.get("keywords") or []
        print(f"  {url[len(POD) - 1:]}: HTTP {st}, ETag {et}, {len(b)} bytes, "
              f"sha256 {hashlib.sha256(b).hexdigest()[:16]}, type {doc.get('@type') or doc.get('type')}, "
              f"page {page_url(doc)}, keywords {len(kw) if isinstance(kw, list) else 1}")

if __name__ == "__main__":
    main()
