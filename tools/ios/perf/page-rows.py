#!/usr/bin/env python3
"""Rows of one page's scene, and which records paint nothing, in one engine or two.

usage: page-rows.py LIB PAGE WIDTH HEIGHT [OLDLIB]
One render request (`checks:false`) through `web_session_call_bin`. Prints primitives, rows and
data bytes, and the records that are a skip record (`WebPaint.skipRecord`: a rectangle of opacity 0
with no paint, empty before the backend widens it). With OLDLIB (an engine from before the skip), the same page in
that engine too, and for each skipped index the reason read from the old record: "opacity" (its
effective opacity is 0: opacity 0 or not visible; the record does not say which), "off" (its screen
box misses the canvas), else "scope" (an enclosing group of opacity 0, or a box that the record test
here does not see). Record: docs/designissues/2026-12-03-bubblepopview-frame-path.md, finding 4.1."""
import ctypes, json, struct, sys


def scene(path, page, w, h):
    lib = ctypes.CDLL(path)
    lib.web_session_new.restype = ctypes.c_void_p
    lib.web_session_call_bin.restype = ctypes.c_void_p
    lib.web_session_call_bin.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_uint32,
                                         ctypes.c_uint32, ctypes.POINTER(ctypes.c_uint32)]
    s = lib.web_session_new()
    n = ctypes.c_uint32(0)
    request = {"checks": False, "cpu": False, "url": "file://" + page}
    p = lib.web_session_call_bin(s, open(page, "rb").read(), json.dumps(request).encode(), w, h, ctypes.byref(n))
    pk = ctypes.string_at(p, n.value)
    _, jl, cnt = struct.unpack_from("<III", pk, 0)
    ls = struct.unpack_from(f"<{cnt}I", pk, 12)
    head = json.loads(pk[12 + 4 * cnt:12 + 4 * cnt + jl])
    if head.get("error"):
        raise SystemExit(f"{path}: {head['error']}")
    page_head = head.get("page", head)
    c = 12 + 4 * cnt + jl
    secs = []
    for L in ls:
        secs.append(pk[c:c + L]); c += L + (4 - L % 4) % 4
    raw = secs[page_head["dataSection"]]
    data = struct.unpack(f"<{len(raw)//4}f", raw)
    rows = len(data) // 4
    records = []
    base = 2
    while base + 5 <= rows:
        tag = int(data[(base + 1) * 4]); count = int(data[(base + 1) * 4 + 1]); hw = int(data[(base + 1) * 4 + 3])
        dash = int(data[(base + 4) * 4 + 2])
        shape = count if tag == 6 else ((count + 1) // 2 if tag == 5 else 0)
        aff = 2 if (hw % 4) >= 2 else 0
        n_rows = 5 + shape + 5 * dash + aff + 3 * (hw // 4)
        bounds = data[base * 4:base * 4 + 4]
        tb = base + 5 + shape + 5 * dash
        inverse = data[tb * 4:tb * 4 + 8] if aff else None
        records.append({"tag": tag, "rows": n_rows, "bounds": bounds, "inverse": inverse,
                        "opacity": data[(base + 4) * 4 + 1], "paint": data[(base + 2) * 4:(base + 4) * 4]})
        base += n_rows
    return page_head, rows, len(raw), records


def screen_box(r):
    x0, y0, x1, y1 = r["bounds"]
    inv = r["inverse"]
    if inv is None:
        return x0, y0, x1, y1
    a, c, e, _, b, d, f, _ = inv  # local = (a x + c y + e, b x + d y + f)
    det = a * d - b * c
    if det == 0:
        return None
    pts = []
    for (u, v) in ((x0, y0), (x1, y0), (x0, y1), (x1, y1)):
        u, v = u - e, v - f
        pts.append(((d * u - c * v) / det, (-b * u + a * v) / det))
    xs = [p[0] for p in pts]; ys = [p[1] for p in pts]
    return min(xs), min(ys), max(xs), max(ys)


def skip(r):
    # The empty rectangle of a skip record is widened to `minDeviceWidth` by the backend
    # (`widenThinRect`), so its bounds are not 0: test for a rectangle under 1 unit with no paint.
    return (r["tag"] == 1 and r["opacity"] == 0 and all(v == 0 for v in r["paint"])
            and abs(r["bounds"][2]) < 1 and abs(r["bounds"][3]) < 1)


def main():
    lib, page, w, h = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    head, rows, size, recs = scene(lib, page, w, h)
    skipped = [i for i, r in enumerate(recs) if skip(r)]
    out = {"page": page, "size": [w, h], "primitives": head.get("primitiveCount"), "rows": rows,
           "dataBytes": size, "skipped": len(skipped)}
    if len(sys.argv) > 5:
        ohead, orows, osize, orecs = scene(sys.argv[5], page, w, h)
        reasons = {"opacity": 0, "off": 0, "scope": 0}
        saved = 0
        for i in skipped:
            r = orecs[i]
            saved += r["rows"] - recs[i]["rows"]
            box = screen_box(r)
            if r["opacity"] == 0:
                reasons["opacity"] += 1
            elif box is not None and (box[2] < 0 or box[3] < 0 or box[0] > w or box[1] > h):
                reasons["off"] += 1
            else:
                reasons["scope"] += 1
        out["before"] = {"primitives": ohead.get("primitiveCount"), "rows": orows, "dataBytes": osize}
        out["reasons"] = reasons
        out["rowsSaved"] = saved
    print(json.dumps(out))


if __name__ == "__main__":
    main()
