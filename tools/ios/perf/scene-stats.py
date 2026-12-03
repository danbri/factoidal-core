#!/usr/bin/env python3
"""Read the frame packet of recorded render requests and print what the scene holds.

usage: scene-stats.py LIB RECORDING INDEX...
  RECORDING is a file written by tools/ios/replay-frame-loop.py --record; INDEX is a request number.
For each INDEX: one JSON line (primitives by kind, rows, edge rows, stroke piece rows, items in a
tile, tile words, grouped shader or not), then the 8 primitives with the most rows as
(rows, index, kind, edge or point count, stroke pieces, affine rows, bounds, opacity).
Record: docs/designissues/2026-12-03-bubblepopview-frame-path.md."""
import ctypes, json, struct, sys, statistics
lib = ctypes.CDLL(sys.argv[1])
lib.web_session_new.restype = ctypes.c_void_p
lib.web_session_call_bin.restype = ctypes.c_void_p
lib.web_session_call_bin.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_uint32, ctypes.c_uint32, ctypes.POINTER(ctypes.c_uint32)]
rec = json.load(open(sys.argv[2]))
doc = open(rec["html"], "rb").read(); w, h = rec["width"], rec["height"]
s = lib.web_session_new(); n = ctypes.c_uint32(0)
for idx in [int(x) for x in sys.argv[3:]]:
    p = lib.web_session_call_bin(s, doc, json.dumps(rec["requests"][idx]).encode(), w, h, ctypes.byref(n))
    pk = ctypes.string_at(p, n.value)
    total, jl, cnt = struct.unpack_from("<III", pk, 0)
    ls = struct.unpack_from(f"<{cnt}I", pk, 12)
    cur = 12 + 4 * cnt
    head = json.loads(pk[cur:cur + jl]); cur += jl; cur += (4 - cur % 4) % 4 if False else 0
    secs = []
    c = 12 + 4 * cnt + jl
    for L in ls:
        secs.append(pk[c:c + L]); c += L + (4 - L % 4) % 4
    data = struct.unpack(f"<{ls[head['dataSection']]//4}f", secs[head["dataSection"]])
    tiles = struct.unpack(f"<{ls[head['tilesSection']]//4}I", secs[head["tilesSection"]])
    ts, across, down = tiles[0], tiles[1], tiles[2]
    ntiles = across * down
    offs = tiles[3:3 + ntiles + 1]
    counts = [offs[i + 1] - offs[i] for i in range(ntiles)]
    totalEntries = offs[-1]
    listBase = 4 + ntiles
    entries = tiles[listBase:listBase + totalEntries]
    refs = tiles[listBase + totalEntries:listBase + 2 * totalEntries]
    rows = len(data) // 4
    # record kinds
    kinds = {}; edgeRows = 0; dashRows = 0; prim = 0; withAffine = 0
    base = 2
    names = {1: "rect", 2: "circle", 3: "ellipse", 4: "line", 5: "polygon", 6: "path"}
    while base + 5 <= rows:
        tag = int(data[(base + 1) * 4]); count = int(data[(base + 1) * 4 + 1]); hw = int(data[(base + 1) * 4 + 3])
        dash = int(data[(base + 4) * 4 + 2])
        isPath = names.get(tag) == "path"
        shapeRows = count if isPath else ((count + 1) // 2 if names.get(tag) == "polygon" else 0)
        aff = 2 if (hw % 4) >= 2 else 0
        clips = hw // 4
        recRows = 5 + shapeRows + 5 * dash + aff + 3 * clips
        kinds[names.get(tag, tag)] = kinds.get(names.get(tag, tag), 0) + 1
        edgeRows += shapeRows; dashRows += 5 * dash; prim += 1; withAffine += 1 if aff else 0
        base += recRows
    nz = [c for c in counts if c]
    print(json.dumps({"frame": idx, "size": [head["width"], head["height"]], "tile": ts, "tiles": ntiles,
        "primitives": head["primitiveCount"], "parsed": prim, "kinds": kinds, "rows": rows, "edgeRows": edgeRows, "dashPieceRows": dashRows,
        "withAffine": withAffine, "tileEntries": totalEntries, "itemsPerTile": {"mean": round(statistics.mean(counts), 1),
        "median": statistics.median(counts), "p90": sorted(counts)[int(ntiles * .9)], "max": max(counts)},
        "tileWords": len(tiles), "grouped": "groups" in head.get("wgsl", "")}))
    # top primitives by rows
    base = 2; out = []
    k = 0
    while base + 5 <= rows:
        tag = int(data[(base + 1) * 4]); count = int(data[(base + 1) * 4 + 1]); hw = int(data[(base + 1) * 4 + 3])
        dash = int(data[(base + 4) * 4 + 2]); isPath = tag == 6
        shapeRows = count if isPath else ((count + 1) // 2 if tag == 5 else 0)
        aff = 2 if (hw % 4) >= 2 else 0; clips = hw // 4
        recRows = 5 + shapeRows + 5 * dash + aff + 3 * clips
        tb = base + 5 + shapeRows + 5 * dash
        a = data[tb * 4: tb * 4 + 8] if aff else None
        bnd = data[base * 4: base * 4 + 4]
        out.append((recRows, k, names.get(tag), count, dash, [round(x, 3) for x in a] if a else None, [round(x, 1) for x in bnd], round(data[(base + 4) * 4 + 1], 2)))
        base += recRows; k += 1
    for r in sorted(out, reverse=True)[:8]: print("   ", r)
