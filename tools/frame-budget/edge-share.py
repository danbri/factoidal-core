#!/usr/bin/env python3
"""Estimate, from pictures of a page, the share of pixels that are next to a colour change.

    node tools/frame-budget/edge-shots.js PAGE.html OUTDIR      # Chromium, 402x778 at scale 3
    python3 tools/frame-budget/edge-share.py OUTDIR/shot-*.png

Use: a first estimate for a rule that does less GPU work for a pixel (or a cell of 4, 8 or 32
pixels) with no edge in it (frame path record, section 9.14;
https://github.com/danbri/factoidal-core/issues/1388). It is NOT an engine measurement: the
pictures come from another browser, and an edge that an opaque shape covers is not seen. The
count from the engine's own scene decides; this estimate only says if that count is worth its
build. Needs numpy and Pillow.

A pixel "has an edge" when it differs from one of its 4 neighbours by more than 2 of 255 in a
channel. Samples for each pixel: today 4, plus 12 on an edge pixel; with a rule for cells, 1 in
a cell with no edge pixel, today's count in the other cells.
"""
import sys, numpy as np
from PIL import Image
for path in sys.argv[1:]:
    a = np.asarray(Image.open(path).convert('RGB')).astype(np.int16)
    h, w, _ = a.shape
    # pixel is an edge pixel when it differs from a 4-neighbour
    d = np.zeros((h, w), bool)
    d[:, 1:] |= (np.abs(a[:, 1:] - a[:, :-1]).max(axis=2) > 2)
    d[:, :-1] |= d[:, 1:]
    v = (np.abs(a[1:, :] - a[:-1, :]).max(axis=2) > 2)
    d[1:, :] |= v; d[:-1, :] |= v
    out = [f"{path.split('/')[-1]} {w}x{h}: edge pixels {100*d.mean():.1f}%"]
    for cell in (4, 8, 32):
        H, W = (h // cell) * cell, (w // cell) * cell
        c = d[:H, :W].reshape(H // cell, cell, W // cell, cell).any(axis=(1, 3))
        share = c.mean()
        # samples for each pixel: 1 in a clean cell; in an edge cell 4, plus 12 on its edge pixels
        edge_px_in_edge_cells = d[:H, :W].mean()
        new = (1 - share) * 1 + share * 4 + edge_px_in_edge_cells * 12
        old = 4 + d.mean() * 12
        out.append(f"cell {cell}: edge cells {100*share:.1f}%, samples/pixel {old:.2f} -> {new:.2f} ({old/new:.1f}x)")
    print('; '.join(out))
