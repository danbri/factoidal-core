#!/usr/bin/env python3
"""Tests of tools/layout-diff.py (comparison) and tools/ios/safari-capture.py (its server).
    python3 tools/layout-diff/test_layout_diff.py"""
import importlib.util, io, json, os, sys, tempfile, threading, unittest, urllib.request, zipfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


ld = load("layout_diff", os.path.join(ROOT, "tools", "layout-diff.py"))
sc = load("safari_capture", os.path.join(ROOT, "tools", "ios", "safari-capture.py"))


def el(path, x, y, w, h, **k):
    return {"path": path, "tag": path.rsplit("/", 1)[-1].split("[")[0], "id": "", "cls": "", "x": x, "y": y, "w": w, "h": h,
            "display": k.get("display", "block"), "visibility": k.get("visibility", "visible"), "position": "static"}


class Boxes(unittest.TestCase):
    def test_agreement_and_classes(self):
        ref = {"elements": [el("html", 0, 0, 390, 900), el("html/body[0]", 8, 8, 374, 880),
                            el("html/body[0]/nav[0]", 0, 0, 0, 0, display="none"),
                            el("html/body[0]/p[0]", 8, 8, 374, 40), el("html/body[0]/p[1]", 8, 48, 374, 40),
                            el("html/body[0]/div[0]", 8, 88, 374, 20)]}
        ours = {"elements": [el("html", 0, 0, 390, 900), el("html/body[0]", 8, 8, 374, 880),
                             el("html/body[0]/nav[0]", 0, 0, 390, 60),          # drawn by us, hidden in the reference
                             el("html/body[0]/p[0]", 8, 8, 374, 60),            # taller
                             el("html/body[0]/p[1]", 8, 68, 374, 40)]}          # moved down; div[0] absent
        r = ld.compare_boxes(ref, ours, 4)
        self.assertEqual(r["drawn_ref"], 5)
        self.assertEqual(r["agree"], 2)
        self.assertEqual(r["box_agreement"], 0.4)
        # p[1] moved down only because p[0] is taller: not an origin
        self.assertEqual(r["first_mismatches"], {"shown-hidden-in-ref": 1, "height": 1, "absent": 1})
        self.assertEqual(r["size_agreement"], 0.6)
        self.assertEqual(r["shown_hidden_in_ref"][0]["path"], "html/body[0]/nav[0]")

    def test_first_mismatch_only_under_agreeing_parent(self):
        ref = {"elements": [el("html", 0, 0, 100, 100), el("html/body[0]", 0, 0, 100, 50), el("html/body[0]/p[0]", 0, 0, 100, 20)]}
        ours = {"elements": [el("html", 0, 0, 100, 100), el("html/body[0]", 0, 30, 100, 50), el("html/body[0]/p[0]", 0, 30, 100, 20)]}
        r = ld.compare_boxes(ref, ours, 4)
        self.assertEqual(r["first_mismatches"], {"position-y": 1})

    def test_tolerance(self):
        self.assertIsNone(ld.classify(el("a", 0, 0, 10, 10), el("a", 4, 4, 14, 6), 4))
        self.assertEqual(ld.classify(el("a", 0, 0, 10, 10), el("a", 4.5, 0, 10, 10), 4), "position-x")


class Pixels(unittest.TestCase):
    def test_share_and_row(self):
        from PIL import Image
        d = tempfile.mkdtemp()
        a, b = Image.new("RGB", (10, 4), "white"), Image.new("RGB", (10, 4), "white")
        for x in range(2, 9):
            b.putpixel((x, 1), (0, 0, 0))
        b.putpixel((0, 3), (240, 240, 240))  # below the threshold
        a.save(os.path.join(d, "a.png")); b.save(os.path.join(d, "b.png"))
        r = ld.compare_pixels(os.path.join(d, "a.png"), os.path.join(d, "b.png"), 32)
        self.assertEqual(r["pixel_diff"], 0.175)
        self.assertEqual(r["longest_row"], 7)


class SafariServer(unittest.TestCase):
    def test_rewrite_text_size_and_referer(self):
        d = tempfile.mkdtemp()
        zp = os.path.join(d, "s.zip")
        html = b'<html><head><link rel=stylesheet href="https://ex.org/a.css"></head><body><img src="/i.png"></body></html>'
        man = {"url": "https://ex.org/p", "entries": [
            {"url": "https://ex.org/p", "status": 200, "headers": [["content-type", "text/html; charset=utf-8"]], "body": "bodies/1"},
            {"url": "https://ex.org/a.css", "status": 200, "headers": [["content-type", "text/css"]], "body": "bodies/2"},
            {"url": "https://ex.org/i.png", "status": 200, "headers": [["content-type", "image/png"]], "body": "bodies/3"}]}
        with zipfile.ZipFile(zp, "w") as z:
            z.writestr("manifest.json", json.dumps(man)); z.writestr("bodies/1", html)
            z.writestr("bodies/2", b"body{background:url(https://ex.org/i.png)}"); z.writestr("bodies/3", b"PNG")
        srv = sc.Server(("127.0.0.1", 0), sc.make_handler({"pg": sc.Snapshot(zp)}, "http://127.0.0.1:PORT"))
        port = srv.server_address[1]
        srv.RequestHandlerClass = sc.make_handler({"pg": sc.Snapshot(zp)}, f"http://127.0.0.1:{port}")
        threading.Thread(target=srv.serve_forever, daemon=True).start()
        try:
            base = f"http://127.0.0.1:{port}"
            doc = urllib.request.urlopen(f"{base}/pg/__h/ex.org/p?__ldtext=130").read().decode()
            self.assertIn(f'href="{base}/pg/__h/ex.org/a.css"', doc)
            self.assertIn("-webkit-text-size-adjust:130%", doc)
            css = urllib.request.urlopen(f"{base}/pg/__h/ex.org/a.css").read().decode()
            self.assertIn(f"url({base}/pg/__h/ex.org/i.png)", css)
            req = urllib.request.Request(f"{base}/i.png", headers={"Referer": f"{base}/pg/__h/ex.org/p"})
            self.assertEqual(urllib.request.urlopen(req).read(), b"PNG")
            with self.assertRaises(urllib.error.HTTPError):
                urllib.request.urlopen(f"{base}/pg/__h/ex.org/missing")
        finally:
            srv.shutdown()
            srv.server_close()


if __name__ == "__main__":
    unittest.main()
