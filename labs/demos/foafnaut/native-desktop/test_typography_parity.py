"""Exercise the typography comparison without a window or browser archive."""

import json
from pathlib import Path
import runpy
import tempfile
import unittest


tool = runpy.run_path(str(Path(__file__).with_name("typography-parity-linux.py")))


class TypographyPixels(unittest.TestCase):
    def fixture(self, replacement=None):
        width, height = tool["WIDTH"], tool["HEIGHT"]
        top = 69
        data = bytearray([255]) * (width * height * 3)

        def put(x, y, colour):
            start = (y * width + x) * 3
            data[start:start + 3] = colour

        put(2, top, tool["MARKER"])
        put(12, top, tool["MARKER"])
        for i, (name, colour) in enumerate(tool["SAMPLES"].items()):
            y = top + 4 + i * 27
            advance = 120 if name.startswith("mono-") else (76 + 12 * i)
            bg = bytes.fromhex(colour)
            for row in range(y, y + 24):
                for x in range(8, 8 + advance):
                    put(x, row, bg)
            put(12, y + 7, bytes(3))
            if name == replacement:
                put(13, y + 7, bytes(3))
        return data, top

    def test_page_crop_and_advance(self):
        data, top = self.fixture()
        self.assertEqual(tool["page_top"](data), top)
        measured = tool["metrics"](data, top)
        self.assertEqual(measured["sans"][0], 76)
        self.assertEqual(measured["serif"][0], 88)
        self.assertEqual(measured["mono-narrow"][0], measured["mono-wide"][0])
        self.assertEqual(measured["mono-wide"][0], 120)
        self.assertEqual(measured["armenian"][1], (8, 112))
        self.assertIsNone(tool["page_top"](bytes(len(data))))

    def test_comparison_detects_changed_armenian_ink(self):
        first, top = self.fixture()
        other, _ = self.fixture(replacement="armenian")
        difference = tool["differences"](tool["metrics"](first, top), tool["metrics"](other, top))
        self.assertEqual(difference["serif"]["inkDifference"], 0)
        self.assertEqual(difference["armenian"]["advanceDeltaPx"], 0)
        self.assertEqual(difference["armenian"]["inkDifference"], 0.5)

    def test_first_matching_present_is_kept(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "frames.log"
            event = {"type": "foafnaut-native-frame", "width": 480, "height": 240, "presented": True}
            log.write_text("boot\n" + "\n".join(json.dumps({**event, "frame": i, "url": url})
                           for i, url in enumerate(("about:blank", "file:///fixture", "file:///fixture"), 1)))
            self.assertEqual(tool["first_frame"](log, event["type"], "file:///fixture"), 2)


if __name__ == "__main__":
    unittest.main()
