"""Check the native HTTPS fixture in software at the Linux and Retina scales."""

from ctypes import c_ubyte
import importlib.util
from pathlib import Path
import unittest

from https_acceptance import colour_matches, find_page_top, second_page_matches


class MacViewport(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(__file__).with_name("replay-macos-https-acceptance.py")
        spec = importlib.util.spec_from_file_location("replay_macos_https", path)
        cls.replay = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(cls.replay)

    def test_image_scale_uses_the_actual_window_width(self):
        for backing_width, point_width, scale in (
            (480, 480, 1), (1400, 1400, 1), (2800, 1400, 2), (2661, 1330.5, 2),
        ):
            with self.subTest(backing_width=backing_width, point_width=point_width):
                self.assertEqual(self.replay.backing_scale(backing_width, point_width), scale)
        with self.assertRaises(RuntimeError):
            self.replay.backing_scale(2000, 1400)


    def test_capture_reserves_for_retina_window_and_title_bar(self):
        class Probe:
            def probe_frame(self, pid, rgba, capacity, width, height):
                width.value, height.value = 2800, 1900
                return capacity >= width.value * height.value * 4

        quartz = self.replay.Quartz.__new__(self.replay.Quartz)
        quartz.library = Probe()
        quartz.rgba = (c_ubyte * 0)()
        frame = {"width": 2800, "height": 1800}
        self.assertIsNone(quartz.capture(42, frame))
        self.assertEqual(quartz.capture(42, frame), (2800, 1900))


class FixturePixels(unittest.TestCase):
    def test_fixture_below_native_title_and_browser_chrome(self):
        for scale in (1, 2):
            with self.subTest(scale=scale):
                width, height = 480 * scale, 270 * scale
                top = 65 * scale
                channels = 3 if scale == 1 else 4
                data = bytearray(width * height * channels)
                red, blue, green = b"\xb0\x30\x30", b"\x20\x50\xa0", b"\x28\x70\x40"

                def put(x, y, colour):
                    start = (x + y * width) * channels
                    data[start : start + 3] = colour

                blue_edge = top + 60 * scale
                put(100 * scale, blue_edge, blue)
                put(100 * scale, blue_edge - 1, red)
                put(165 * scale, top + 45 * scale, red)
                put(75 * scale, top + 85 * scale, blue)
                self.assertEqual(find_page_top(data, width, height, channels, scale), top)
                self.assertIsNone(find_page_top(data, width, blue_edge, channels, scale))
                if scale == 1:
                    self.assertEqual(find_page_top(data, width, height, channels), top)
                else:
                    self.assertIsNone(find_page_top(data, width, height, channels))

                put(140 * scale, top + 30 * scale, green)
                self.assertTrue(second_page_matches(data, width, channels, top, scale))
                self.assertFalse(second_page_matches(data, width, channels, top + 1, scale))

    def test_sample_outside_a_row_cannot_wrap(self):
        pixels = b"\x00\x00\x00\x01\x02\x03"
        for x, y in ((-1, 2), (1, 0), (0, -1), (0, 2)):
            with self.subTest(x=x, y=y):
                self.assertFalse(colour_matches(pixels, 1, 3, x, y, (1, 2, 3)))


if __name__ == "__main__":
    unittest.main()
