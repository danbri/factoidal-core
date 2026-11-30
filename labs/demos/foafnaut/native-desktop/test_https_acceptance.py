"""Check the native HTTPS fixture in software at the Linux and Retina scales."""

from html.parser import HTMLParser
from pathlib import Path
import unittest

from https_acceptance import colour_matches, find_page_top, long_link_page, second_page_matches


class FixtureLinks(unittest.TestCase):
    def test_generated_links_exceed_legacy_wire_limit_within_region_bounds(self):
        hrefs = []

        class Links(HTMLParser):
            def handle_starttag(self, tag, attrs):
                if tag == "a":
                    hrefs.append(dict(attrs).get("href"))

        template = Path(__file__).parent / "fixtures" / "https-acceptance" / "long-links.html"
        page = long_link_page(template.read_text(encoding="utf-8"))
        Links().feed(page.decode("utf-8"))
        first, *offscreen = hrefs
        self.assertEqual(first, "second.html")
        self.assertEqual(len(offscreen), 640)
        self.assertEqual(len(set(offscreen)), 640)
        self.assertTrue(all(href.startswith("https://foafnaut-acceptance.test:8443/offscreen/")
                            for href in offscreen))
        byte_lengths = [len(href.encode("ascii")) for href in offscreen]
        self.assertEqual(set(byte_lengths), {1800})
        # The legacy wire's ASCII href bytes alone exceed the decoder's total bound.
        self.assertGreater(sum(byte_lengths), 1_048_576)
        self.assertLessEqual(max(byte_lengths), 2048)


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
