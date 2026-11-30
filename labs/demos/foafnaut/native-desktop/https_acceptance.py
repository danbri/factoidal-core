"""Shared frame and pixel checks for the native HTTPS fixture."""

import json
import time


CONTROL_ATTACHMENT = b"foafnaut native attachment\x00\xff\n"
HISTORY_INITIAL = (40, 112, 64)
HISTORY_REFRESHED = (92, 35, 110)
LINK_X, LINK_Y = 165, 45
FIRST = ((LINK_X, LINK_Y, (176, 48, 48)), (75, 85, (32, 80, 160)))
SECOND = ((140, 30, (40, 112, 64)),)
LONG_LINK_COUNT = 640
LONG_HREF_BYTES = 1800


def history_page(refreshed):
    red, green, blue = HISTORY_REFRESHED if refreshed else HISTORY_INITIAL
    label = "Updated response" if refreshed else "Original response"
    return (
        '<!doctype html><title>History fixture</title><style>'
        'body,p{margin:0}p{width:480px;height:60px;color:white;'
        f'background-color:#{red:02x}{green:02x}{blue:02x}'
        f'}}</style><p>{label}</p>'
    ).encode("ascii")


def long_link_page(template):
    links = []
    for index in range(LONG_LINK_COUNT):
        prefix = f"https://foafnaut-acceptance.test:8443/offscreen/{index:03d}/"
        href = prefix.ljust(LONG_HREF_BYTES, "x")
        links.append(f'<a class="offscreen-link" href="{href}"></a>')
    return template.replace("<!-- offscreen links -->", "\n".join(links), 1).encode("utf-8")


def wait_for(host, label, probe):
    deadline = time.monotonic() + 30
    while time.monotonic() < deadline:
        if host.poll() is not None:
            raise RuntimeError(f"Foafnaut exited while waiting for {label}")
        answer = probe()
        if answer is not None:
            return answer
        time.sleep(0.1)
    raise RuntimeError(f"Timed out waiting for {label}")


def shown_frame(log, url, after):
    for line in reversed(log.read_text(errors="replace").splitlines()):
        try:
            value = json.loads(line)
        except ValueError:
            continue
        if (
            isinstance(value, dict)
            and value.get("type") == "foafnaut-native-frame"
            and value.get("presented") is True
            and value.get("url") == url
            and value["frame"] > after
        ):
            return value
    return None


def colour_matches(data, width, channels, x, y, expected):
    if not 0 <= x < width or y < 0:
        return False
    start = (x + y * width) * channels
    pixel = data[start : start + 3]
    return len(pixel) == 3 and sum((a - b) ** 2 for a, b in zip(pixel, expected)) <= 12


def find_page_top(data, width, height, channels, scale=1):
    # The blue image starts immediately after the 60 CSS pixel red link.
    blue_start = 60 * scale
    for top in range(height - 120 * scale + 1):
        if (
            colour_matches(data, width, channels, 100 * scale, top + blue_start, FIRST[1][2])
            and colour_matches(data, width, channels, 100 * scale, top + blue_start - 1, FIRST[0][2])
            and all(colour_matches(data, width, channels, x * scale, top + y * scale, rgb)
                    for x, y, rgb in FIRST)
        ):
            return top
    return None


def second_page_matches(data, width, channels, top, scale=1):
    return all(colour_matches(data, width, channels, x * scale, top + y * scale, rgb)
               for x, y, rgb in SECOND)
