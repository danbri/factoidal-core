"""Scripted taps and drags of BubblePopView (launch argument -BubblePopTaps), as one parser.

The text is a list of items with ';' between them. Spaces around an item are ignored.

    X,Y@MS                 a tap: pointerDown at (X, Y) at MS, pointerUp at MS + TAP_MS
    X1,Y1>X2,Y2@MS+DUR     a drag: pointerDown at (X1, Y1) at MS, a pointer move each MOVE_MS on
                           the line to (X2, Y2), pointerUp at (X2, Y2) at MS + DUR

X and Y are CSS pixels of the view (UIKit points), MS is milliseconds after the script session
starts, DUR is the drag time in milliseconds (at least 1). A move point is
X1 + floor((X2 - X1) * t / DUR), and the same for Y, at t = MOVE_MS, 2 * MOVE_MS, ... below DUR.
All numbers are integers without sign. A text that does not match, an empty item, or a number
above its limit refuses the whole text: no event is sent.

BubblePopView.m (`parseTouchScript`) has the same grammar, limits and event times; the cases of
test_touch_script.py are the specification of both.
"""

TAP_MS = 80
MOVE_MS = 16
MAX_ITEMS = 64
MAX_COORD = 100000
MAX_AT_MS = 3600000
MAX_DRAG_MS = 60000
# At most this many digits in one number (leading zeros count).
MAX_DIGITS = 7


def _number(text, limit, what):
    if not text or not text.isascii() or not text.isdigit() or len(text) > MAX_DIGITS:
        raise ValueError("%s is not an integer without sign of at most %d digits: %r"
                         % (what, MAX_DIGITS, text))
    value = int(text)
    if value > limit:
        raise ValueError("%s is above %d: %s" % (what, limit, text))
    return value


def _point(text, what):
    parts = text.split(",")
    if len(parts) != 2:
        raise ValueError("%s is not X,Y: %r" % (what, text))
    return _number(parts[0], MAX_COORD, what + " x"), _number(parts[1], MAX_COORD, what + " y")


def parse(spec):
    """The events of `spec`, sorted by time (equal times keep the order of the text), and the
    counts: (events, {"taps": n, "drags": m}). An event is (ms, phase, x, y), phase "down", "move"
    or "up". Raises ValueError with the item number (from 1) for a text that is refused."""
    items = spec.split(";")
    if len(items) > MAX_ITEMS:
        raise ValueError("more than %d items" % MAX_ITEMS)
    events, taps, drags = [], 0, 0
    for index, raw in enumerate(items, 1):
        item = raw.strip()
        try:
            if not item:
                raise ValueError("empty item")
            if item.count("@") != 1:
                raise ValueError("no single '@'")
            where, when = item.split("@")
            if ">" in where:
                if where.count(">") != 1 or when.count("+") != 1:
                    raise ValueError("a drag is X1,Y1>X2,Y2@MS+DUR")
                a, b = where.split(">")
                x1, y1 = _point(a, "start")
                x2, y2 = _point(b, "end")
                start, duration = when.split("+")
                at = _number(start, MAX_AT_MS, "MS")
                dur = _number(duration, MAX_DRAG_MS, "DUR")
                if dur == 0:
                    raise ValueError("DUR is 0")
                events.append((at, "down", x1, y1))
                step = MOVE_MS
                while step < dur:
                    # floor of the exact quotient (BubblePopView.m: floor() of the double quotient,
                    # which is exact enough for these limits)
                    events.append((at + step, "move", x1 + (x2 - x1) * step // dur,
                                   y1 + (y2 - y1) * step // dur))
                    step += MOVE_MS
                events.append((at + dur, "up", x2, y2))
                drags += 1
            else:
                if "+" in when:
                    raise ValueError("a tap is X,Y@MS")
                x, y = _point(where, "point")
                at = _number(when, MAX_AT_MS, "MS")
                events += [(at, "down", x, y), (at + TAP_MS, "up", x, y)]
                taps += 1
        except ValueError as e:
            raise ValueError("item %d (%s): %s" % (index, item, e)) from None
    order = sorted(range(len(events)), key=lambda i: (events[i][0], i))
    return [events[i] for i in order], {"taps": taps, "drags": drags}
