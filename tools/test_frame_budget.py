#!/usr/bin/env python3
"""Unit tests of tools/frame-budget.py and tools/frame_budget_lib.py. They need no engine, no
valgrind and no Lean toolchain.

    python3 tools/test_frame_budget.py        # exit 0 when every case passes, 1 otherwise

Cases: the budget comparison (PASS, FAIL, XFAIL, STALE and NOT RUN, and the exit code of each),
the record decoder on a synthetic data section, the box of a record in device pixels, the tile
counts, the parser of `callgrind_annotate` output on a saved sample, the parser of the audit
counts, `compare` and `ratchet`.
"""
import argparse
import importlib.util
import json
import os
import struct
import sys
from array import array

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import frame_budget_lib as fb  # noqa: E402

spec = importlib.util.spec_from_file_location("frame_budget_cli", os.path.join(HERE, "frame-budget.py"))
cli = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cli)

RESULTS = []


def case(name):
    def deco(fn):
        try:
            fn()
        except Exception as e:  # noqa: BLE001 -- any failure fails the case
            RESULTS.append((False, name, "%s: %s" % (type(e).__name__, e)))
        else:
            RESULTS.append((True, name, ""))
        return fn
    return deco


# ---------------------------------------------------------------------------------------------
# The budget comparison
# ---------------------------------------------------------------------------------------------

URL = "https://github.com/danbri/factoidal-core/issues/1381"


def measure_of(**values):
    """A `measure` result with page `p` and the given metrics; a value of None is NOT RUN."""
    metrics = {k: v for k, v in values.items() if v is not None}
    notrun = {k: "not asked for" for k, v in values.items() if v is None}
    return {"pages": {"p": {"metrics": metrics, "notRun": notrun, "reported": {}}}, "engine": {"metrics": {}, "notRun": {}}}


def budgets_of(**entries):
    return {"pages": {"p": entries}}


def one(value, **budget):
    lines, code = fb.evaluate(measure_of(m=value), budgets_of(m=budget))
    return lines[0][0], code


@case("PASS: at or below max, no xfail; exit 0")
def _():
    assert one(10, max=10, target=5, xfail=None) == ("PASS", 0)
    assert one(3, max=10, target=5, xfail=None) == ("PASS", 0)
    assert one(10, max=10, target=None, xfail=None) == ("PASS", 0)


@case("FAIL: above max, with or without xfail; exit 1")
def _():
    assert one(11, max=10, target=5, xfail=None) == ("FAIL", 1)
    assert one(11, max=10, target=5, xfail=URL) == ("FAIL", 1)


@case("XFAIL: xfail set and value above target (and not above max); exit 0")
def _():
    assert one(10, max=10, target=5, xfail=URL) == ("XFAIL", 0)
    assert one(6, max=10, target=5, xfail=URL) == ("XFAIL", 0)
    assert one(6, max=10, target=None, xfail=URL) == ("XFAIL", 0)


@case("STALE: xfail set and value at or below target; exit 1")
def _():
    assert one(5, max=10, target=5, xfail=URL) == ("STALE", 1)
    assert one(0, max=10, target=5, xfail=URL) == ("STALE", 1)


@case("NOT RUN: no value; exit 0, and exit 1 with require_all; never printed as PASS")
def _():
    measure = measure_of(m=None)
    lines, code = fb.evaluate(measure, budgets_of(m={"max": 10, "target": 5, "xfail": URL}))
    assert lines[0][0] == "NOT RUN" and code == 0, (lines, code)
    lines, code = fb.evaluate(measure, budgets_of(m={"max": 10, "target": 5, "xfail": URL}), require_all=True)
    assert lines[0][0] == "NOT RUN" and code == 1
    text = fb.format_line(lines[0])
    assert text.startswith("NOT RUN") and "PASS" not in text and "not asked for" in text, text
    # a budget entry that the measure result does not have at all is NOT RUN too
    lines, code = fb.evaluate({"pages": {"p": {"metrics": {}, "notRun": {}}}, "engine": {}},
                              budgets_of(m={"max": 1, "target": 0, "xfail": None}))
    assert lines[0][0] == "NOT RUN" and "not measured" in fb.format_line(lines[0])


@case("one FAIL among passes gives exit 1; XFAIL and PASS only give exit 0")
def _():
    measure = measure_of(a=1, b=50, c=7)
    budgets = budgets_of(a={"max": 2, "target": 0, "xfail": None},
                         b={"max": 100, "target": 5, "xfail": URL},
                         c={"max": 7, "target": 7, "xfail": None})
    lines, code = fb.evaluate(measure, budgets)
    assert [l[0] for l in lines] == ["PASS", "XFAIL", "PASS"] and code == 0, (lines, code)
    budgets["pages"]["p"]["a"]["max"] = 0
    lines, code = fb.evaluate(measure, budgets)
    assert lines[0][0] == "FAIL" and code == 1


@case("the line has the status, page, metric, value, max, target and the issue URL")
def _():
    lines, _ = fb.evaluate(measure_of(invisibleRowsMax=131298),
                           budgets_of(invisibleRowsMax={"max": 137863, "target": 60, "xfail": URL, "finding": "4.1"}))
    text = fb.format_line(lines[0])
    assert text.startswith("XFAIL    p  invisibleRowsMax  131,298 rows  (max 137,863 rows, target 60 rows)  " + URL), text


@case("the engine group (static counts) is checked like a page")
def _():
    measure = {"pages": {}, "engine": {"metrics": {"literalParseSites": 14}, "notRun": {"coreConversions": "no --ir directory given"}}}
    budgets = {"pages": {}, "engine": {"literalParseSites": {"max": 15, "target": 0, "xfail": URL},
                                       "coreConversions": {"max": 18, "target": 0, "xfail": URL}}}
    lines, code = fb.evaluate(measure, budgets)
    assert sorted(l[0] for l in lines) == ["NOT RUN", "XFAIL"] and code == 0


# ---------------------------------------------------------------------------------------------
# The record decoder
# ---------------------------------------------------------------------------------------------


def rows(*floats):
    assert len(floats) % 4 == 0
    return list(floats)


def record(tag, bounds, count=0, hw=0, stroke=(0, 0, 0, 0), width=0.0, opacity=1.0, dash=0, shape=(),
           affine=None, clips=0):
    """The floats of one record (SVG.lean `Primitive.rows`): the layout that the decoder reads."""
    out = list(bounds) + [tag, count, 0, hw] + [1, 0, 0, 1] + list(stroke) + [width, opacity, dash, 0]
    out += list(shape) + [0.0] * (20 * dash)
    if affine is not None:
        a, b, c, d, e, f = affine
        out += [a, c, e, 0, b, d, f, 0]
    out += [0.0] * (12 * clips)
    return out


MAPPING = [1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 100.0, 200.0]    # sx sy tx ty minX minY width height


def section(*records):
    data = array("f", MAPPING + [x for r in records for x in r])
    return data


# rect at (10,10) 20 x 20, opaque
R_RECT = record(1, (10, 10, 20, 20))
# path with 3 edges (12 floats of shape = 3 rows), opacity 0, bounds 0..5
R_PATH = record(6, (0, 0, 5, 5), count=3, opacity=0.0, shape=[0, 0, 1, 1] * 3)
# circle moved by (+500, 0): the record holds the INVERSE (e = -500); header mode 2 (affine follows)
R_MOVED = record(2, (10, 10, 4, 0), hw=2, affine=(1, 0, 0, 1, -500, 0))
# ellipse, opacity 0, with 1 dash piece, 1 clip, an affine; header mode 4 + 2
R_DASH = record(3, (50, 50, 5, 3), hw=4 + 2, dash=1, opacity=0.0, affine=(1, 0, 0, 1, 0, 0), clips=1)


@case("decode_records reads each record's size from its header: shape, dash, affine and clip rows")
def _():
    mapping, records, left = fb.decode_records(section(R_RECT, R_PATH, R_MOVED, R_DASH))
    assert left == 0 and len(records) == 4, (left, len(records))
    assert [r["rows"] for r in records] == [5, 8, 7, 5 + 5 + 2 + 3], [r["rows"] for r in records]
    assert [r["tag"] for r in records] == [1, 6, 2, 3]
    assert [r["row"] for r in records] == [2, 7, 15, 22]
    assert records[2]["inverse"] == (1, 0, 0, 1, -500, 0) and records[0]["inverse"] is None
    assert mapping[6:8] == (100.0, 200.0)


@case("decode_records stops at a record that does not parse and reports the rows left")
def _():
    bad = record(9, (0, 0, 0, 0))                      # tag 9 is not a record
    mapping, records, left = fb.decode_records(section(R_RECT, bad))
    assert len(records) == 1 and left == 5, (len(records), left)
    short = section(R_PATH)[:-8]                       # a path whose shape rows are cut off
    mapping, records, left = fb.decode_records(short)
    assert records == [] and left == (len(short) // 4) - 2


@case("scene_stats: rows of the primitives that paint nothing, and of those off the canvas")
def _():
    data = section(R_RECT, R_PATH, R_MOVED, R_DASH)
    stats = fb.scene_stats(data.tobytes(), struct.pack("<IIII", 32, 1, 1, 0) + struct.pack("<I", 0), 100, 200)
    # R_PATH (8 rows) and R_DASH (15 rows) have opacity 0
    assert stats["invisibleRows"] == 8 + 15, stats
    # R_MOVED: a circle at x 510 on a 100 wide canvas is off it; R_RECT, R_PATH and R_DASH are on it
    assert stats["offCanvasRows"] == 7, stats
    assert stats["primitives"] == 4 and stats["rowsLeft"] == 0


@case("device_box: the stored inverse is inverted, then the mapping is applied; a stroke widens the box")
def _():
    _, records, _ = fb.decode_records(section(R_MOVED, R_RECT))
    x0, y0, x1, y1 = fb.device_box(MAPPING, records[0])
    assert (x0, y0, x1, y1) == (506.0, 6.0, 514.0, 14.0), (x0, y0, x1, y1)
    assert fb.device_box(MAPPING, records[1]) == (10.0, 10.0, 30.0, 30.0)
    # a scale of 2 and an offset in the mapping: pixel = (world - min) * s + t
    mapping = [2.0, 3.0, 5.0, 7.0, 1.0, 1.0, 100.0, 200.0]
    assert fb.device_box(mapping, records[1]) == ((10 - 1) * 2 + 5, (10 - 1) * 3 + 7, (30 - 1) * 2 + 5, (30 - 1) * 3 + 7)
    stroked = record(1, (10, 10, 20, 20), stroke=(0, 0, 0, 1), width=2.0)
    _, recs, _ = fb.decode_records(section(stroked))
    assert fb.device_box(MAPPING, recs[0]) == (10 - 11.0, 10 - 11.0, 30 + 11.0, 30 + 11.0)
    # a scaling transform (x2): the stored inverse is 0.5
    scaled = record(1, (10, 10, 20, 20), hw=2, affine=(0.5, 0, 0, 0.5, 0, 0))
    _, recs, _ = fb.decode_records(section(scaled))
    assert fb.device_box(MAPPING, recs[0]) == (20.0, 20.0, 60.0, 60.0)
    # a singular stored matrix has no box
    singular = record(1, (10, 10, 20, 20), hw=2, affine=(0, 0, 0, 0, 0, 0))
    _, recs, _ = fb.decode_records(section(singular))
    assert fb.device_box(MAPPING, recs[0]) is None


@case("local_box: the bounds of each geometry tag")
def _():
    def box(tag, b):
        return fb.local_box({"tag": tag, "bounds": b})
    assert box(1, (10, 10, -4, 6)) == (6, 10, 10, 16)     # a negative width
    assert box(2, (10, 10, 3, 0)) == (7, 7, 13, 13)
    assert box(3, (10, 20, 3, 4)) == (7, 16, 13, 24)
    assert box(4, (9, 8, 1, 2)) == (1, 2, 9, 8)
    assert box(6, (1, 2, 3, 4)) == (1, 2, 3, 4)


@case("tile_stats: the items of each tile from the offsets; the 90th percentile and the most")
def _():
    # a 2 x 2 grid: 0, 1, 4 and 10 items
    words = [32, 2, 2, 0, 0, 1, 5, 15]
    stats = fb.tile_stats(struct.pack("<%dI" % len(words), *words))
    assert stats == {"tileItemsMax": 10, "tileItemsP90": 10, "tiles": 4}, stats
    assert fb.tile_stats(b"")["tileItemsMax"] == 0


# ---------------------------------------------------------------------------------------------
# callgrind_annotate output
# ---------------------------------------------------------------------------------------------

ANNOTATE = """\
--------------------------------------------------------------------------------
Profile data file 'callgrind.out.1' (creator: callgrind-3.22.0)
--------------------------------------------------------------------------------
Events recorded:  Ir
--------------------------------------------------------------------------------
Ir
--------------------------------------------------------------------------------
2,802,586,532 (100.0%)  PROGRAM TOTALS

--------------------------------------------------------------------------------
Ir                       file:function
--------------------------------------------------------------------------------
24,941,969,518 (890.0%)  ???:l_List_zipWith___at___00List_zip_spec__0___redArg'2 [/tmp/x/main2.so]
 2,187,861,646 (78.07%)  ???:web_document_compile_bin [/tmp/x/main2.so]
   710,111,902 (25.34%)  ???:lean_cstr_to_nat [/tmp/x/main2.so]
   699,845,870 (24.97%)  ???:lean::mpz::mpz(char const*) [/tmp/x/main2.so]
   348,402,479 (12.43%)  ???:lean::mpz::mul(bool, unsigned long, unsigned int const*) [/tmp/x/main2.so]
   277,000,000 ( 9.88%)  ???:l_WebPaint_slotKey [/tmp/x/main2.so]
    23,479,894 ( 0.84%)  ???:lean::mpz::pow(unsigned int) const [/tmp/x/main2.so]
    10,000,000 ( 0.36%)  ???:l_Float_ofScientific [/tmp/x/main2.so]
"""


@case("parse_annotate: the total and the inclusive count of each function, without the library path")
def _():
    total, rows_ = fb.parse_annotate(ANNOTATE)
    assert total == 2802586532, total
    assert rows_[0] == (24941969518, "l_List_zipWith___at___00List_zip_spec__0___redArg'2"), rows_[0]
    assert (710111902, "lean_cstr_to_nat") in rows_
    assert (699845870, "lean::mpz::mpz(char const*)") in rows_      # a name with `::` keeps its text
    assert (277000000, "l_WebPaint_slotKey") in rows_                 # a count with a space in its percent
    assert len(rows_) == 8, len(rows_)
    assert fb.parse_annotate("nothing here") == (None, [])


@case("hot_share: the largest inclusive count among the symbols that match, as a percent of the total")
def _():
    total, rows_ = fb.parse_annotate(ANNOTATE)
    share = fb.hot_share(total, rows_, ["lean_cstr_to_nat", "lean::mpz::", "WebPaint_slotKey", "toTextPrecise",
                                        "l_List_zipWith"])
    assert share["lean_cstr_to_nat"] == 25.34, share
    assert share["lean::mpz::"] == 24.97, share                       # the largest, nothing summed
    assert share["WebPaint_slotKey"] == 9.88, share
    assert share["toTextPrecise"] == 0.0, share                       # no match
    assert share["l_List_zipWith"] == 100.0, share                    # a recursive row is capped


# A callgrind dump with name compression: a name is written once with its number, then the number
# alone. `lean_nat_big_mod` is called from two functions (3 + 4 calls), `lean_float_to_string`
# once (5 calls), and a function whose name contains `lean_nat_big_mod` is not counted.
DUMP = """version: 1
events: Ir
fn=(1) web_document_compile_bin
0 10
cfn=(2) lean_nat_big_mod
calls=3 0
0 30
cfn=(3) l_ancSet
calls=1 0
0 50
fn=(3)
0 7
cfn=(2)
calls=4 0
0 40
cfn=(4) lean_float_to_string
calls=5 0
0 9
cfn=(5) lean_nat_big_mod_twin
calls=2 0
0 1
fn=(2)
0 70
summary: 217
"""


@case("call_counts: the calls of each watched function in a dump, with compressed names")
def _():
    counts = fb.call_counts(DUMP, ["lean_nat_big_mod", "lean_float_to_string", "lean_nat_big_div"])
    assert counts == {"lean_nat_big_mod": 7, "lean_float_to_string": 5, "lean_nat_big_div": 0}, counts


@case("calls.* metrics have the unit calls, instructionsLayoutRender instructions")
def _():
    assert fb.unit_of("calls.lean_nat_big_mod") == "calls"
    assert fb.unit_of("instructionsLayoutRender") == "instructions"
    assert fb.unit_of("firstTurnCalls.lean_int_big_mod") == "calls"
    assert fb.unit_of("instructionsFirstTurn") == "instructions"


@case("first_turn_metrics: reads dump N-01 of the line '0.turn' of labels.txt (callgrind-gates.sh)")
def _():
    import subprocess
    import tempfile
    from pathlib import Path
    real_run, real_which = fb.subprocess.run, fb.shutil.which

    def fake_run(cmd, **kw):
        out = Path(cmd[-1])
        out.mkdir(parents=True, exist_ok=True)
        (out / "labels.txt").write_text("1 session.new\n2 session.start\n3 0.turn\n4 0.render\n")
        (out / "callgrind.out.3-01").write_text(DUMP)
        (out / "callgrind.out.3-03").write_text("summary: 999999\n")  # a worker thread: not read
        return subprocess.CompletedProcess(cmd, 0, "", "")
    fb.subprocess.run, fb.shutil.which = fake_run, (lambda name: "/usr/bin/" + name)
    try:
        with tempfile.TemporaryDirectory() as work:
            metrics, notrun = fb.first_turn_metrics("lib.so", {"requests": []}, ["lean_nat_big_mod"], work)
    finally:
        fb.subprocess.run, fb.shutil.which = real_run, real_which
    assert notrun == {}, notrun
    assert metrics == {"instructionsFirstTurn": 217, "firstTurnCalls.lean_nat_big_mod": 7}, metrics


@case("watch lists: lean_mark_mt (gated) and lean_dec_ref_cold (shown) in calls.* and firstTurnCalls.*")
def _():
    import json
    from pathlib import Path
    for names in (fb.DEFAULT_CALLS_WATCH, fb.DEFAULT_FIRST_TURN_CALLS_WATCH):
        assert "lean_mark_mt" in names and "lean_dec_ref_cold" in names, names
    budgets = json.loads((Path(__file__).parent / "frame-budget" / "budgets.json").read_text())
    for key in ("callsWatch", "firstTurnCallsWatch"):
        assert "lean_mark_mt" in budgets[key] and "lean_dec_ref_cold" in budgets[key], budgets[key]
    seen = 0
    for page, metrics in budgets["pages"].items():
        for name, row in metrics.items():
            if name.endswith(".lean_mark_mt"):
                seen += 1
                assert row["target"] == 0 and row["max"] is not None, (page, row)
                assert "fitted on these pages" in row["finding"], (page, row)
            if name.endswith(".lean_dec_ref_cold"):
                assert row["target"] is None and "frees of unshared objects" in row["finding"], (page, row)
    assert seen >= 5, seen
    assert fb.unit_of("calls.lean_mark_mt") == "calls"
    assert fb.unit_of("firstTurnCalls.lean_dec_ref_cold") == "calls"


# ---------------------------------------------------------------------------------------------
# The static counts
# ---------------------------------------------------------------------------------------------


@case("parse_audit_counts: the counts of the three --count lines of lean-literal-parse-audit.py")
def _():
    counts = fb.parse_audit_counts(
        "14 sites in 12 functions of 6 files (61 C files read)",
        "17 calls of Float.ofNat or Float.ofInt outside init code, in 5 files (61 C files read)",
        "20 Float literals converted outside init code (3 core, 17 twin): 0 slow case, 8 parse, "
        "11 no parse, 1 not known; in 5 files (61 C files read)")
    assert counts == {"literalParseSites": 14, "coreConversions": 17, "floatLiteralsParse": 8,
                      "floatLiteralsSlowCase": 0}, counts
    bad = fb.parse_audit_counts("", "", "")
    assert all(v is None for v in bad.values()), bad


@case("static_counts: no --ir, or a missing directory, is NOT RUN with a reason")
def _():
    metrics, notrun = fb.static_counts(None)
    assert metrics == {} and set(notrun) == {"literalParseSites", "coreConversions", "floatLiteralsParse",
                                              "floatLiteralsSlowCase"}
    metrics, notrun = fb.static_counts("/no/such/dir")
    assert metrics == {} and "does not exist" in notrun["coreConversions"]


# ---------------------------------------------------------------------------------------------
# compare and ratchet
# ---------------------------------------------------------------------------------------------


@case("compare: 5% above is a regression for counts, 3% for instructions; hotShare and times are not gated")
def _():
    def run(a, b):
        return fb.compare_measures(measure_of(**a), measure_of(**b))[1]
    assert run({"dataBytesMax": 1000}, {"dataBytesMax": 1050}) == []
    assert run({"dataBytesMax": 1000}, {"dataBytesMax": 1051}) == [("p", "dataBytesMax")]
    assert run({"instructionsPerRenderCall": 1000}, {"instructionsPerRenderCall": 1030}) == []
    assert run({"instructionsPerRenderCall": 1000}, {"instructionsPerRenderCall": 1031}) == [("p", "instructionsPerRenderCall")]
    assert run({"hotShare.x": 10.0}, {"hotShare.x": 30.0}) == []
    assert run({"dataBytesMax": 1000}, {"dataBytesMax": 10}) == []                      # a gain
    assert run({"invisibleRowsMax": 0}, {"invisibleRowsMax": 5}) == [("p", "invisibleRowsMax")]   # from zero
    lines, regs = fb.compare_measures(measure_of(dataBytesMax=1000), measure_of(dataBytesMax=1100))
    assert "ratio 1.100" in lines[0] and "REGRESSION" in lines[0], lines


@case("compare: a metric that only one side has is shown as not compared and never a regression")
def _():
    lines, regs = fb.compare_measures(measure_of(dataBytesMax=1000), measure_of(dataBytesMax=None))
    assert regs == [] and "not compared" in lines[0], lines
    lines, regs = fb.compare_measures(measure_of(dataBytesMax=None), measure_of(dataBytesMax=None))
    assert lines == [] and regs == []          # not measured on either side: no line


@case("ratchet: max becomes the value plus 5% (rounded up) when that is lower; xfail clears at the target")
def _():
    budgets = budgets_of(
        big={"max": 5000, "target": 100, "xfail": URL, "finding": "4.1"},
        done={"max": 5000, "target": 60, "xfail": URL, "finding": "4.1"},
        tight={"max": 105, "target": 0, "xfail": None},
        ratio={"max": 5.0, "target": 0.01, "xfail": URL},
        absent={"max": 9, "target": 0, "xfail": URL})
    measure = measure_of(big=1000, done=0, tight=100, ratio=1.0, absent=None)
    new, changes = fb.ratchet(measure, budgets)
    p = new["pages"]["p"]
    assert p["big"]["max"] == 1050 and p["big"]["xfail"] == URL, p["big"]
    assert p["done"]["max"] == 0 and p["done"]["xfail"] is None, p["done"]
    assert p["tight"]["max"] == 105, p["tight"]                 # 100 + 5% = 105: not below the max
    assert p["ratio"]["max"] == 1.05, p["ratio"]
    assert p["absent"]["max"] == 9 and p["absent"]["xfail"] == URL      # no value: unchanged
    assert budgets["pages"]["p"]["big"]["max"] == 5000                     # the input is not changed
    assert len(changes) == 4, changes
    # after the ratchet the gate holds for the same measure, and nothing is STALE
    lines, code = fb.evaluate(measure, new)
    assert code == 0 and "STALE" not in [l[0] for l in lines], lines


@case("round_up: whole numbers round up to a whole number, shares to 2 decimals")
def _():
    assert fb.round_up(2160352) == 2268370 and fb.round_up(10) == 11 and fb.round_up(0) == 0
    assert fb.round_up(25.34) == 26.61 and fb.round_up(1.0) == 1.05


@case("the committed budgets and pages files are well formed")
def _():
    pages = json.load(open(os.path.join(fb.REPO, "tools/frame-budget/pages.json")))
    assert pages and all(k in pages[0] for k in ("name", "html", "points", "scale", "frames", "step",
                                                    "sampleFrames", "profileFrames", "animatesOnly"))
    assert os.path.exists(os.path.join(fb.REPO, pages[0]["html"]))
    budgets = json.load(open(os.path.join(fb.REPO, "tools/frame-budget/budgets.json")))
    for group in list(budgets["pages"].values()) + [budgets["engine"]]:
        for metric, entry in group.items():
            assert set(entry) == {"max", "target", "xfail", "finding"}, (metric, entry)
            assert entry["xfail"] is None or entry["xfail"].startswith("https://github.com/danbri/factoidal-core/issues/")
            assert entry["target"] is None or entry["target"] <= entry["max"] or not entry["xfail"], (metric, entry)
    assert budgets["hotWatch"]
    for page in pages:
        for name, window in (page.get("layoutWindows") or {}).items():
            assert len(window) == 2 and 0 <= window[0] < window[1] <= page["frames"] * page["step"], (name, window)


@case("layout reasons: a turn answer's `layoutWhy` counts, a reason with ':' in it, the bytes of the stats fields")
def _():
    counts = fb.why_counts("firstFrame:1 nonCompositorValue:fill:3 keyHoldTime:12 bad")
    assert counts == {"firstFrame": 1, "nonCompositorValue:fill": 3, "keyHoldTime": 12}, counts
    assert not fb.why_counts("") and not fb.why_counts(None)
    assert (fb.why_counts("a:3 b:1") - fb.why_counts("a:1 b:1")) == {"a": 2}
    head = {"x": 1, "frameClass": "layout", "layoutWhy": "valueEnd:transform"}
    plain = json.dumps({"x": 1}, separators=(",", ":"))
    full = plain[:-1] + ',"frameClass":"layout","layoutWhy":"valueEnd:transform"}'
    assert fb.stats_extra(head) == len(full) - len(plain)
    assert fb.stats_extra({"x": 1}) == 0
    # the count object of the phone branch (`WebDocument.frameClassJson`), as the engine writes it
    counts = '{"layout":1,"kept":0,"repaint":0,"paint":0,"keptChrome":0,"keptFrame":0}'
    full = plain[:-1] + ',"frameClass":' + counts + ',"layoutWhy":"firstFrame"}'
    head = json.loads(full)
    assert fb.stats_extra(head) == len(full) - len(plain)
    assert fb.frame_class_name(head["frameClass"]) == "layout"
    assert fb.frame_class_name({"layout": 0, "kept": 1, "repaint": 0, "paint": 1}) == "paint"
    assert fb.frame_class_name({"layout": 0, "kept": 1, "repaint": 1, "paint": 0}) == "paint"
    assert fb.frame_class_name({"layout": 0, "kept": 1, "repaint": 0, "paint": 0}) == "same"
    assert fb.frame_class_name("layout") == "layout" and fb.frame_class_name(None) is None



# ---------------------------------------------------------------------------------------------
# Sound pages (issue 1387): two child runs, memory with sound less memory with no sound
# ---------------------------------------------------------------------------------------------

def child_run(peak_kb, sample_bytes, runs=1, by_id=0):
    return {"rssAnonPeakKb": peak_kb, "runs": runs, "sampleBytes": sample_bytes, "byIdMsgs": by_id,
            "underruns": 0, "firstSoundNs": 1_500_000_000, "batchMaxNs": 120_000_000}


def sound_page(**budgets):
    return {"name": "s", "sound": True, "audioBudgets": {k: {"max": v, "issue": URL} for k, v in budgets.items()}}


@case("sound page: audioAnonMb is the peak with sound less the peak with no sound, in MB")
def _():
    metrics, reported, notrun = cli.audio_from_runs(child_run(126_874, 384_000, by_id=99), child_run(77_414, 0, runs=0))
    assert metrics == {"audioSampleBytesSent": 384_000, "audioAnonMb": 48.3}, metrics
    assert reported["byIdMsgs"] == 99 and reported["firstSoundMs"] == 1500.0 and not notrun


@case("sound page: a run with sound that made no audio run gives NOT RUN, never a value of 0")
def _():
    metrics, _, notrun = cli.audio_from_runs(child_run(80_000, 0, runs=0), child_run(80_000, 0, runs=0))
    assert metrics == {} and set(notrun) == set(cli.AUDIO_METRICS), (metrics, notrun)
    lines, code = cli.audio_gate({"pages": {"s": {"metrics": metrics, "notRun": notrun}}},
                                 [sound_page(audioAnonMb=60, audioSampleBytesSent=384000)])
    assert code == 0 and all(l.startswith("NOT RUN") for l in lines), lines


@case("sound page gate: an engine that sends each buffer again for each source FAILs both budgets")
def _():
    page = sound_page(audioAnonMb=60, audioSampleBytesSent=384000)
    before, _, _ = cli.audio_from_runs(child_run(361_370, 99 * 384_000), child_run(83_763, 0, runs=0))
    lines, code = cli.audio_gate({"pages": {"s": {"metrics": before}}}, [page])
    assert code == 1 and [l.split()[0] for l in lines] == ["FAIL", "FAIL"], lines
    # an engine from before the fix has no sampleBytes field: that metric is NOT RUN, memory FAILs
    old, _, notrun = cli.audio_from_runs(child_run(361_370, None), child_run(83_763, None, runs=0))
    lines, code = cli.audio_gate({"pages": {"s": {"metrics": old, "notRun": notrun}}}, [page])
    assert code == 1 and [l.split()[0] for l in lines] == ["FAIL", "NOT"], lines
    after, _, _ = cli.audio_from_runs(child_run(126_874, 384_000, by_id=99), child_run(77_414, 0, runs=0))
    lines, code = cli.audio_gate({"pages": {"s": {"metrics": after}}}, [page])
    assert code == 0 and [l.split()[0] for l in lines] == ["PASS", "PASS"], lines
    assert URL in lines[0] and "(max 60)" in lines[0], lines


@case("sound page: the session start takes the page's start fields; the run decides dangerouslyPermitAudio")
def _():
    page = {"start": {"instructionsPerMs": 5000, "dangerouslyPermitAudio": True}}
    on = cli.audio_start_request(page, 1206, 2334, 300, True)
    off = cli.audio_start_request(page, 1206, 2334, 300, False)
    assert on["dangerouslyPermitAudio"] is True and "dangerouslyPermitAudio" not in off
    assert on["instructionsPerMs"] == 5000 and on["width"] == 1206 and on["zoomUnit"] == 300


@case("the committed sound page: budgets of issue 1387, 24 frames of 17 ms, scene gate skips it")
def _():
    pages = json.load(open(os.path.join(fb.REPO, "tools/frame-budget/pages.json")))
    sound = [p for p in pages if p.get("sound")]
    assert [p["name"] for p in sound] == ["ident-sound-memory", "ident-sound-rest"], sound
    page = sound[0]
    assert os.path.exists(os.path.join(fb.REPO, page["html"]))
    assert (page["frames"], page["step"]) == (24, 17)
    assert page["audioBudgets"]["audioAnonMb"]["max"] == 60
    assert page["audioBudgets"]["audioSampleBytesSent"]["max"] == 384000
    budgets = json.load(open(os.path.join(fb.REPO, "tools/frame-budget/budgets.json")))
    assert "ident-sound-memory" not in budgets["pages"]
    rest = sound[1]
    assert rest["html"] == page["html"] and rest["audioHoldS"] == 46 and "audioHoldS" not in page
    assert rest["audioBudgets"]["audioKernelsQuantumAtRest"]["max"] == 1
    assert all("Fitted on this page" in b["why"] for b in rest["audioBudgets"].values())
    assert "ident-sound-rest" not in budgets["pages"]


@case("sound page at rest (issue 1384): kernels of the second at S s per quantum, and the most in a second")
def _():
    row = lambda computed, skipped=0: [375, skipped, computed, 0, 0, 0, 0, 0]
    before = [row(12_132)] * 20 + [row(146_811)] + [row(120_750)] * 25
    after = [row(2_885)] * 16 + [row(31_866)] + [row(375)] * 8 + [row(0, 375)] * 21
    m, r, n = cli.kernel_metrics(before, 46)
    assert m == {"audioKernelsQuantumAtRest": 322, "audioKernelsSecondMax": 146_811} and not n, m
    m, r, n = cli.kernel_metrics(after, 46)
    assert m == {"audioKernelsQuantumAtRest": 0, "audioKernelsSecondMax": 31_866}, m
    assert r["audioKernelsSecondMaxAt"] == 16 and r["audioSkippedQuantaAtRest"] == 375
    page = {"name": "s", "sound": True, "audioBudgets": {"audioKernelsQuantumAtRest": {"max": 1, "issue": URL},
                                                         "audioKernelsSecondMax": {"max": 33_000, "issue": URL}}}
    run = dict(child_run(126_874, 384_000), holdS=46, bySecond=before)
    metrics, _, _ = cli.audio_from_runs(run, child_run(77_414, 0, runs=0))
    lines, code = cli.audio_gate({"pages": {"s": {"metrics": metrics, "notRun": {}}}}, [page])
    assert code == 1 and all(l.startswith("FAIL") for l in lines), lines
    run = dict(child_run(126_874, 384_000), holdS=46, bySecond=after)
    metrics, _, _ = cli.audio_from_runs(run, child_run(77_414, 0, runs=0))
    lines, code = cli.audio_gate({"pages": {"s": {"metrics": metrics, "notRun": {}}}}, [page])
    assert code == 0 and all(l.startswith("PASS") for l in lines), lines
    # an engine with no counts, or a run that ended early: NOT RUN, never 0
    run = dict(child_run(126_874, 384_000), holdS=46, bySecond=[])
    metrics, _, notrun = cli.audio_from_runs(run, child_run(77_414, 0, runs=0))
    assert set(cli.KERNEL_METRICS) <= set(notrun) and not set(cli.KERNEL_METRICS) & set(metrics)

# ---------------------------------------------------------------------------------------------
# A page whose plan olean is missing: one line that names the build command, NOT RUN, no traceback
# ---------------------------------------------------------------------------------------------

KEEP_PAGE = {"name": "k", "frames": 60, "step": 17,
             "scroll": {"step": 8, "layers": True, "keep": {"bandFrames": 2, "budgetMb": 64}}}


@case("plan olean missing: plan_missing names `lake build L4Factoidal.FrameCost.ScrollPlan`")
def _():
    import tempfile
    with tempfile.TemporaryDirectory() as empty:
        reason = fb.plan_missing(KEEP_PAGE, empty)
    assert reason and "lake build L4Factoidal.FrameCost.ScrollPlan" in reason and "formal/lean4" in reason, reason
    assert "\n" not in reason, reason


@case("plan olean present, or a page with no scroll keep: plan_missing is None")
def _():
    import tempfile
    with tempfile.TemporaryDirectory() as lean:
        os.makedirs(os.path.join(lean, "L4Factoidal/FrameCost"))
        open(os.path.join(lean, fb.PLAN_MODULE), "wb").close()
        assert fb.plan_missing(KEEP_PAGE, lean) is None
    assert fb.plan_missing({"name": "s", "frames": 1, "step": 17, "scroll": {"step": 8}}) is None
    assert fb.plan_missing({"name": "n", "frames": 1, "step": 17}) is None


@case("plan olean missing: evaluate gives NOT RUN with the command (exit 0, 1 with require_all)")
def _():
    import tempfile
    with tempfile.TemporaryDirectory() as empty:
        reason = fb.plan_missing(KEEP_PAGE, empty)
    budgets = {"pages": {"k": {"keptEngineCalls": {"max": 4}, "keptWaitFrames": {"max": 0}}}}
    entry = cli.not_run_page(KEEP_PAGE, budgets, reason)
    measure = {"pages": {"k": entry}, "engine": {"metrics": {}, "notRun": {}}}
    lines, code = fb.evaluate(measure, budgets)
    assert [l[0] for l in lines] == ["NOT RUN", "NOT RUN"], lines
    assert all("lake build L4Factoidal.FrameCost.ScrollPlan" in fb.format_line(l) for l in lines), lines
    assert code == 0, code
    lines, code = fb.evaluate(measure, budgets, require_all=True)
    assert code == 1, code


@case("plan olean missing: gate prints FAIL with the build command for each budget and exits 1")
def _():
    import contextlib
    import io
    import tempfile
    with tempfile.TemporaryDirectory() as work:
        reason = fb.plan_missing(KEEP_PAGE, work)
        budgets = {"pages": {"k": {"keptEngineCalls": {"max": 4}, "keptWaitFrames": {"max": 0}},
                             "p": {"packetBytesMax": {"max": 100}, "presentationTurns": {"max": 3}}}}
        measure = {"pages": {"k": cli.not_run_page(KEEP_PAGE, budgets, reason),
                             # a page that ran without --instructions: its NOT RUN stays NOT RUN
                             "p": {"metrics": {"packetBytesMax": 50}, "reported": {},
                                   "notRun": {"presentationTurns": "run with --instructions"}}},
                   "engine": {"metrics": {}, "notRun": {}}}
        paths = {}
        for name, value in (("budgets", budgets), ("measured", measure), ("pages", [])):
            paths[name] = os.path.join(work, name + ".json")
            json.dump(value, open(paths[name], "w"))
        args = argparse.Namespace(measured=paths["measured"], budgets=paths["budgets"], pages=paths["pages"],
                                  require_all=False)
        text = io.StringIO()
        with contextlib.redirect_stdout(text):
            code = cli.gate(args)
    out = text.getvalue().splitlines()
    k_lines = [l for l in out if "  k  " in l]
    assert code == 1, (code, out)
    assert len(k_lines) == 2 and all(l.startswith("FAIL") for l in k_lines), out
    assert all("lake build L4Factoidal.FrameCost.ScrollPlan" in l for l in k_lines), k_lines
    assert any(l.startswith("NOT RUN") and "presentationTurns" in l for l in out), out
    assert any(l.startswith("PASS") and "packetBytesMax" in l for l in out), out
    assert any(l.startswith("checks: 4 total") and "2 fail" in l for l in out), out


@case("reportOnly: inputInstructionsMax of ident-sound is reported, not gated; it is gated on ident-sound-input")
def _():
    metrics, reported = {"inputInstructionsMax": 6875, "layoutsPerInputMax": 2}, {"renderMsMedian": 3.0}
    cli.report_only({"reportOnly": ["inputInstructionsMax", "absent"]}, metrics, reported)
    assert metrics == {"layoutsPerInputMax": 2}, metrics
    assert reported["notGated"] == {"inputInstructionsMax": 6875}, reported
    pages = {p["name"]: p for p in json.load(open(os.path.join(fb.REPO, "tools/frame-budget/pages.json")))}
    budgets = json.load(open(os.path.join(fb.REPO, "tools/frame-budget/budgets.json")))["pages"]
    sound, quiet = pages["ident-sound"], pages["ident-sound-input"]
    assert sound["reportOnly"] == ["inputInstructionsMax"] and sound["start"]["dangerouslyPermitAudio"] is True
    assert "dangerouslyPermitAudio" not in quiet["start"] and quiet["actions"] == sound["actions"], quiet
    assert (quiet["html"], quiet["step"], quiet["frames"]) == (sound["html"], sound["step"], sound["frames"])
    assert "inputInstructionsMax" not in budgets["ident-sound"]
    assert list(budgets["ident-sound-input"]) == ["inputInstructionsMax"]


if __name__ == "__main__":
    failed = [r for r in RESULTS if not r[0]]
    for ok, name, detail in RESULTS:
        print("%s  %s%s" % ("pass" if ok else "FAIL", name, "" if ok else "\n      " + detail))
    print("%d pass, %d fail (out of %d)" % (len(RESULTS) - len(failed), len(failed), len(RESULTS)))
    sys.exit(1 if failed else 0)
