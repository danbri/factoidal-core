#!/usr/bin/env python3
"""Evidence values of the Foafnaut portfolio (issue
https://github.com/danbri/factoidal-core/issues/1570; record
docs/designissues/2026-12-09-portfolio.md, section 4).

Every number on a portfolio page is written by this tool, between the comments
`<!-- evidence:NAME -->` and `<!-- /evidence -->`, from `pages/portfolio/evidence.json`. The
JSON is made from the source data by the `update-*` commands; it is the snapshot that the pages
show (the pages work with no network).

    portfolio-evidence.py update-wpt --runs runs.csv --meta meta.json
        runs.csv and the newest valid full run's meta.json, from branch wpt-scores of
        danbri/factoidal-builds:
        https://raw.githubusercontent.com/danbri/factoidal-builds/wpt-scores/runs.csv
    portfolio-evidence.py update-browsers --full RESULT.json.gz --chrome C.json --firefox F.json --safari S.json
                    --chrome-url U --chrome-version V (and the same for firefox and safari)
        the run's full result file (result_url in runs.csv) and the wpt.fyi summary_v2 files of
        Chrome, Firefox and Safari at the same WPT commit (https://wpt.fyi/api/runs?sha=SHA&product=B,
        field results_url). Shares of every browser over Chrome's subtest count, as the run's own
        denominator; a browser's passes in a test are capped at Chrome's count for that test.
    portfolio-evidence.py update-layout --demo ID --summary layout-diff/summary.json
        a tools/layout-diff.py compare summary of the demo's page against Chromium
    portfolio-evidence.py update-capture --demo ID --capture-json FILE
        the result of tools/portfolio-check.py for one demo (engine commit, errors, colours)
    portfolio-evidence.py render       fill the pages from evidence.json (and the claims register)
    portfolio-evidence.py --check      exit 1 when a page differs from what render writes, or a
                                       named theorem is not at its line
"""
import csv, html, json, re, sys, tomllib
from datetime import datetime
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DIR = ROOT / "labs/demos/foafnaut/pages/portfolio"
EVIDENCE = DIR / "evidence.json"
BLOB = "https://github.com/danbri/factoidal-core/blob/main/"
ISSUE = "https://github.com/danbri/factoidal-core/issues/"

# The demos in order. A page is listed only when it is in this list with listed=True and its
# Linux check passed (evidence.json "captures"). Order: record section 2.
DEMOS = [
    {"id": "02-layout", "part": "Part 1. Standards competence", "title": "CSS layout", "listed": True,
     "text": "The browser lays out CSS grid, flexbox and tables with its own layout engine, as Chrome does.",
     "checked": "Drawn by this browser's engine and by Chrome at a desktop width and a phone width; the size and "
                "place of every box compared.",
     "standards": [("CSS Grid Layout Module Level 2", "https://www.w3.org/TR/css-grid-2/", "W3C CSS Working Group"),
                   ("CSS Flexible Box Layout Module Level 1", "https://www.w3.org/TR/css-flexbox-1/", "W3C CSS Working Group"),
                   ("CSS 2.1, tables", "https://www.w3.org/TR/CSS21/tables.html", "W3C CSS Working Group")],
     "limits": [{"text": "A table's box does not hold its caption, and the automatic column widths of a table with "
                         "spanned cells differ a little from Chrome's; a list's indent is a margin, not padding.",
                 "issue": 1572}]},
    {"id": "03-scripts", "part": "Part 1. Standards competence", "title": "Writing systems", "listed": True,
     "text": "The browser shapes and orders text in many writing systems: right to left, joined letters, "
             "marks, and scripts with no spaces between words.",
     "checked": "Drawn by this browser's engine and by Chrome with the same font files; the width of each line of "
                "text compared.",
     "theorems": ["bidi-visual-order-permutation", "bidi-isolated-pieces-blocks", "dir-auto-form-control-value"],
     "standards": [("Unicode Bidirectional Algorithm (UAX 9)", "https://www.unicode.org/reports/tr9/", "Unicode Consortium"),
                   ("CSS Text Module Level 3", "https://www.w3.org/TR/css-text-3/", "W3C CSS Working Group")],
     "limits": [{"text": "Devanagari and Bengali conjuncts are not formed, Bengali vowel signs that stand before "
                         "their consonant are drawn after it, and Thai is not broken into lines.", "issue": 1573}]},
    {"id": "04-svg", "part": "Part 1. Standards competence", "title": "SVG", "listed": True,
     "text": "The browser draws SVG in the page: gradients, curves, strokes, transforms, clipping, opacity and "
             "text on a path.",
     "checked": "Drawn by this browser's engine and by Chrome; the pixels of each drawing compared.",
     "standards": [("Scalable Vector Graphics (SVG) 2", "https://www.w3.org/TR/SVG2/", "W3C SVG Working Group")],
     "limits": [{"text": "SVG text is drawn in the regular sans-serif face whatever its font-weight, font-style "
                         "and serif family; a clip path must be one rectangle.", "issue": 1574},
                {"text": "A polyline or polygon of more than 64 points is refused.", "issue": 1571}]},
    {"id": "05-forms", "part": "Part 1. Standards competence", "title": "Forms that work", "listed": True,
     "text": "Form controls, their constraints and the form APIs work as the HTML standard says.",
     "checked": "The answers of the page script in this browser compared with Chrome's answers to the same page.",
     "theorems": ["text-control-backspace-logical"],
     "standards": [("HTML Living Standard, forms", "https://html.spec.whatwg.org/multipage/forms.html", "WHATWG")],
     "limits": [{"text": "Text fields and text areas have a fixed height, so a page that sets their font size or "
                         "padding gets text that overflows the field; this page keeps the default size.", "issue": 1575}]},
    {"id": "06-xslt4", "part": "Part 3. Built into the browser", "title": "XSLT 4.0 in the browser",
     "listed": True, "ext": "xml",
     "text": "This browser runs XSLT 4.0 stylesheets: an XML page becomes an HTML page in the browser. Other "
             "browsers implement XSLT 1.0 at most, and Chrome no longer runs XSLT.",
     "checked": "The stylesheet run by this browser's engine and the result drawn; Chrome's picture of the same "
                "XML file kept.",
     "standards": [("XSL Transformations (XSLT) Version 4.0", "https://qt4cg.org/specifications/xslt-40/",
                    "W3C QT4 Community Group"),
                   ("XML Path Language (XPath) 4.0", "https://qt4cg.org/specifications/xquery-40/xpath-40.html",
                    "W3C QT4 Community Group")],
     "limits": []},
    {"id": "09-equation", "part": "Part 3. Built into the browser",
     "title": "A thrown ball: formulas that the browser combines", "listed": True, "ext": "xml",
     "text": "An XML file holds three formulas of a thrown ball with their units. The browser runs an XSLT 4.0 "
             "stylesheet that calls its built-in computer algebra to differentiate, substitute, multiply out, "
             "check units and solve equations, and draws the formulas and an animated flight; sliders choose "
             "the constants.",
     "checked": "The stylesheet run by this browser's engine and the result drawn; a test clicks a button of a "
                "slider and checks that another flight is shown (tools/portfolio-equation-check.ts).",
     "standards": [("XSL Transformations (XSLT) Version 4.0", "https://qt4cg.org/specifications/xslt-40/",
                    "W3C QT4 Community Group"),
                   ("Mathematical Markup Language (MathML) Version 3.0, Content Markup",
                    "https://www.w3.org/TR/MathML3/chapter4.html", "W3C"),
                   ("Scalable Vector Graphics (SVG) 2", "https://www.w3.org/TR/SVG2/", "W3C SVG Working Group")],
     "limits": [{"text": "The computer algebra solves equations of degree 1 and 2 only, does not integrate or "
                         "factor, and gives a sum only between number bounds.", "issue": 1594},
                {"text": "A formula is not yet edited by hand on the page.", "issue": 1595},
                {"text": "A range input is drawn as an empty box and takes no drag or arrow key; the page has "
                         "buttons beside each one.", "issue": 1603}]},
    {"id": "08-sparql", "part": "Part 3. Built into the browser", "title": "A SPARQL query page",
     "listed": True,
     "text": "The browser includes a SPARQL query engine. The page foafnaut://sparql runs a query on a small "
             "sample of data and shows the plan, step by step.",
     "checked": "The answers of the built-in engine to the example queries compared with rdflib, an independent "
                "SPARQL engine, on the same data.",
     "theorems": ["sparql-eval-lawful-dataset"],
     "standards": [("SPARQL 1.1 Query Language", "https://www.w3.org/TR/sparql11-query/", "W3C")],
     "limits": [{"text": "The browser does not yet read the linked data of a web page (JSON-LD, RDFa, microdata) "
                         "into this engine; the page queries its built-in sample.", "issue": 1576}]},
    {"id": "09-glyph-warp", "part": "Part 3. Built into the browser", "title": "Letters that bend",
     "listed": True,
     "text": "The browser draws each letter from its outline with its own engine, so a page of the browser "
             "itself can bend the letters while they move. The page foafnaut://warp does this live; web pages "
             "do not get this interface.",
     "checked": "The animation drawn frame by frame by this browser's native engine on Linux; an engine test "
                "checks that web pages, frames and opened windows have no access to the interface, and that the "
                "page draws nothing while its motion is off.",
     "source_theorems": [("labs/demos/foafnaut/WebScripts.lean", "WebScripts.startLimits_privileged"),
                         ("labs/demos/foafnaut/WebScripts.lean", "WebScripts.frameLimits_unprivileged")],
     "standards": [],
     "limits": [{"text": "Only the browser's own pages have this interface; a web page cannot ask for it.",
                 "issue": 1562}]},
]
PARTS = ["Part 1. Standards competence", "Part 2. The real web on phones",
         "Part 3. Built into the browser", "Part 4. How the pages were checked"]

# WPT directories shown: every top-level directory with at least this many subtests in Chrome.
WPT_DIR_MIN = 10000
WPT_NAMES = {"css": "CSS", "html": "HTML", "dom": "DOM", "svg": "SVG", "url": "URL",
             "encoding": "Encoding", "wasm": "WebAssembly", "editing": "Editing",
             "WebCryptoAPI": "Web Crypto", "third_party": "Third-party test sets",
             "selection": "Selection", "shadow-dom": "Shadow DOM", "webnn": "Web Neural Network",
             "fetch": "Fetch", "webdriver": "WebDriver", "mathml": "MathML", "webaudio": "Web Audio"}


def esc(s):
    return html.escape(str(s), quote=True)


def num(n):
    return f"{int(n):,}"


def load():
    return json.loads(EVIDENCE.read_text()) if EVIDENCE.exists() else {}


def save(ev):
    EVIDENCE.write_text(json.dumps(ev, indent=1, sort_keys=True) + "\n")


# ---------------------------------------------------------------- update commands

def update_wpt(ev, runs_path, meta_path):
    rows = [r for r in csv.DictReader(open(runs_path, newline=""))
            if r["suite"] == "wpt" and r["valid"] == "true" and r["kind"] == "full"
            and r["platform"] == "linux-x86_64"]
    if not rows:
        sys.exit("runs.csv: no valid full WPT run on linux-x86_64")
    rows.sort(key=lambda r: r["started_utc"])
    last = rows[-1]
    meta = json.load(open(meta_path))
    if meta["row"]["run_id"] != last["run_id"]:
        sys.exit(f"meta.json is of run {meta['row']['run_id']}, the newest valid full run is {last['run_id']}")
    dirs = []
    for name, d in meta["directories"].items():
        if d["chrome"] >= WPT_DIR_MIN:
            dirs.append({"dir": name, "chrome": d["chrome"], "passed": d["passed"]})
    dirs.sort(key=lambda d: -d["chrome"])
    ev["wpt"] = {
        "run_id": last["run_id"], "started_utc": last["started_utc"],
        "engine_commit": last["factoidal_commit"], "wpt_commit": last["wpt_commit"],
        "passed": int(last["passed"]), "denominator": int(last["denominator"]),
        "share_pct": float(last["share_pct"]), "share_ex_encoding_pct": float(last["share_ex_encoding_pct"]),
        "names_total": int(last["names_total"]), "names_run": int(last["names_run"]),
        "workflow_run_url": last["workflow_run_url"], "meta_url": last["meta_url"],
        "result_url": last["result_url"],
        "trend": [{"t": r["started_utc"], "share": float(r["share_pct"]),
                   "ex": float(r["share_ex_encoding_pct"]), "commit": r["factoidal_commit"][:8]} for r in rows],
        "dirs": dirs, "dir_min": WPT_DIR_MIN,
    }


# Areas (path prefixes of WPT) whose share the pages show, for each browser.
AREAS = {
    "all": ("All directories", "/"), "css": ("CSS", "/css/"), "css-grid": ("CSS grid", "/css/css-grid/"),
    "css-flexbox": ("CSS flexbox", "/css/css-flexbox/"), "css-tables": ("CSS tables", "/css/css-tables/"),
    "css-text": ("CSS text", "/css/css-text/"), "css-writing-modes": ("CSS writing modes", "/css/css-writing-modes/"),
    "css-fonts": ("CSS fonts", "/css/css-fonts/"), "css-color": ("CSS color", "/css/css-color/"),
    "css-backgrounds": ("CSS backgrounds and borders", "/css/css-backgrounds/"), "svg": ("SVG", "/svg/"),
    "forms": ("HTML forms", "/html/semantics/forms/"), "webcrypto": ("Web Crypto", "/WebCryptoAPI/"),
    "mathml": ("MathML", "/mathml/"), "webaudio": ("Web Audio", "/webaudio/"),
}
BROWSERS = ["chrome", "firefox", "safari"]


def update_browsers(ev, full_path, summaries):
    import gzip
    full = json.load(gzip.open(full_path))
    if "wpt" not in ev or full["notes"]["run_id"] != ev["wpt"]["run_id"]:
        sys.exit("the full result file is not of the run in evidence.json (run update-wpt first)")
    ours = full["passing"]
    data = {b: json.load(open(summaries[b])) for b in BROWSERS}
    ch = data["chrome"]
    total = sum(v["c"][1] for v in ch.values())
    if total != full["denominator"]["subtests"]:
        sys.exit(f"Chrome summary has {total} subtests, the run's denominator is {full['denominator']['subtests']}")
    def area(pred):
        keys = [k for k in ch if pred(k)]
        den = sum(ch[k]["c"][1] for k in keys)
        r = {"den": den, "ours": sum(v[0] for k, v in ours.items() if pred(k))}
        for b in BROWSERS:
            r[b] = sum(min(data[b].get(k, {"c": [0, 0]})["c"][0], ch[k]["c"][1]) for k in keys)
        return r
    areas = {a: area(lambda k, pre=pre: k.startswith(pre)) for a, (label, pre) in AREAS.items()}
    areas["ex-encoding"] = area(lambda k: not k.startswith("/encoding/"))
    dirs = {d["dir"]: area(lambda k, pre="/" + d["dir"] + "/": k.startswith(pre)) for d in ev["wpt"]["dirs"]}
    ev["browsers"] = {"areas": areas, "dirs": dirs, "sources": {b: summaries[b + "_url"] for b in BROWSERS},
                      "versions": {b: summaries[b + "_version"] for b in BROWSERS}}


def update_layout(ev, demo, summary_path):
    ev.setdefault("layout", {})[demo] = json.load(open(summary_path))


def update_capture(ev, demo, capture_path):
    ev.setdefault("captures", {})[demo] = json.load(open(capture_path))


# ---------------------------------------------------------------- claims register

def claims():
    reg = tomllib.loads((ROOT / "foundation/claims.toml").read_text())
    return {c["id"]: c for c in reg["claim"]}


def theorem_line(path, theorem):
    """The 1-based line of `theorem NAME` (last name component) in path, or None."""
    short = theorem.rsplit(".", 1)[-1]
    pat = re.compile(r"^\s*(?:private\s+)?theorem\s+" + re.escape(short) + r"\b")
    for i, line in enumerate((ROOT / path).read_text().splitlines(), 1):
        if pat.match(line):
            return i
    return None


def theorem_link(claim_id):
    c = claims()[claim_id]
    line = theorem_line(c["file"], c["theorem"])
    if line is None:
        raise SystemExit(f"claims.toml {claim_id}: theorem {c['theorem']} not found in {c['file']}")
    return (f'<a href="{BLOB}{esc(c["file"])}#L{line}"><code>{esc(c["theorem"])}</code></a> '
            f'(claims register entry <code>{esc(claim_id)}</code>)')


# ---------------------------------------------------------------- page fragments

def date_of(t):
    return datetime.strptime(t[:10], "%Y-%m-%d").strftime("%-d %B %Y")


def wpt_claim(ev):
    w = ev["wpt"]
    r = ev["browsers"]["areas"]["all"]
    return (f'<p class="claim">On the full Web Platform Tests this browser passes {num(w["passed"])} of '
            f'{num(w["denominator"])} subtests ({w["share_pct"]:.1f}%); on the same subtests Safari passes '
            f'{pct(r, "safari"):.1f}%, Firefox {pct(r, "firefox"):.1f}% and Chrome {pct(r, "chrome"):.1f}% '
            f'(run of {date_of(w["started_utc"])}, engine commit <code>{w["engine_commit"][:8]}</code>).</p>')


def wpt_big(ev):
    w = ev["wpt"]
    return (f'<p class="big">{w["share_pct"]:.1f}% <span>of {num(w["denominator"])} subtests</span></p>\n'
            f'<p class="big">{w["share_ex_encoding_pct"]:.1f}% <span>without the <code>encoding/</code> '
            f'directory, which holds about half of all subtests</span></p>')


def wpt_trend(ev):
    w = ev["wpt"]
    pts = w["trend"]
    W, H, L, R, T, B = 420, 260, 40, 8, 12, 30
    lo, hi = 50.0, 100.0
    t0 = datetime.strptime(pts[0]["t"][:19], "%Y-%m-%dT%H:%M:%S").timestamp()
    t1 = datetime.strptime(pts[-1]["t"][:19], "%Y-%m-%dT%H:%M:%S").timestamp()
    def x(t):
        s = datetime.strptime(t[:19], "%Y-%m-%dT%H:%M:%S").timestamp()
        return L + (W - L - R) * (s - t0) / max(1.0, t1 - t0)
    def y(v):
        return T + (H - T - B) * (hi - v) / (hi - lo)
    out = [f'<svg viewBox="0 0 {W} {H}" xmlns="http://www.w3.org/2000/svg" role="img" '
           f'aria-label="Share of subtests passed, each valid full run">']
    for v in range(50, 101, 10):
        out.append(f'<line x1="{L}" y1="{y(v):.1f}" x2="{W-R}" y2="{y(v):.1f}" stroke="#e6e2da" stroke-width="1"/>')
        out.append(f'<text x="{L-6}" y="{y(v)+5:.1f}" font-size="13" text-anchor="end" fill="#5a6272">{v}%</text>')
    # Date ticks: the first day of each week shown, from the first run.
    seen = []
    for p in pts:
        d = p["t"][:10]
        if not seen or (datetime.strptime(d, "%Y-%m-%d") - datetime.strptime(seen[-1], "%Y-%m-%d")).days >= 7:
            seen.append(d)
    for d in seen:
        xx = x(d + "T00:00:00")
        if xx < L:
            xx = L
        out.append(f'<text x="{xx:.1f}" y="{H-12}" font-size="13" text-anchor="middle" fill="#5a6272">'
                   f'{datetime.strptime(d, "%Y-%m-%d").strftime("%-d %b")}</text>')
    for key, colour in (("share", "#1f4fa8"), ("ex", "#c98a12")):
        # A path, not a polyline: the engine refuses a polyline of more than 64 points
        # (https://github.com/danbri/factoidal-core/issues/1571).
        path = " ".join(("M" if i == 0 else "L") + f'{x(p["t"]):.1f},{y(max(lo, p[key])):.1f}' for i, p in enumerate(pts))
        out.append(f'<path d="{path}" fill="none" stroke="{colour}" stroke-width="2.5"/>')
    lx = W - R - 140
    out.append(f'<rect x="{lx}" y="{y(66)-4:.1f}" width="14" height="4" fill="#1f4fa8"/>'
               f'<text x="{lx+20}" y="{y(66)+2:.1f}" font-size="14" fill="#1d2330">all subtests</text>')
    out.append(f'<rect x="{lx}" y="{y(60)-4:.1f}" width="14" height="4" fill="#c98a12"/>'
               f'<text x="{lx+20}" y="{y(60)+2:.1f}" font-size="14" fill="#1d2330">without encoding/</text>')
    out.append("</svg>")
    first, lastp = pts[0], pts[-1]
    out.append(f'<p class="caption">{len(pts)} valid full runs on Linux x86-64, from {date_of(first["t"])} '
               f'({first["share"]:.1f}%) to {date_of(lastp["t"])} ({lastp["share"]:.1f}%). The line starts at 50%. '
               f'The number of subtests also grows as the suite grows.</p>')
    return "\n".join(out)


BNAME = {"ours": "Foafnaut", "chrome": "Chrome", "firefox": "Firefox", "safari": "Safari"}
BCOLOUR = {"ours": "#1f4fa8", "chrome": "#8a8f99", "firefox": "#b5651d", "safari": "#3d8a6b"}


def pct(r, b):
    return 100 * r[b] / r["den"] if r["den"] else 0.0


def wpt_dirs(ev):
    w, br = ev["wpt"], ev["browsers"]
    rows = ['<div class="scroll"><table class="data small"><tr><th>Directory (subtests)</th>'
            + "".join(f'<th class="n">{BNAME[b]}</th>' for b in ["ours"] + BROWSERS) + "</tr>"]
    for d in w["dirs"]:
        r = br["dirs"][d["dir"]]
        name = WPT_NAMES.get(d["dir"], d["dir"])
        best = max(round(pct(r, b), 1) for b in ["ours"] + BROWSERS)
        top = {b: round(pct(r, b), 1) == best for b in ["ours"] + BROWSERS}
        cells = "".join(f'<td class="n">{"<b>" if top[b] else ""}{pct(r, b):.1f}%{"</b>" if top[b] else ""}</td>'
                        for b in ["ours"] + BROWSERS)
        rows.append(f'<tr><td>{esc(name)}<br><span class="sub">{num(r["den"])}</span></td>{cells}</tr>')
    rows.append("</table></div>")
    rows.append(f'<p class="caption">Every top-level directory with {num(w["dir_min"])} subtests or more in Chrome, '
                f'largest first. Share of the subtests that Chrome reports; the highest share in each row is bold. '
                f'The full table of all directories is in the run record (link below).</p>')
    return "\n".join(rows)


def bars(ev, area_ids, caption):
    """Horizontal bars: for each area, the share of each browser."""
    br = ev["browsers"]["areas"]
    W, row, gap = 420, 22, 16
    order = ["ours"] + BROWSERS
    H = len(area_ids) * (len(order) * row + gap + 24)
    out = [f'<svg viewBox="0 0 {W} {H}" xmlns="http://www.w3.org/2000/svg" role="img">']
    yy = 0
    for a in area_ids:
        r = br[a]
        label = AREAS[a][0] if a in AREAS else "All directories except encoding/"
        out.append(f'<text x="0" y="{yy+16}" font-size="15" font-weight="bold" fill="#14213d">{esc(label)} '
                   f'({num(r["den"])} subtests)</text>')
        yy += 24
        for b in order:
            v = pct(r, b)
            bw = (W - 74 - 58) * v / 100
            out.append(f'<text x="0" y="{yy+15}" font-size="14" fill="#1d2330">{BNAME[b]}</text>')
            out.append(f'<rect x="74" y="{yy+3}" width="{bw:.1f}" height="{row-7}" fill="{BCOLOUR[b]}"/>')
            out.append(f'<text x="{74+bw+6:.1f}" y="{yy+15}" font-size="14" fill="#1d2330">{v:.1f}%</text>')
            yy += row
        yy += gap
    out.append("</svg>")
    out.append(f'<p class="caption">{caption}</p>')
    return "\n".join(out)


def browser_note(ev):
    v = ev["browsers"]["versions"]
    src = ev["browsers"]["sources"]
    return (f'Chrome {esc(v["chrome"])}, Firefox {esc(v["firefox"])} and Safari {esc(v["safari"])}: their runs on '
            f'<a href="https://wpt.fyi/">wpt.fyi</a> at the same WPT commit (<a href="{esc(src["chrome"])}">Chrome</a>, '
            f'<a href="{esc(src["firefox"])}">Firefox</a>, <a href="{esc(src["safari"])}">Safari</a> summary files). '
            f'Every share is over the subtests that Chrome reports, so Chrome is favoured by the denominator.')


def wpt_compare(ev):
    return bars(ev, ["all", "ex-encoding"], "Same test files, same WPT commit, same denominator. " + browser_note(ev))


def wpt_source(ev):
    w = ev["wpt"]
    return (f'<p>Run <code>{esc(w["run_id"])}</code>, started {esc(w["started_utc"])}: all {num(w["names_total"])} '
            f'test files run. Engine commit <a href="https://github.com/danbri/factoidal-core/commit/{w["engine_commit"]}">'
            f'<code>{w["engine_commit"][:8]}</code></a>, WPT commit '
            f'<a href="https://github.com/web-platform-tests/wpt/commit/{w["wpt_commit"]}"><code>{w["wpt_commit"][:8]}</code></a>, '
            f'JavaScript engine BubblePopJS (ours).</p>\n'
            f'<p>Sources: <a href="{esc(w["workflow_run_url"])}">the run</a>, '
            f'<a href="{esc(w["meta_url"])}">its record (meta.json)</a>, '
            f'<a href="{esc(w["result_url"])}">every result (JSON)</a>, '
            f'<a href="https://raw.githubusercontent.com/danbri/factoidal-builds/wpt-scores/runs.csv">all runs (runs.csv)</a>. '
            f'Method: <a href="{BLOB}skills/wpt-runs/SKILL.md">how a full run is measured</a>.</p>')


def listed(ev):
    caps = ev.get("captures", {})
    return [d for d in DEMOS if d["listed"] and caps.get(d["id"], {}).get("pass")]


def summary(ev, d):
    """One line of measured result for the cover page."""
    i, caps = d["id"], ev.get("captures", {}).get(d["id"], {})
    if i == "01-score":
        r = ev["browsers"]["areas"]["all"]
        return (f'{pct(r, "ours"):.1f}% of {num(r["den"])} subtests; Safari {pct(r, "safari"):.1f}%, '
                f'Firefox {pct(r, "firefox"):.1f}%, Chrome {pct(r, "chrome"):.1f}%')
    if "runs" in caps and caps["runs"] and next(iter(caps["runs"].values()))["runs"]:
        r = caps["runs"]["desktop"]
        return f'{r["agree"]} of {r["runs"]} text runs as wide as in Chrome'
    if caps.get("drawings") and next(iter(caps["drawings"].values())):
        worst = max(x["share"] for v in caps["drawings"].values() for x in v if x["share"] is not None)
        return f'at least {100 - 100*worst:.1f}% of each drawing\'s pixels as in Chrome'
    if caps.get("answers") and next(iter(caps["answers"].values()))["n"]:
        r = caps["answers"]["desktop"]
        return f'{r["same"]} of {r["n"]} answers the same as Chrome\'s'
    if caps.get("sparql"):
        q = caps["sparql"]["queries"]
        return f'{sum(1 for x in q if x["same"])} of {len(q)} queries answered as rdflib answers them'
    if i == "06-xslt4":
        x = xml_status_row("XSLT 4.0")
        return f'{num(x["pass"])} of {num(x["total"])} XSLT 4.0 suite tests; Chrome does not run XSLT'
    rows = layout_rows(ev, i)
    if rows:
        return " and ".join(f'{100*r["size_agreement"]:.0f}%' for r in rows.values()) + " of boxes sized as in Chrome"
    return ""


def contents(ev):
    shown = listed(ev)
    out = ['<ol class="parts">']
    for part in PARTS:
        items = [d for d in shown if d["part"] == part]
        if part == "Part 4. How the pages were checked":
            items_html = '<span><a href="evidence.html">How the pages were checked</a></span>'
        elif items:
            items_html = "".join(f'<span><a href="{d["id"]}.{d.get("ext", "html")}">{esc(d["title"])}</a>: '
                                 f'{esc(d["text"])}</span>' for d in items)
        else:
            items_html = "<span>pages in work</span>"
        out.append(f"<li>{esc(part)}{items_html}</li>")
    out.append("</ol>")
    return "\n".join(out)


def nav(ev, page_id):
    shown = listed(ev)
    ids = [d["id"] for d in shown]
    links = ['<a href="index.html">Portfolio</a>']
    if page_id in ids:
        i = ids.index(page_id)
        if i > 0:
            links.append(f'<a href="{ids[i-1]}.{shown[i-1].get("ext", "html")}">Previous: {esc(shown[i-1]["title"])}</a>')
        if i + 1 < len(ids):
            links.append(f'<a href="{ids[i+1]}.{shown[i+1].get("ext", "html")}">Next: {esc(shown[i+1]["title"])}</a>')
    elif page_id == "index" and ids:
        links = [f'<a href="{ids[0]}.html">Start: {esc(shown[0]["title"])}</a>']
    links.append('<a href="evidence.html">How the pages were checked</a>')
    return " ".join(links)


def evidence_table(ev):
    out = []
    for d in listed(ev):
        lim = "".join(f' Known limit: {esc(l["text"])} (<a href="{ISSUE}{l["issue"]}">issue {l["issue"]}</a>).'
                      for l in d.get("limits", []))
        out.append(f'<h2><a href="{d["id"]}.{d.get("ext", "html")}">{esc(d["title"])}</a></h2>\n'
                   f'<p>{esc(d["text"])}</p>\n<p class="caption">Checked: {esc(d["checked"])}{lim}</p>')
    return "\n".join(out) or "<p>No page is listed yet.</p>"


def demo(i):
    return next(d for d in DEMOS if d["id"] == i)


def layout_rows(ev, i):
    return {r["variant"]: r for r in ev.get("layout", {}).get(i, {}).get("rows", [])}


VNAME = {"desktop": "desktop width (1000 CSS px)", "phone": "phone width (390 CSS px)"}


def layout_claim(ev, i):
    rows = layout_rows(ev, i)
    if not rows:
        return '<p class="claim">Not measured yet.</p>'
    parts = [f'{100*r["size_agreement"]:.0f}% at {VNAME.get(v, v)}' for v, r in rows.items()]
    return (f'<p class="claim">Of the boxes on this page, {" and ".join(parts)} have the width and height that '
            f'Chrome gives them, within 4 CSS px.</p>')


def layout_pictures(ev, i):
    out = []
    for v in ("desktop", "phone"):
        f = DIR / "img" / f"{i}-{v}.png"
        if f.exists():
            out.append(f'<div class="figure"><img src="img/{i}-{v}.png" alt="This browser and Chrome, '
                       f'{VNAME.get(v, v)}" style="width:100%"><p class="caption">{VNAME.get(v, v)[:1].upper() + VNAME.get(v, v)[1:]}: '
                       f'this browser (left) and Chrome (right), the page above this section.</p></div>')
    return "\n".join(out) or "<p>No pictures yet.</p>"


def layout_source(ev, i):
    rows = layout_rows(ev, i)
    c = ev.get("captures", {}).get(i, {})
    lines = []
    for v, r in rows.items():
        lines.append(f'<li>{esc(VNAME.get(v, v))}: {num(r["drawn_ref"])} boxes drawn by Chrome; same size within 4 CSS px: '
                     f'{100*r["size_agreement"]:.1f}%; same size and position: {100*r["box_agreement"]:.1f}%; '
                     f'pixels that differ: {100*r["pixel_diff"]:.1f}%; layout similarity (SSIM): {r["layout_similarity"]}.</li>')
    return (f'<p>Measured with <a href="{BLOB}tools/layout-diff.py">tools/layout-diff.py</a> on this page, through '
            f'<a href="{BLOB}tools/portfolio-check.py">tools/portfolio-check.py</a>: this browser\'s native engine '
            f'(commit <code>{esc(c.get("engine_commit", "?")[:8])}</code>) against Chromium '
            f'{esc(ev.get("layout", {}).get(i, {}).get("reference", "(Playwright build)"))}, with the same fonts. A box is '
            f'the rectangle that <code>getBoundingClientRect()</code> gives for an element, read by page script in each '
            f'browser. A position difference below a box often only follows a height difference above it.</p>'
            f'<ul>{"".join(lines)}</ul>')


def area_bars(ev, i):
    return bars(ev, demo(i)["areas"], "WPT subtests of these directories in the run of " + date_of(ev["wpt"]["started_utc"])
                + ". " + browser_note(ev))


def area_table(ev, i):
    br = ev["browsers"]["areas"]
    rows = ['<table class="tt"><caption>Numbers aligned right: WPT subtests of the features on this page</caption>'
            '<thead><tr><th>Directory</th><th>Subtests</th><th>Passed here</th><th>Share</th></tr></thead><tbody>']
    tot = [0, 0]
    for a in demo(i)["areas"]:
        r = br[a]
        tot[0] += r["den"]; tot[1] += r["ours"]
        rows.append(f'<tr><td>{esc(AREAS[a][1])}</td><td class="n">{num(r["den"])}</td><td class="n">{num(r["ours"])}</td>'
                    f'<td class="n">{pct(r, "ours"):.1f}%</td></tr>')
    rows.append(f'<tr><th>Total</th><td class="n"><b>{num(tot[0])}</b></td><td class="n"><b>{num(tot[1])}</b></td>'
                f'<td class="n"><b>{100*tot[1]/tot[0]:.1f}%</b></td></tr></tbody></table>')
    return "\n".join(rows)


def layout_limit(ev, i):
    lim = demo(i).get("limits", [])
    if not lim:
        return ""
    return '<div class="limit"><b>Known limits.</b> ' + " ".join(
        f'{esc(l["text"])} (<a href="{ISSUE}{l["issue"]}">issue {l["issue"]}</a>)' for l in lim) + "</div>"


def theorems(ev, i):
    reg = claims()
    out = []
    for cid in demo(i).get("theorems", []):
        c = reg[cid]
        # The first sentence of each text only: the full text can hold test counts, and the pages
        # show no measured figures (owner, 2026-12-09). The full text is behind the link.
        first = lambda t: re.split(r"(?<=[.])\s", " ".join(t.split()), maxsplit=1)[0]
        out.append(f'<div class="theorem"><p>{theorem_link(cid)}</p><p><b>Says:</b> {esc(first(c["says"]))}</p>'
                   f'<p><b>Does not say:</b> {esc(first(c["does_not_say"]))}</p></div>')
    return "\n".join(out)


def source_theorem(path, name):
    """A theorem not in the claims register: its line and its doc comment's "Says:" and
    "Does not say:" text, read from the source file."""
    text = (ROOT / path).read_text()
    lines = text.splitlines()
    line = theorem_line(path, name)
    if line is None:
        raise SystemExit(f"{path}: theorem {name} not found")
    before = "\n".join(lines[:line - 1])
    doc = before[before.rindex("/--") + 3:before.rindex("-/")]
    doc = " ".join(doc.split())
    says = doc.split("Says:", 1)[1].split("Does not say:")[0].strip() if "Says:" in doc else doc
    not_say = doc.split("Does not say:", 1)[1].strip() if "Does not say:" in doc else ""
    return line, says, not_say


def src_theorems(ev, i):
    out = []
    for path, full in demo(i).get("source_theorems", []):
        line, says, not_say = source_theorem(path, full.rsplit(".", 1)[-1])
        out.append(f'<div class="theorem"><p><a href="{BLOB}{esc(path)}#L{line}"><code>{esc(full)}</code></a> '
                   f'(not in the claims register)</p><p><b>Says:</b> {esc(says)}</p>'
                   + (f'<p><b>Does not say:</b> {esc(not_say)}</p>' if not_say else "") + "</div>")
    return "\n".join(out)


def crypto_claim(ev, i):
    ans = ev.get("captures", {}).get(i, {}).get("answers")
    if not ans:
        return '<p class="claim">Not measured yet.</p>'
    parts = [f'{r["same"]} of {r["n"]} at {VNAME.get(v, v)}' for v, r in ans.items()]
    return (f'<p class="claim">Web Crypto in this browser runs on HACL*, a formally verified library, and gives the '
            f'same answers as Chrome for the operations on this page, which use the published test vectors: '
            f'{" and ".join(parts)}.</p>')


def runs_claim(ev, i):
    runs = ev.get("captures", {}).get(i, {}).get("runs")
    if not runs:
        return '<p class="claim">Not measured yet.</p>'
    parts = [f'{r["agree"]} of {r["runs"]} at {VNAME.get(v, v)}' for v, r in runs.items()]
    return (f'<p class="claim">Of the lines of text on this page, in {demo(i)["scripts"]} writing systems, '
            f'{" and ".join(parts)} have the width and height that Chrome gives them, within 4 CSS px.</p>')


def svg_claim(ev, i):
    dr = ev.get("captures", {}).get(i, {}).get("drawings")
    if not dr:
        return '<p class="claim">Not measured yet.</p>'
    n = len(next(iter(dr.values())))
    worst = max(d["share"] for v in dr.values() for d in v if d["share"] is not None)
    moved = sum(1 for v in dr.values() for d in v if d["share"] is None)
    extra = "" if not moved else f" ({moved} drawings moved and were not compared)"
    return (f'<p class="claim">In each of the {n} SVG drawings on this page, at least {100 - 100*worst:.1f}% of the '
            f'pixels match Chrome\'s picture of the same drawing, at desktop and phone width{extra}.</p>')


def svg_tiny(ev, i):
    lines = (ROOT / "tools/render-dashboard/history.jsonl").read_text().splitlines()
    recs = [json.loads(l) for l in lines if l.strip()]
    recs = [r for r in recs if r.get("format") == "factoidal-render-score-v1" and r.get("denominator") == 496]
    if not recs:
        return "<p>No record.</p>"
    r = recs[-1]
    c = r["counts"]
    names = [("match", "Match (the W3C picture, our bands)"), ("close", "Close"), ("mismatch", "Mismatch"),
             ("needs_animation", "Animated: first frame only, counted apart"), ("refused", "Refused"),
             ("unavailable", "Unavailable")]
    rows = "".join(f'<tr><td>{esc(t)}</td><td class="n">{num(c.get(k, 0))}</td></tr>' for k, t in names)
    return (f'<p>The W3C SVG Tiny 1.2 test suite has 496 files, each with a reference picture. The newest recorded '
            f'pixel run (from <a href="{BLOB}tools/render-dashboard/history.jsonl">tools/render-dashboard/history.jsonl</a>, '
            f'{esc(r["date"])}, engine commit <code>{esc(r["commit"][:8])}</code>; the run needs a GPU, so it is not made '
            f'again for this page):</p><table class="data"><tr><th>Result</th><th class="n">Files</th></tr>{rows}</table>'
            f'<p class="caption">Bands of <a href="{BLOB}tests/browser-wpt/svg-tiny-pixels.py">svg-tiny-pixels.py</a>; '
            f'they are not a W3C verdict (W3C pass criteria are read by a person). Tracking: '
            f'<a href="{ISSUE}1166">issue 1166</a>.</p>')


def svg_source(ev, i):
    dr = ev.get("captures", {}).get(i, {}).get("drawings", {})
    c = ev.get("captures", {}).get(i, {})
    li = []
    for v, items in dr.items():
        vals = ", ".join("not compared" if d["share"] is None else f'{100*d["share"]:.2f}%' for d in items)
        li.append(f'<li>{esc(VNAME.get(v, v))}: pixels that differ, drawing by drawing: {vals}.</li>')
    return (f'<p>Measured with <a href="{BLOB}tools/portfolio-check.py">tools/portfolio-check.py</a>: this browser\'s '
            f'native engine (commit <code>{esc(c.get("engine_commit", "?")[:8])}</code>) and Chromium '
            f'(Playwright build, font hinting off, the same font files) draw the page; inside Chrome\'s box of each '
            f'drawing, a pixel differs when its colour is more than 32 of 255 levels from every pixel within 1 px of '
            f'it in Chrome\'s picture.</p><ul>{"".join(li)}</ul>')


def forms_claim(ev, i):
    ans = ev.get("captures", {}).get(i, {}).get("answers")
    if not ans:
        return '<p class="claim">Not measured yet.</p>'
    parts = [f'{r["same"]} of {r["n"]} at {VNAME.get(v, v)}' for v, r in ans.items()]
    return (f'<p class="claim">Asked {next(iter(ans.values()))["n"]} questions about this form through the standard '
            f'HTML form APIs, this browser gives the same answers as Chrome: {" and ".join(parts)}.</p>')


def forms_source(ev, i):
    c = ev.get("captures", {}).get(i, {})
    ans = c.get("answers", {})
    d = ans.get("desktop") or next(iter(ans.values()), None)
    rows = ""
    if d:
        keys = sorted(d["chrome"], key=lambda k: int(k.split("-")[1]))
        rows = "".join(f'<tr><td>{k.split("-")[1]}</td><td class="v">{esc(d["chrome"][k])}</td>'
                       f'<td>{"same" if d["ours"].get(k) == d["chrome"][k] else "differs"}</td></tr>' for k in keys)
    return (f'<p>Chrome\'s answers, read from the page in Chromium (Playwright build) by '
            f'<a href="{BLOB}tools/portfolio-check.py">tools/portfolio-check.py</a> and compared with the answers of '
            f'this browser\'s native engine (commit <code>{esc(c.get("engine_commit", "?")[:8])}</code>), at desktop '
            f'width:</p><table class="answers"><tr><th>Question</th><th>Chrome\'s answer</th><th>This browser</th></tr>'
            f'{rows}</table><p>The wording of validation messages (<code>validationMessage</code>) is left out: HTML '
            f'lets each browser choose it.</p>')


def xml_status_row(name):
    """The row of the XML family status record whose first cell starts with name: its suite and the
    measured cell (pass / fail / unsupported of total), with the record's date and commit."""
    path = "docs/designissues/2026-11-14-xml-family-status.md"
    text = (ROOT / path).read_text()
    head = re.search(r"counts\s+measured on (\d{4}-\d{2}-\d{2}) on origin/main (\w+)", text)
    for line in text.splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) >= 3 and cells[0].startswith(name):
            m = re.match(r"([\d,]+) / ([\d,]+) / ([\d,]+) of ([\d,]+)", cells[2])
            if m:
                p, f, u, t = (int(x.replace(",", "")) for x in m.groups())
                suite = re.sub(r"[`*]", "", cells[1]).split(",")[0]
                return {"pass": p, "fail": f, "unsupported": u, "total": t, "suite": suite,
                        "date": head.group(1), "commit": head.group(2), "record": BLOB + path}
    raise SystemExit(f"{path}: no row {name}")


def xslt_data(ev):
    """The standards that the portfolio pages show, one element for each (page, standard)."""
    out = []
    for d in listed(ev):
        for name, url, body in d.get("standards", []):
            out.append(f'<standard page="{d["id"]}.{d.get("ext", "html")}" title="{esc(d["title"])}" '
                       f'name="{esc(name)}" href="{esc(url)}" by="{esc(body)}"/>')
    pic = "img/06-xslt4-chrome.png" if (DIR / "img/06-xslt4-chrome.png").exists() else ""
    if pic:
        out.append(f'<chrome picture="{pic}"/>')
    return "\n".join(out)


def xslt_claim(ev, i):
    x = xml_status_row("XSLT 4.0")
    v = ev.get("captures", {}).get(i, {}).get("chrome_version", "")
    return (f'<p class="claim">This page is an XML file, and the browser makes the HTML from it by running an XSLT 4.0 '
            f'stylesheet. On the XSLT 4.0 test suite of the W3C QT4 Community Group the browser\'s engine passes '
            f'{num(x["pass"])} of {num(x["total"])} tests. Other browsers implement XSLT 1.0 at most; Chrome '
            f'{esc(v.split(".")[0])} does not run XSLT.</p>')


def sparql_claim(ev, i):
    sp = ev.get("captures", {}).get(i, {}).get("sparql")
    if not sp:
        return '<p class="claim">Not measured yet.</p>'
    q = sp["queries"]
    same = sum(1 for x in q if x["same"])
    return (f'<p class="claim">The browser has a SPARQL query engine built in, at the address foafnaut://sparql, '
            f'which shows how it plans and runs each query. Its answers to the {len(q)} example queries of that '
            f'page are the same as those of rdflib {esc(sp["rdflib"])}, an independent SPARQL engine, on the same '
            f'data: {same} of {len(q)}.</p>')


def sparql_picture(ev, i):
    f = DIR / "img" / f"{i}-page.png"
    if not f.exists():
        return ""
    return (f'<div class="figure"><img src="img/{i}-page.png" alt="The page foafnaut://sparql drawn by the browser" '
            f'style="width:100%"><p class="caption">foafnaut://sparql with its first example query (a join of four '
            f'triple patterns), drawn by this browser\'s native engine on Linux. The plan diagram, the operator table '
            f'and the capability planner\'s choices are made by the engine.</p></div>')


def sparql_table(ev, i):
    sp = ev.get("captures", {}).get(i, {}).get("sparql")
    if not sp:
        return "<p>Not measured yet.</p>"
    rows = "".join(f'<tr><td>{esc(x["name"])}<pre class="q">{esc(x["query"])}</pre></td><td class="n">{x["rows"]}</td>'
                   f'<td class="n">{x["rdflib_rows"]}</td><td>{"same" if x["same"] else "differs"}</td></tr>'
                   for x in sp["queries"])
    return (f'<p>The data: the built-in FOAF sample of the page ({sp["triples"]} triples: people, names, ages, '
            f'mailboxes, who knows whom). Rows are compared as sets with repeats; the order is not compared.</p>'
            f'<table class="answers"><tr><th>Query</th><th class="n">Rows</th><th class="n">rdflib</th><th>Answers</th></tr>'
            f'{rows}</table>')


def sparql_source(ev, i):
    c = ev.get("captures", {}).get(i, {})
    return (f'<p>The browser\'s native engine (commit <code>{esc(c.get("engine_commit", "?")[:8])}</code>) answers each '
            f'query through its own operation <code>sparqlExplain</code> (<a href="{BLOB}tools/portfolio-sparql.ts">'
            f'tools/portfolio-sparql.ts</a>); <a href="{BLOB}tools/portfolio-sparql-check.py">tools/portfolio-sparql-check.py</a> '
            f'runs the same queries in rdflib on the same Turtle, read from '
            f'<a href="{BLOB}labs/demos/foafnaut/WebSparql.lean">WebSparql.lean</a>, and compares the rows. '
            f'The W3C SPARQL 1.1 suite score of the library is not quoted here: its comparator accepts extra bindings '
            f'(<a href="{BLOB}docs/20260831-repo-review.md">review of 2026-08-31</a>).</p>')


def claim(ev, i):
    return f'<p class="claim">{esc(demo(i)["text"])}</p>'


def checked(ev, i):
    return (f'<p class="caption">How this page was checked: {esc(demo(i)["checked"])} The results are in the '
            f'<a href="{BLOB}docs/designissues/2026-12-09-portfolio.md">design record</a>.</p>')


PER_DEMO = {"claim": claim, "checked": checked,"sparql-claim": sparql_claim, "sparql-picture": sparql_picture, "sparql-table": sparql_table,
            "sparql-source": sparql_source, "src-theorems": src_theorems, "crypto-claim": crypto_claim, "xslt-claim": xslt_claim, "forms-claim": forms_claim, "forms-source": forms_source, "svg-claim": svg_claim, "svgtiny": svg_tiny, "svg-source": svg_source, "theorems": theorems, "runs-claim": runs_claim,"layout-claim": layout_claim, "layout-pictures": layout_pictures, "layout-source": layout_source,
            "area-bars": area_bars, "area-table": area_table, "layout-limit": layout_limit}


FRAGMENTS = {
    "wpt-claim": wpt_claim, "wpt-big": wpt_big, "wpt-trend": wpt_trend,
    "wpt-dirs": wpt_dirs, "wpt-compare": wpt_compare, "xslt-data": xslt_data, "evidence-table": evidence_table, "wpt-source": wpt_source, "contents": contents,
}

MARK = re.compile(r"(<!-- evidence:([a-z0-9-]+) -->)(.*?)(<!-- /evidence -->)", re.S)


def fill(text, ev):
    def one(m):
        name = m.group(2)
        if name.startswith("nav-"):
            body = nav(ev, name[4:])
        elif name in FRAGMENTS:
            body = FRAGMENTS[name](ev)
        elif any(name.startswith(k + "-") for k in PER_DEMO):
            k = next(k for k in PER_DEMO if name.startswith(k + "-"))
            body = PER_DEMO[k](ev, name[len(k) + 1:])
        else:
            raise SystemExit(f"unknown evidence name {name}")
        inline = "\n" not in m.group(3) and name.startswith("nav-")
        return m.group(1) + (body if inline else "\n" + body + "\n") + m.group(4)
    return MARK.sub(one, text)


def pages():
    return sorted(list(DIR.glob("*.html")) + list(DIR.glob("*.xml")))


def render(check):
    ev = load()
    bad = []
    for p in pages():
        old = p.read_text()
        new = fill(old, ev)
        if new != old:
            if check:
                bad.append(p.name)
            else:
                p.write_text(new)
    if check and bad:
        print("portfolio pages differ from evidence.json (run tools/portfolio-evidence.py render):", ", ".join(bad))
        return 1
    print(f"portfolio: {len(pages())} pages {'checked' if check else 'written'}, "
          f"{len(listed(ev))} demos listed")
    return 0


def main(argv):
    if not argv or argv[0] in ("-h", "--help"):
        print(__doc__)
        return 0
    if argv[0] == "--check":
        return render(True)
    if argv[0] == "render":
        return render(False)
    ev = load()
    opts = dict(zip(argv[1::2], argv[2::2]))
    if argv[0] == "update-wpt":
        update_wpt(ev, opts["--runs"], opts["--meta"])
    elif argv[0] == "update-browsers":
        summ = {b: opts["--" + b] for b in BROWSERS}
        for b in BROWSERS:
            summ[b + "_url"] = opts["--" + b + "-url"]
            summ[b + "_version"] = opts["--" + b + "-version"]
        update_browsers(ev, opts["--full"], summ)
    elif argv[0] == "update-layout":
        update_layout(ev, opts["--demo"], opts["--summary"])
    elif argv[0] == "update-capture":
        update_capture(ev, opts["--demo"], opts["--capture-json"])
    else:
        print(__doc__)
        return 2
    save(ev)
    return render(False)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
