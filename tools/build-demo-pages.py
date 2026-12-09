#!/usr/bin/env python3
"""Build the foafnaut2525 demo pages from their sources.

    tools/build-demo-pages.py          rewrite labs/demos/foafnaut/pages/*.html and feed.xml
    tools/build-demo-pages.py --check  exit 1 if a page differs

Markdown goes through tools/status-to-html.py. An SVG source is embedded in a
small HTML page. An HTML source is copied byte for byte. manifest.json lists every page, with what the engine must do.
feed.xml is written from the Foafnaut notes of the Hub (see feed() below).
"""
import html, json, os, re, subprocess, sys, tempfile

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
PAGES = os.path.join(ROOT, 'labs/demos/foafnaut/pages')
manifest = json.load(open(os.path.join(PAGES, 'manifest.json'), encoding='utf-8'))
# The tab icon of the built-in pages (HTML §4.6.7.8): the FOAF graph of the app icon.
ICON = '<link rel="icon" type="image/svg+xml" href="foafnaut-icon.svg">'
STYLE = ('body{font-family:sans-serif;margin:16px;font-size:14px;line-height:20px;color:#203040;background:white}'
         'h1{margin:0;font-size:21px;line-height:28px;color:#184078}p{margin:0;padding-top:6px}svg{display:block}')


def markdown(path):
    with tempfile.TemporaryDirectory() as temp:
        out = os.path.join(temp, 'page.html')
        subprocess.run([sys.executable, os.path.join(ROOT, 'tools/status-to-html.py'), path, out], check=True)
        return open(out, encoding='utf-8').read()


def svg(path, title):
    text = open(path, encoding='utf-8').read()
    if text.startswith('<?xml'):
        text = text[text.index('?>') + 2:].lstrip()
    return (f'<!doctype html>\n<html lang="en"><head><meta charset="utf-8"><title>{html.escape(title)}</title>{ICON}'
            f'<style>{STYLE}</style></head><body><main>\n<p><a href="index.html">Demo index</a></p>\n'
            f'<h1>{html.escape(title)}</h1>\n{text}\n</main></body></html>\n')


# The start page (owner, 2026-11-09: "The front page the browser starts at is horribly
# chaotic can you improve it please"): a few pages to start with, then the rest in five
# groups, each link with one line on what it shows. A page that a group names but the
# manifest lacks (a branch not merged yet) is left out; a manifest page that no group
# names goes under "Other pages", so no page is lost. The FOAF graph stays the first link:
# the sweeps press links[0] of this page.
SVG_TINY_SCORES = 'https://danbri.github.io/factoidal/web/hub/render-scores/#svg-tiny-pixels'
GAMES_TEST = 'https://danbri.github.io/glitchcan-minigam/'
BUILT_IN = {GAMES_TEST: 'Testing JavaScript games (on the web)', 'foafnaut://graph': 'Interactive FOAF graph', 'foafnaut://wasm': 'WebAssembly, run by the built-in engine (WasmVM)',
            SVG_TINY_SCORES: 'SVG Tiny 1.2 test suite results (on the web)'}
START = ['foafnaut://graph', 'start.html', 'raymarch.html', 'showcase.html', 'showcase-dataviz.html', 'showcase-scripts.html',
         'stress.html']
# The stress tests (owner, 2026-11-15): pages that are heavy on purpose or by nature, kept out of the
# start of the index and listed on stress.html (written below) with what makes each one heavy. Their
# addresses do not change: spinal_perf.ts, spinal_bisect.ts, realpages/pages.json and the Hub checks
# open them by name.
STRESS = ['spinal-tap-sparql.html', 'shader-gallery.html', 'webgpu-force-graph.html', 'foaf-explorer-verified.html',
          'wordmarks.html']
STRESS_WHY = {
    'spinal-tap-sparql.html': 'A long animated page: about 2,300 primitives a frame with strokes, gradients, a web font and SVG, '
                              'redrawn by a script. The measured page of core issue 450 (spinal_perf.ts, spinal_bisect.ts, the real-page survey).',
    'shader-gallery.html': 'Full-canvas fragment shaders up to 800 × 600 (1600 × 1000 if asked), with 96- and 256-step loops, every frame.',
    'webgpu-force-graph.html': 'A WebGPU compute pass over 1,000 nodes each frame, then a draw of every node and edge.',
    'foaf-explorer-verified.html': 'A script-driven graph layout with a WebAssembly check of every frame.',
    'wordmarks.html': 'The old start page: a large SVG with gradients, layered strokes and text on a path, flipped by a script every animation frame.',
}
GROUPS = [
    ('Scripts, WebGPU and WebGL', ['raymarch.html', 'search.html', 'foaf-explorer.html', 'canvas-chart.html', 'timers-and-clicks.html', 'webgpu-triangle.html',
                                   'webgl-triangle.html', 'wasm-mandelbrot.html', 'showcase-dataviz-script.html', 'shadow-and-frames.html', 'jukebox.html', 'foafnaut-ident.html', GAMES_TEST]),
    ('SVG and graphics', ['showcase-lettering.html', 'showcase-textpath.html', 'showcase-tables-svg.html', 'svg-gallery.html',
                          'svg-text-labels.html', 'solving-showcase.html', 'foaf-graph.html', 'svg-affine.html', 'svg-linear-paths.html']),
    ('Text, type and layout', ['showcase-emoji.html', 'typography-lab.xml', 'showcase-tables.html', 'showcase-images.html',
                               'showcase-image-formats.html', 'print-showcase.html', 'print-poster.html', 'markdown-sample.html', 'mathml-display.html']),
    ('XML, XSLT and data', ['foaf-people.xml', 'sparql-results.xml', 'feed.xml', 'sitemap.xml', 'lab-files.xml',
                            'engine-pipeline.xml', 'books-svg.xml', 'books-xslt4.xml', 'books-xslt1.xml']),
    ('About the engine', ['status.html', 'js-status.html', 'architecture.html', 'settings.html', 'newtab.html', 'foafnaut://wasm', SVG_TINY_SCORES]),
    ('Stress tests: heavy pages, slow to open or to scroll', STRESS),
]
# One line for each link. A page with none here uses the start of its manifest "shows".
BLURBS = {
    GAMES_TEST: 'A collection of JavaScript games, as a test. It does not work yet: the games need module scripts.',
    'foafnaut://graph': 'Drag and explore a network of people, laid out by the browser.',
    'spinal-tap-sparql.html': 'Ask Wikidata about the band through QLever, from the page. Heavy.',
    'stress.html': 'Heavy pages kept apart: the Spinal Tap page, the shader gallery, WebGPU compute and more.',
    'raymarch.html': 'A small ray-marched scene in WebGPU or WebGL 2, light by default.',
    'wordmarks.html': 'Seven Foafnaut wordmarks in one SVG, changed by a script.',
    'shader-gallery.html': 'WebGPU shaders to change and run, a ray marcher among them.',
    'showcase.html': 'What the engine draws well, and what it does not draw yet.',
    'showcase-dataviz.html': 'Charts drawn in SVG, labels and all.',
    'showcase-scripts.html': 'Arabic, Hebrew, Devanagari, Chinese and more, in both directions.',
    'search.html': 'Search seven open sources at once. A prototype: results need network access for page scripts, which is not built yet.',
    'foaf-explorer.html': 'A graph laid out by the page\'s own JavaScript; tap to bring in friends.',
    'foaf-explorer-verified.html': 'The same graph, each frame checked by WebAssembly proved in Lean to compute the overlap certificate.',
    'canvas-chart.html': 'An animated Canvas 2D chart.',
    'timers-and-clicks.html': 'Dots moved by timers, animation frames and buttons.',
    'jukebox.html': 'A playlist on the Web Audio API: MP3, Ogg Vorbis, Opus and WAV, with gapless play. Needs Web Audio in pages (issue 1169).',
    'foafnaut-ident.html': 'The Foafnaut ident: a 30 s cut-paper animation in CSS and SVG, with a Web Audio score after a click.',
    'webgpu-triangle.html': 'A spinning triangle from navigator.gpu; the browser checks each call.',
    'webgl-triangle.html': 'WebGL 1 and 2 triangles, checked by the browser.',
    'wasm-mandelbrot.html': 'A tiny WebAssembly module, run by the built-in WebAssembly engine, draws the Mandelbrot set.',
    'showcase-dataviz-script.html': 'The data visualisation, drawn by a script.',
    'shadow-and-frames.html': 'Web components with shadow roots and slots, and a sandboxed frame that talks by postMessage.',
    'showcase-lettering.html': 'Lettering along curves.',
    'svg-gallery.html': 'A gallery of SVG drawings.',
    'svg-text-labels.html': 'SVG text in several fonts and scripts.',
    'solving-showcase.html': 'A proof search, drawn.',
    'foaf-graph.html': 'The FOAF graph as a static SVG picture.',
    'showcase-emoji.html': 'Emoji: sequences, skin tones, flags and keycaps.',
    'typography-lab.xml': 'Kerning, ligatures and marks from the built-in text shaper.',
    'showcase-tables.html': 'HTML tables: spans, borders, alignment.',
    'mathml-display.html': 'MathML formulas: fractions, roots, scripts, a matrix.',
    'showcase-images.html': 'Images in text: baseline, alignment, sizes.',
    'showcase-image-formats.html': 'PNG, JPEG, GIF and SVG images.',
    'print-showcase.html': 'Page breaks and print rules (Command-P).',
    'print-poster.html': 'A poster and cards made for paper.',
    'markdown-sample.html': 'A Markdown file, shown as a page.',
    'foaf-people.xml': 'FOAF in RDF/XML, drawn as SVG by XSLT.',
    'sparql-results.xml': 'SPARQL results turned into a page by XSLT.',
    'feed.xml': 'A feed reader made with XSLT, no JavaScript.',
    'sitemap.xml': 'A sitemap explorer made with XSLT.',
    'lab-files.xml': 'A table whose totals XSLT computes.',
    'engine-pipeline.xml': 'The engine\'s stages, drawn from an XML description.',
    'books-xslt4.xml': 'XSLT 4: maps, records and xsl:switch.',
    'start.html': 'The page Foafnaut and Textnaut open with: sites on the web to try, and these pages.',
    'status.html': 'Where the project is, and its measured scores.',
    'js-status.html': 'The two JavaScript engines and their test scores.',
    'architecture.html': 'How the engine is put together.',
    'settings.html': 'Text size, theme and the page script engine.',
    'foafnaut://wasm': 'Run a WebAssembly module in the browser\'s built-in WebAssembly engine.',
    SVG_TINY_SCORES: 'How the engine draws the W3C SVG Tiny 1.2 tests.',
}
INDEX_STYLE = ('h2{margin:0;padding-top:22px;font-size:17px;line-height:24px;color:#184078}'
               '.lead{font-size:15px;line-height:22px;color:#34485c}'
               '.start{margin-top:12px;padding:6px 14px 12px;background:#eef3fa}'
               '.item{padding-top:8px}.what{padding-top:0;color:#5b6876;font-size:13px;line-height:18px}')


def index():
    titles = {p['page']: p['title'] for p in manifest['pages']}
    shows = {p['page']: p.get('shows') or '' for p in manifest['pages']}
    titles.update(BUILT_IN)
    def blurb(page):
        if page in BLURBS:
            return BLURBS[page]
        first = re.split(r'[;:]', shows.get(page, ''), maxsplit=1)[0].strip()
        return (first[:1].upper() + first[1:] + '.') if first else ''
    def item(page):
        what = blurb(page)
        # A line that only says the title again is left out.
        if re.sub(r'[^a-z0-9]', '', what.lower()) in re.sub(r'[^a-z0-9]', '', titles[page].lower()):
            what = ''
        return (f'<p class="item"><a href="{html.escape(page)}">{html.escape(titles[page])}</a></p>\n'
                + (f'<p class="what">{html.escape(what, quote=False)}</p>\n' if what else ''))
    present = lambda pages: [page for page in pages if page in titles]
    named = set(START) | {page for _, pages in GROUPS for page in pages}
    other = [p['page'] for p in manifest['pages'] if p['page'] != 'index.html' and p['page'] not in named]
    body = ''.join(f'<h2>{html.escape(name)}</h2>\n' + ''.join(item(page) for page in present(pages) if page not in START)
                   for name, pages in GROUPS)
    if other:
        body += '<h2>Other pages</h2>\n' + ''.join(item(page) for page in other)
    return (f'<!doctype html>\n<html lang="en"><head><meta charset="utf-8"><title>Foafnaut demos</title>{ICON}'
            f'<style>{STYLE}{INDEX_STYLE}</style></head><body><main>\n<h1>Foafnaut demos</h1>\n'
            '<p class="lead">A web browser with its own built-in engine: it draws every page here itself, '
            'with WebGPU.</p>\n'
            '<div class="start"><h2>Start here</h2>\n' + ''.join(item(page) for page in present(START)) + '</div>\n'
            + body + '</main></body></html>\n')


def stress():
    titles = {p['page']: p['title'] for p in manifest['pages']}
    items = ''.join(f'<p class="item"><a href="{html.escape(page)}">{html.escape(titles[page])}</a></p>\n'
                    f'<p class="what">{html.escape(STRESS_WHY[page], quote=False)}</p>\n' for page in STRESS if page in titles)
    return (f'<!doctype html>\n<html lang="en"><head><meta charset="utf-8"><title>Stress tests</title>{ICON}'
            f'<style>{STYLE}{INDEX_STYLE}</style></head><body><main>\n'
            '<p><a href="start.html">Start page</a> · <a href="index.html">Demo index</a></p>\n<h1>Stress tests</h1>\n'
            '<p class="lead">Heavy pages. Each one asks a lot of the engine or the GPU, so it may take seconds to open, '
            'scroll slowly or keep the processor busy. They are here to be measured and made faster; the light pages are '
            'in the <a href="index.html">demo index</a>.</p>\n' + items
            + '<p class="what">Their addresses have not changed: links to them from before still work. The Spinal Tap page '
            'is a budgeted test (labs/demos/foafnaut/fixtures/spinal-perf/budgets.json); the others are not yet.</p>\n'
            '</main></body></html>\n')


# Textnaut ships its own copy of the start page (textnaut/start.html; it has no demo pages beside it), so
# its links to Foafnaut's own pages go to the Hub. Same text otherwise: one page for both browsers.
HUB_PAGES = 'https://danbri.github.io/factoidal/web/hub/foafnaut/pages/'


def textnaut_start():
    text = open(os.path.join(PAGES, 'start.html'), encoding='utf-8').read()
    # Foafnaut's settings page sets Foafnaut, not Textnaut: left out of Textnaut's copy.
    text = re.sub(r'<li><a href="settings.html">.*?</li>\n', '', text)
    return re.sub(r'(href|src)="(?![a-z]+:|#|/)([^"]*)"', lambda m: f'{m.group(1)}="{HUB_PAGES}{m.group(2)}"', text)


# The Foafnaut notes: one Markdown file a note, the one source of two things. Eleventy makes
# a Hub page of each (docs/web/hub/web-platform/foafnaut/notes/), and feed() makes the Atom
# feed that Foafnaut draws through feed.xsl. A note's front matter is one "key: value" a
# line; every value but the date is JSON (a quoted string, or a list of quoted strings).
NOTES = os.path.join(ROOT, 'docs/web/hub/web-platform/foafnaut/notes/posts')
NOTES_URL = 'https://danbri.github.io/factoidal/web/hub/web-platform/foafnaut/notes/'
FEED_URL = 'https://danbri.github.io/factoidal/web/hub/foafnaut/pages/feed.xml'
COMMIT_URL = 'https://github.com/danbri/factoidal-core/commit/'
# The categories feed.xsl has a colour for.
CATEGORIES = {'Canvas', 'Fonts', 'Hub', 'Layout', 'Print', 'SVG', 'Scripts', 'Tests', 'Wasm', 'Web APIs', 'XSLT'}
REQUIRED = {'title', 'date', 'category', 'commit', 'summary'}


def note(path, titles):
    name = os.path.basename(path)
    slug = name[:-len('.md')]
    bad = lambda why: SystemExit(f'{os.path.relpath(path, ROOT)}: {why}')
    # Eleventy drops a leading date from a file's slug, so a name that starts with one would
    # give the note another address than the feed says.
    if not re.fullmatch(r'[a-z0-9]+(-[a-z0-9]+)*', slug) or re.match(r'\d{4}-\d{2}-\d{2}-', slug):
        raise bad('the file name is lower-case words joined by -, with no leading date')
    text = open(path, encoding='utf-8').read()
    match = re.match(r'---\n(.*?)\n---\n', text, re.S)
    if not match:
        raise bad('no front matter')
    fields = {}
    for line in match.group(1).split('\n'):
        key, sep, value = line.partition(': ')
        if not sep or key in fields or key not in REQUIRED | {'demos'}:
            raise bad(f'front matter line not understood: {line!r}')
        try:
            fields[key] = value.strip() if key == 'date' else json.loads(value)
        except json.JSONDecodeError:
            raise bad(f'{key}: the value is not JSON (quote it)')
    if REQUIRED - fields.keys():
        raise bad(f'missing {sorted(REQUIRED - fields.keys())}')
    if not re.fullmatch(r'\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z', fields['date']):
        raise bad('date: write it in UTC as 2026-11-09T08:34:22Z')
    if not all(isinstance(fields[k], str) and fields[k].strip() for k in REQUIRED - {'date'}):
        raise bad('title, category, commit and summary are strings')
    if not re.fullmatch(r'[0-9a-f]{7,40}', fields['commit']):
        raise bad('commit: an abbreviated commit name of danbri/factoidal-core')
    if fields['category'] not in CATEGORIES:
        raise bad(f'category: one of {sorted(CATEGORIES)} (feed.xsl colours)')
    demos = fields.get('demos', [])
    for demo in demos if isinstance(demos, list) else [None]:
        # The Hub opens ?page=NAME only for such names (docs/web/hub/foafnaut/browser-worker.mjs).
        if not isinstance(demo, str) or not re.fullmatch(r'[a-z0-9-]+\.(html|xml)', demo) or demo not in titles:
            raise bad(f'demos: a list of pages in manifest.json, not {demo!r}')
    return {**fields, 'slug': slug, 'demos': demos}


def feed():
    titles = {p['page']: p['title'] for p in manifest['pages']}
    notes = sorted((note(os.path.join(NOTES, name), titles) for name in os.listdir(NOTES) if name.endswith('.md')),
                   key=lambda n: (n['date'], n['slug']), reverse=True)
    e = lambda text: text.replace('&', '&amp;').replace('<', '&lt;').replace('>', '&gt;').replace('"', '&quot;')
    out = ['<?xml version="1.0" encoding="UTF-8"?>',
           '<?xml-stylesheet type="text/xsl" href="feed.xsl"?>',
           '<!-- An Atom 1.0 feed (RFC 4287): the Foafnaut notes of the Hub. tools/build-demo-pages.py writes it from',
           '     docs/web/hub/web-platform/foafnaut/notes/posts/*.md; do not edit it by hand. -->',
           '<feed xmlns="http://www.w3.org/2005/Atom">',
           ' <title>Foafnaut notes</title>',
           ' <subtitle>What changed in the Foafnaut browser engine, one entry for each step</subtitle>',
           f' <id>{FEED_URL}</id>',
           f' <link rel="self" href="{FEED_URL}"/>',
           f' <link rel="alternate" type="text/html" href="{NOTES_URL}"/>',
           f' <updated>{max(n["date"] for n in notes)}</updated>',
           ' <author><name>Foafnaut demo pages</name></author>']
    for n in notes:
        out += [' <entry>',
                f'  <title>{e(n["title"])}</title>',
                f'  <id>{NOTES_URL}{n["slug"]}/</id>',
                f'  <link rel="alternate" type="text/html" href="{NOTES_URL}{n["slug"]}/"/>',
                f'  <link rel="via" href="{COMMIT_URL}{n["commit"]}"/>']
        # A demo's address is relative to this feed: the demo pages sit beside it, in Foafnaut and on the site.
        out += [f'  <link rel="related" href="{demo}" title="{e(titles[demo])}"/>' for demo in n['demos']]
        out += [f'  <updated>{n["date"]}</updated>',
                f'  <category term="{e(n["category"])}"/>',
                f'  <summary>{e(n["summary"])}</summary>',
                ' </entry>']
    return '\n'.join(out + ['</feed>']) + '\n'


pages = {}
for page in manifest['pages']:
    source = page.get('source')
    if page['page'].endswith('.xml'):
        continue  # An XML page is its own source; the engine runs its stylesheet.
    if page.get('handwritten') or page.get('generator'):
        continue  # Written by hand, or by its generator (tools/showcase-pages.mjs): not rebuilt here.
    if page['page'] == 'stress.html':
        pages[page['page']] = stress()
    elif source is None:
        pages[page['page']] = index()
    elif source.endswith('.html'):
        # A page with one source elsewhere in the tree, copied byte for byte. First instance: the ident page
        # of the iPhone test app (tools/ios/pages; its SHA-256 is pinned by the phone build and its picture
        # gates), so the built-in page and the app's page cannot differ (issue 1406).
        pages[page['page']] = open(os.path.normpath(os.path.join(PAGES, source)), 'rb').read()
    else:
        path = os.path.normpath(os.path.join(PAGES, source))
        pages[page['page']] = markdown(path) if source.endswith('.md') else svg(path, page['title'])
pages['feed.xml'] = feed()
pages['../textnaut/start.html'] = textnaut_start()
stale = 0
for name, text in pages.items():
    target = os.path.join(PAGES, name)
    data = text if isinstance(text, bytes) else text.encode('utf-8')
    if '--check' in sys.argv:
        if not os.path.exists(target) or open(target, 'rb').read() != data:
            print(f'stale: {name}')
            stale += 1
    else:
        open(target, 'wb').write(data)
sys.exit(1 if stale else 0)
