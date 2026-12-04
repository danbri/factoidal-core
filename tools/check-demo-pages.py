#!/usr/bin/env python3
"""Render every foafnaut2525 demo page with the Lean engine and report the score.

    tools/check-demo-pages.py WEB_RENDER_NATIVE

A page marked "refused" is an expected failure with an open issue: the check
fails if the refusal text changes, or if the page starts to render.

A page can declare local checkStylesheets fixtures keyed by resolved URL.
The standalone check supplies them using the strict document API.

A page with checkLiberal (its value: why strict mode refuses the page) is
rendered with liberal:true; that draw is the picture check. Such a page must also
carry strictExpectedFailure {"error": TEXT, "issue": URL}: the check draws the page
in strict mode too and expects a refusal that contains TEXT. The strict refusal is an
expected failure that names its open issue. When the strict draw passes, the check
fails, so that the issue is closed and checkLiberal is removed (CLAUDE.md: a stated
shortfall is a failing test plus an open issue).
"""
import json, os, subprocess, sys, tempfile
from pathlib import Path

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
PAGES = os.path.join(ROOT, 'labs/demos/foafnaut/pages')
manifest = json.load(open(os.path.join(PAGES, 'manifest.json'), encoding='utf-8'))
native = sys.argv[1]
def call(args):
    result = subprocess.run(args, capture_output=True, text=True, timeout=120)
    return json.loads(result.stdout)


def render_strict(page):
    # The still-image path in strict mode, with no fixtures: the draw that checkLiberal replaces.
    width, height = page.get('size', [900, 700])
    return call([native, os.path.join(PAGES, page['page']), str(width), str(height)])


ISSUE_PREFIX = 'https://github.com/danbri/factoidal-core/issues/'


def check_strict(page):
    """Return a FAIL message, or None when the strict draw is refused as the manifest expects."""
    mark = page.get('strictExpectedFailure')
    if not (isinstance(mark, dict) and isinstance(mark.get('error'), str) and mark['error']
            and str(mark.get('issue', '')).startswith(ISSUE_PREFIX)):
        return ('checkLiberal needs strictExpectedFailure {"error": TEXT, "issue": "'
                + ISSUE_PREFIX + 'N"}')
    error = render_strict(page).get('error')
    if error is None:
        return (f'the strict draw now passes (expected failure "{mark["error"]}", {mark["issue"]}): '
                'make the strict draw the picture check, remove checkLiberal and '
                'strictExpectedFailure from manifest.json, and close the issue')
    if mark['error'] not in error:
        return f'strict draw: expected refusal "{mark["error"]}" ({mark["issue"]}), got "{error}"'
    print(f'expected failure (strict) {page["page"]}: {error} ({mark["issue"]})')
    return None


def render_demo(page):
    width, height = page.get('size', [900, 700])
    argv = [native, os.path.join(PAGES, page['page']), str(width), str(height)]

    fixtures = page.get('checkStylesheets')
    if page.get('checkLiberal'):
        # A page that the still-image path refuses in strict mode, with the reason in the manifest
        # (checkLiberal). The check renders it in liberal mode (WebAccept.lean), as the desktop host
        # asks for a page that it fetched; the engine decides what liberal mode skips.
        with tempfile.TemporaryDirectory() as work:
            request = Path(work) / 'document.json'
            request.write_text(json.dumps(dict(op='render', url='https://demo-pages.invalid/' + page['page'],
                                               liberal=True)), encoding='utf-8')
            return call([*argv, '--document', str(request)])
    if not fixtures:
        return call(argv)

    # Use the same strict document API as a host that has already resolved the link.
    # Load only named fixture bytes. The release check does not fetch URLs.
    url = 'https://demo-pages.invalid/' + page['page']
    with tempfile.TemporaryDirectory() as work:
        request = Path(work) / 'document.json'

        def document(op, **fields):
            request.write_text(json.dumps(dict(op=op, url=url, liberal=False, **fields)), encoding='utf-8')
            return call([*argv, '--document', str(request)])

        inspected = document('inspect')
        if inspected.get('error'):
            return inspected
        sheets = inspected['stylesheets']
        missing = fixtures.keys() - {sheet['url'] for sheet in sheets}
        if missing:
            return {'error': 'configured demo stylesheet not linked: ' + ', '.join(sorted(missing))}
        resources = [
            dict(nodeId=sheet['nodeId'], url=sheet['url'],
                 source=(Path(PAGES) / fixtures[sheet['url']]).read_text(encoding='utf-8'))
            for sheet in sheets if sheet['url'] in fixtures
        ]
        return document('render', resources=resources)


rendered = refused = failed = strict_xfail = 0
for page in manifest['pages']:
    if page.get('checkLiberal'):
        problem = check_strict(page)
        if problem:
            failed += 1
            print(f'FAIL {page["page"]}: {problem}')
        else:
            strict_xfail += 1
    result = render_demo(page)
    error = result.get('error')
    expected = page.get('refused')
    # A page that draws one primitive (the page background) shows nothing: the Settings page
    # did that for nine days, from 2026-11-16, when its <style> element lost its end tag.
    if expected is None and error is None and result.get('primitiveCount', 0) <= 1:
        failed += 1
        print(f'FAIL {page["page"]}: drew {result.get("primitiveCount")} primitive (an empty page)')
    elif expected is None and error is None:
        rendered += 1
        print(f'rendered {page["page"]}: {result["primitiveCount"]} primitives')
    elif expected is not None and error is not None and expected in error:
        refused += 1
        print(f'expected refusal {page["page"]}: {error} ({page["issue"]})')
    else:
        failed += 1
        print(f'FAIL {page["page"]}: expected {expected or "render"}, got {error or "render"}')
print(f'demo pages: {rendered} rendered, {refused} expected refusals, {failed} failed (out of {len(manifest["pages"])});'
      f' strict draws of liberal pages: {strict_xfail} expected failures')
sys.exit(1 if failed else 0)
