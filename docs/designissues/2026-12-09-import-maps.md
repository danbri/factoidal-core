# Import maps for page JavaScript (2026-12-09)

Owner, 2026-12-09, verbatim: "add import maps as something to get working asap in JS".
Tracking: https://github.com/danbri/factoidal-core/issues/1582 (import maps for page JavaScript).

## Where each decision is

- `formal/lean4/L4Factoidal/HTML/ImportMap.lean`: the WHATWG HTML algorithms. Parse an import
  map string (SyntaxError for bad JSON, TypeError for a wrong JSON type, warnings for the rest),
  merge existing and new import maps, resolve a module specifier, resolve an imports match,
  integrity metadata, `HTMLScriptElement.supports`. Theorems: `longest_is_longest` (the scope or
  specifier key tried first is the longest one that applies), `scopeApplies_prefix`,
  `resolve_empty` (with no import map, resolution is the URL resolution of before),
  `resolve_records`. `#guard`s from the specification's examples and the WPT cases.
- State: `Hosts.Dom.State.modules` (`ImportMaps`): each document's import map and resolved
  module set, by document root.
- Parsed `importmap` scripts: registered in tree order before each classic script
  (`LeanJS.Session.registerImportMaps`), the rest before the first module script or the
  `DOMContentLoaded` event. An error to rethrow is reported at the window; one with `src` fires
  `error`. The Content Security Policy checks them as inline scripts (`WebScripts`, with
  `HTML.CspSource.filterScripts`).
- The start-up module loader (`LeanJSModules.load`) resolves with the static map of the parsed
  import maps; its resolved specifiers join the page's resolved module set.
- `import()` and the run-time loader (`LeanJS.Session.modulesRound`) resolve with the document's
  map. Inserted module scripts (node query 139) now run through the same loader.
- Scripts that a page script inserts: the prelude asks Lean (node query 138 registers an
  `importmap`, 139 gives a module script to the loader, 159 is `supports`). The prelude decides
  nothing.

## Choices that the fetched specification text did not settle

- Merge step 6 (top-level `imports`): a rule is dropped when it would apply to an already
  resolved specifier by the condition of step 4.1.1.1 (equal, or a "/"-ending prefix of a bare or
  special specifier). WPT `multiple-import-maps/already-resolved-dropped.html` requires this.
- `type` attribute: only the JavaScript MIME check strips ASCII whitespace; `module` and
  `importmap` match the value as written (https://github.com/whatwg/html/issues/13012; WPT
  `import-maps/type-whitespace.html`, `module/type.html`). The `language` path is not stripped.
  A first version also stripped it and lost 120 subtests of `script-type-and-language-js`; the
  regression sample of all of `html/semantics/scripting-1/` found it before landing.

## Shared cause found (issue 1546)

An `import()` that `modulesRound` settled at once (a specifier that does not resolve) queued
reactions with no checkpoint, so an `import()` made by those reactions waited for a later
unrelated task. A chain of `promise_test`s that each call `import()` stopped after the third,
on the engine before this work too. The round now runs its checkpoint.

## Measured (local, Linux, WPT 6bb79b12e9, every file of each directory)

Subtests passed, before (prebuilt engine of 747541e7ec85) and after (this work):

| Directory | Files | Before | After |
|---|---|---|---|
| `import-maps/` | 59 | 18 | 56 |
| `html/semantics/scripting-1/the-script-element/module/` | 140 | 195 | 225 |
| `.../json-module/` | 26 | 322 | 324 |
| `.../css-module/` | 18 | 11 | 13 |

No subtest that passed before fails after, in these directories, in all of
`html/semantics/scripting-1/` (604 names) and in `content-security-policy/script-src/`,
`html/webappapis/scripting/`, `workers/modules/` (252 names).

## Not done (the failing WPT subtests stay counted as failures)

- `import.meta.resolve`: the 11 `import-maps/data-driven/` files and several others need it.
- Module scripts in a frame document written with `document.write`.
- Integrity metadata is parsed and merged, but module fetches do not check it yet.
- `import()` from a frame or a module resolves against the page document's base URL and map,
  not the referring script's.
