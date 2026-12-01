# BubbleWrap CSS import bases after redirects

Tracked in [factoidal-core #1233](https://github.com/danbri/factoidal-core/issues/1233).
[CSS Values 4 §4.5.1](https://www.w3.org/TR/css-values-4/#relative-urls) resolves relative
URLs against the stylesheet that contains them. A stylesheet that arrives after an HTTP
redirect has the final response URL as its base.

BubbleWrap supplies each `imported` entry under the URL Lean requested. It now includes
`responseUrl` when the transport returned a different URL. Lean uses that base for deeper
imports, backgrounds and fonts. Entries from earlier hosts use their existing `url`
when they omit `responseUrl`. Imported styles still appear before the importing sheet,
under the import rule's conditions. Requested and final URLs both stop back-edges on the
active path. A linked root stylesheet also uses its resolved HTML `href` as a requested
alias. Different import occurrences apply at each cascade position.

`ImportTree.base_requested`, `base_response` and `aliases_contains_both` prove the base and
alias rules. `sheetsOf_length`, `lackingOf_length` and `walk_no_imports` retain the answer
bounds and empty-walk property. Executable guards cover redirect chains, both aliases,
a linked root, repeat occurrences, cascade order, backgrounds, fonts and legacy entries.
The root alias is a lazy argument whose URL resolution is skipped when there are no import
edges. The empty `imported` path skips cascade expansion and omits the Rust layout field.
Exact-package page timings are pending. `#print axioms` lists none for the two base
lemmas, `propext`, `Classical.choice` and `Quot.sound` for the alias lemma, and `propext`
for the bounds and empty walk. Pinned Lean checked `ImportTree.lean` and the exact changed
document declarations in a focused harness with cached dependencies. Cargo formatting and
Clippy passed. The host executable passed all 32 standalone tests and both existing
packaged document tests with the signed Mac renderer below.

The loopback fixture runs the ordinary native `--check-url` path. It requires each stylesheet
request, redirect landing, image and font URL exactly once, and two decoded images. The
signed `ce808489` Mac preview requested `/requested/nested/b.css` and
`/requested/parent.png`, reproducing the defect. A direct-URL control on that same signed
preview fetched both images and the font from their intended directories and produced a
nonempty scene. Run `native-desktop/check-css-import-redirect.py HOST ENGINE` with a
matching post-change package to qualify the full redirect path. The fixture checks font
routing independently of font decoding.
