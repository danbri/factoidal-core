/-
L4Factoidal.Rendering.ImportTree — the style sheets that a sheet imports, in the order they
apply, from the sheets a host has fetched; and the ones it has yet to fetch.

Source: CSS Cascade 5 §6.1 (`@import`: "the user agent must fetch the style sheet at the
given URL and treat its contents as if they were written in place of the `@import` rule",
under the rule's layer, `supports()` condition and media query list).

Before this module no `@import` was followed: the sheet reader left the rule out and no
host fetched its sheet. A page whose style sheet is a list of imports was drawn unstyled.

The engine names what to fetch and reads what is given; a host fetches. `walk` goes through
the imports of a sheet, depth first: an import whose sheet is given is read in place (its
own imports first, then its text, each under the conditions of every import rule on the way
to it); an import whose sheet is not given is listed as lacking. The module knows nothing
of CSS syntax: the imports of a text, the wrapper that puts a text under an import's
conditions, and URL resolution are parameters (`Edge`, `resolve`), so that it has no
dependency and its bounds are plain.

## Bounds (work a page drives)

* Requested and final response URLs on the active import path end cycles. Elsewhere, each import
  is evaluated in its own position and conditions, even when it uses an already fetched URL.
* At most `maxSheets` import occurrences are taken for one sheet. Unfetched URLs are
  reported once, in the order in which they are first needed.
* The chain of imports is followed `maxDepth` deep.
* `sheetsOf` and `lackingOf` answer at most `maxSheets` entries (`sheetsOf_length`,
  `lackingOf_length`).
-/

namespace L4Factoidal.Rendering.ImportTree

/-- One `@import` of a sheet: the URL as written, and the text of the imported sheet put
under the rule's conditions. -/
structure Edge where
  url : String
  wrap : String → String

/-- A fetched sheet, looked up by its requested URL. A redirect changes the
resolution base without changing that lookup key (CSS Values 4 §4.5.1). -/
structure Sheet where
  source : String
  responseUrl : Option String := none

def Sheet.base (s : Sheet) (requested : String) : String := s.responseUrl.getD requested

/-- Legacy callers that carry no response URL use the requested URL. -/
theorem base_requested (requested source : String) :
    (Sheet.mk source none).base requested = requested := rfl

/-- A response URL is the base even if it differs from the requested URL. -/
theorem base_response (requested response source : String) :
    (Sheet.mk source (some response)).base requested = response := rfl

/-- Keep both aliases on the active path, without duplicating unchanged URLs. -/
def aliases (path : List String) (requested final : String) : List String :=
  if final == requested then requested :: path else final :: requested :: path

theorem aliases_contains_both (path : List String) (requested final : String) :
    requested ∈ aliases path requested final ∧ final ∈ aliases path requested final := by
  cases h : (final == requested) with
  | false => simp [aliases, h]
  | true =>
    have same : final = requested := beq_iff_eq.mp h
    simp [aliases, same]

/-- Most import occurrences taken for one sheet, at every depth together. -/
def maxSheets : Nat := 64

/-- The deepest chain of imports followed. -/
def maxDepth : Nat := 8

/-- What a walk has found: the import occurrences taken (newest first), the sheets to read, in the order
they apply, each with its URL, and the URLs whose sheets are not given. -/
structure Found where
  seen : List String := []
  sheets : List (String × String) := []
  lacking : List String := []

/-- Walk inside a chain of imports, applying each occurrence and skipping cycles. -/
private def walkPath (edges : String → List Edge) (resolve : String → String → String)
    (given : String → Option Sheet) :
    Nat → Found → (Unit → List String) → (String → String) → String → String → Found
  | 0, found, _, _, _, _ => found
  | fuel+1, found, activePath, outer, base, source => Id.run do
    let candidates := edges source
    if candidates.isEmpty then return found
    let path := activePath ()
    let mut found := found
    for e in candidates do
      if found.seen.length ≥ maxSheets then break
      let url := resolve base e.url
      if path.contains url then continue
      found := { found with seen := url :: found.seen }
      match given url with
      | none =>
        if !found.lacking.contains url then
          found := { found with lacking := found.lacking ++ [url] }
      | some sheet =>
        let final := sheet.base url
        if path.contains final then continue
        let under := fun t => outer (e.wrap t)
        let inner := walkPath edges resolve given fuel found (fun _ => aliases path url final) under final sheet.source
        found := { inner with sheets := inner.sheets ++ [(final, under sheet.source)] }
    return found

/-- The imports of `source`, a sheet at `base`, depth first.
`edges` reads the import rules and `given` provides fetched stylesheets. The root
requested alias is read only when the root has import edges. -/
def walk (edges : String → List Edge) (resolve : String → String → String) (given : String → Option Sheet)
    (fuel : Nat) (found : Found) (outer : String → String) (base source : String) (requested : Unit → Option String := fun _ => none) : Found :=
  let path (_ : Unit) := match requested () with
    | none => [base]
    | some url => aliases [] url base
  walkPath edges resolve given fuel found path outer base source

/-- The sheets that the sheet `source` at `base` imports and that are given, in the order
they apply (all before `source` itself), each with its own URL. -/
def sheetsOf (edges : String → List Edge) (resolve : String → String → String) (given : String → Option Sheet)
    (base source : String) (requested : Unit → Option String := fun _ => none) : List (String × String) :=
  (walk edges resolve given maxDepth { seen := [base] } id base source requested).sheets.take maxSheets

/-- The URLs of the sheets that `source` imports, at any depth through the given sheets,
and that are not given: what a host fetches next. -/
def lackingOf (edges : String → List Edge) (resolve : String → String → String) (given : String → Option Sheet)
    (base source : String) (requested : Unit → Option String := fun _ => none) : List String :=
  (walk edges resolve given maxDepth { seen := [base] } id base source requested).lacking.take maxSheets

/-! ## Theorems -/

/-- Kind: resource bound. Says: at most `maxSheets` imported sheets are read for one sheet,
whatever the sheets say. Does not say: that the walk itself is short (it follows at most `maxDepth` levels and stops accepting
imports at `maxSheets` by construction). -/
theorem sheetsOf_length (edges : String → List Edge) (resolve : String → String → String)
    (given : String → Option Sheet) (base source : String) (requested : Unit → Option String := fun _ => none) :
    (sheetsOf edges resolve given base source requested).length ≤ maxSheets := by
  unfold sheetsOf
  exact List.length_take_le _ _

/-- Kind: resource bound. Says: a host is asked for at most `maxSheets` sheets for one
sheet's imports in one answer. -/
theorem lackingOf_length (edges : String → List Edge) (resolve : String → String → String)
    (given : String → Option Sheet) (base source : String) (requested : Unit → Option String := fun _ => none) :
    (lackingOf edges resolve given base source requested).length ≤ maxSheets := by
  unfold lackingOf
  exact List.length_take_le _ _

/-- Kind: property. Says: a sheet with no `@import` reads nothing more and asks for
nothing: the walk leaves what it has found as it was. -/
theorem walk_no_imports (edges : String → List Edge) (resolve : String → String → String)
    (given : String → Option Sheet) (fuel : Nat) (found : Found) (outer : String → String)
    (base source : String) (h : edges source = []) (requested : Unit → Option String := fun _ => none) :
    walk edges resolve given fuel found outer base source requested = found := by
  cases fuel with
  | zero => rfl
  | succ n => simp [walk, walkPath, h]

/-- Kind: property. Says: with no fuel nothing is followed. -/
theorem walk_zero (edges : String → List Edge) (resolve : String → String → String)
    (given : String → Option Sheet) (found : Found) (outer : String → String) (base source : String) :
    walk edges resolve given 0 found outer base source = found := rfl

/-! ## Tests: sheets as lists of the names they import, `name` or `name!` (wrapped) -/

private def toyEdges (text : String) : List Edge :=
  (text.splitOn " ").filter (· != "") |>.filterMap fun w =>
    if w.startsWith "@" then
      let name := (w.drop 1).toString
      if name.endsWith "!" then some { url := (name.dropEnd 1).toString, wrap := fun t => "[" ++ t ++ "]" }
      else some { url := name, wrap := id }
    else none
private def toyResolve (_ : String) (url : String) : String := url
private def toyGiven (table : List (String × String)) (url : String) : Option Sheet :=
  (table.lookup url).map fun source => { source }

-- a imports b and c; b imports d: the order is d, b, c
#guard sheetsOf toyEdges toyResolve (toyGiven [("b", "@d B"), ("c", "C"), ("d", "D")]) "a" "@b @c A" ==
  [("d", "D"), ("b", "@d B"), ("c", "C")]
-- conditions nest: d is under b's wrapper too
#guard sheetsOf toyEdges toyResolve (toyGiven [("b", "@d! B"), ("d", "D")]) "a" "@b! A" ==
  [("d", "[[D]]"), ("b", "[@d! B]")]
-- what is not given is asked for, once, and nothing is read for it
#guard lackingOf toyEdges toyResolve (toyGiven [("b", "@d @e B")]) "a" "@b @c @c A" == ["d", "e", "c"]
#guard sheetsOf toyEdges toyResolve (toyGiven [("b", "@d @e B")]) "a" "@b @c A" == [("b", "@d @e B")]
-- a cycle ends: a imports b, b imports a and itself
#guard sheetsOf toyEdges toyResolve (toyGiven [("b", "@a @b B")]) "a" "@b A" == [("b", "@a @b B")]
#guard lackingOf toyEdges toyResolve (toyGiven [("b", "@a @b B")]) "a" "@b A" == []
-- A repeated sheet applies in both positions, under each import's conditions.
#guard sheetsOf toyEdges toyResolve (toyGiven [("b", "B"), ("c", "@b! C")]) "a" "@b @c A" == [("b", "B"), ("b", "[B]"), ("c", "@b! C")]
-- A redirected import uses its final base for resolution, output and both active aliases.
private def redirectedGiven (url : String) : Option Sheet :=
  match url with
  | "requested" => some { source := "@requested @final @nested B", responseUrl := some "final" }
  | "nested@final" => some { source := "N" }
  | "back" => some { source := "cycle", responseUrl := some "a" }
  | _ => none
private def redirectResolve (base url : String) := if url == "nested" then url ++ "@" ++ base else url
#guard sheetsOf toyEdges redirectResolve redirectedGiven "a" "@requested @back A" ==
  [("nested@final", "N"), ("final", "@requested @final @nested B")]
#guard lackingOf toyEdges redirectResolve redirectedGiven "a" "@requested @back A" == []
#guard lackingOf toyEdges redirectResolve redirectedGiven "a" "@old @a A" (fun _ => some "old") == []
#guard sheetsOf toyEdges redirectResolve redirectedGiven "a" "@requested @requested A" ==
  [("nested@final", "N"), ("final", "@requested @final @nested B"),
   ("nested@final", "N"), ("final", "@requested @final @nested B")]
#guard lackingOf toyEdges redirectResolve
  (fun u => if u == "requested" then some { source := "@nested", responseUrl := some "final" } else none)
  "a" "@requested" == ["nested@final"]

-- no import: nothing
#guard sheetsOf toyEdges toyResolve (toyGiven []) "a" "A" == [] && lackingOf toyEdges toyResolve (toyGiven []) "a" "A" == []
-- depth: a chain longer than maxDepth is cut
private def chain : List (String × String) := (List.range 20).map fun i => (s!"s{i}", s!"@s{i+1} S{i}")
#guard (sheetsOf toyEdges toyResolve (toyGiven chain) "a" "@s0 A").length == maxDepth
-- Breadth: every sheet imports every other. Cycles and the shared occurrence limit bound the walk.
private def mesh : List (String × String) :=
  (List.range 100).map fun i => (s!"m{i}", " ".intercalate ((List.range 100).map fun j => s!"@m{j}"))
#guard (sheetsOf toyEdges toyResolve (toyGiven mesh) "a" (" ".intercalate ((List.range 100).map fun j => s!"@m{j}"))).length ≤ maxSheets

end L4Factoidal.Rendering.ImportTree
