/-
L4Factoidal.HTML.ImportMap: import maps (WHATWG HTML §8.1.5.2 and §8.1.5.3), for the module
scripts and `import()` of a page (https://github.com/danbri/factoidal-core/issues/1582).

The algorithms of the specification, in its step order:

* `parse`: "parse an import map string" with "sort and normalize a module specifier map",
  "sort and normalize scopes", "normalize a module integrity map" and "normalize a specifier
  key". A JSON error is a SyntaxError; a value of the wrong JSON type is a TypeError; the
  other problems are warnings (the entry is skipped or mapped to null).
* `Global.register`: "register an import map", with "merge existing and new import maps"
  (`merge`) and "merge module specifier maps": the rules of an older map win, and a new rule
  that would change how an already resolved specifier resolves (the resolved module set) is
  dropped with a warning.
* `Global.resolve`: "resolve a module specifier" with "resolve an imports match" and
  "resolving a URL-like module specifier". A scope applies when its prefix is the base URL, or
  ends in "/" and is a code unit prefix of it. The scopes are tried longest first
  (`longest`, theorem `longest_is_longest`); this is the order of the specification, whose
  scope keys are sorted in descending code unit order, because the scopes that apply to one base
  URL are prefixes of it, and a proper prefix sorts below its extension.
* `Global.integrityOf`: "resolve a module integrity metadata".
* `supports`: `HTMLScriptElement.supports(type)`.

What a script element of type `importmap` does (inline only; one with `src` fires `error`) is
decided by its host: `LeanJSModules` for the page's parsed scripts, `Hosts.Dom` (node query 200)
for a script that a page script inserts.
-/
import L4Factoidal.JSON.Parser
import L4Factoidal.WHATWG.URL.Parser

namespace L4Factoidal.HTML.ImportMap

open L4Factoidal

/-! ## Strings as UTF-16 code units (Infra "code unit prefix", "code unit less than") -/

/-- The UTF-16 code units of a string. -/
def units (s : String) : List Nat :=
  (s.toList.foldl (fun acc c =>
    let v := c.toNat
    if v < 0x10000 then v :: acc
    else let w := v - 0x10000
      (0xDC00 + w % 0x400) :: (0xD800 + w / 0x400) :: acc) []).reverse

/-- `p` is a code unit prefix of `s`. -/
def isPrefix (p s : String) : Bool := (units p).isPrefixOf (units s)

/-- Lexicographic less than on lists of code units (a loop). -/
def listLt : List Nat → List Nat → Bool
  | _, [] => false
  | [], _ :: _ => true
  | x :: xs, y :: ys => if x < y then true else if y < x then false else listLt xs ys

/-- Code unit less than. -/
def unitLt (a b : String) : Bool := listLt (units a) (units b)

/-- An ordered map with string keys (Infra): set replaces the value in place, or appends. -/
abbrev OMap (α : Type) := Array (String × α)

def OMap.set {α : Type} (m : OMap α) (k : String) (v : α) : OMap α :=
  match m.findIdx? (·.1 == k) with
  | some i => m.set! i (k, v)
  | none => m.push (k, v)

def OMap.get? {α : Type} (m : OMap α) (k : String) : Option α :=
  (m.find? (·.1 == k)).map (·.2)

def OMap.contains {α : Type} (m : OMap α) (k : String) : Bool := m.any (·.1 == k)

def OMap.erase {α : Type} (m : OMap α) (k : String) : OMap α := m.filter (·.1 != k)

/-- Sorted in descending code unit order by key (insertion sort; the maps of a page are
small). -/
def OMap.sortDesc {α : Type} (m : OMap α) : OMap α :=
  m.foldl (fun acc x =>
    match acc.findIdx? (fun y => unitLt y.1 x.1) with
    | some i => acc.insertIdxIfInBounds i x
    | none => acc.push x) #[]

/-! ## Import maps -/

/-- A module specifier map: a key, and the URL it maps to (serialized), or `none` (null: the
key's resolution is blocked). -/
abbrev SpecifierMap := OMap (Option String)

structure ImportMap where
  imports : SpecifierMap := #[]
  scopes : OMap SpecifierMap := #[]
  integrity : OMap String := #[]
  deriving Inhabited, BEq, Repr

/-- A specifier resolution record (the resolved module set): the serialized base URL, the
normalized specifier, and whether the specifier is bare or a URL with a special scheme (the
specification allows the boolean in place of the URL). -/
structure Record where
  base : String
  specifier : String
  bareOrSpecial : Bool
  deriving Inhabited, BEq, Repr

/-- The import map of a Window and its resolved module set. -/
structure Global where
  map : ImportMap := {}
  resolved : Array Record := #[]
  deriving Inhabited, BEq, Repr

/-- An error of an import map: a SyntaxError (`isSyntax`) or a TypeError, with its message. -/
structure Err where
  isSyntax : Bool
  msg : String
  deriving Inhabited, BEq, Repr

/-- "Resolving a URL-like module specifier": a specifier that starts with "/", "./" or "../"
is parsed against the base URL, any other as an absolute URL; `none` when that fails. -/
def urlLike (spec base : String) : Option WHATWG.URL.Url :=
  if spec.startsWith "/" || spec.startsWith "./" || spec.startsWith "../" then
    WHATWG.URL.parseUrl spec (some base)
  else WHATWG.URL.parseUrl spec none

/-- "Normalize a specifier key": `none` for the empty string (a warning), the serialized URL
of a URL-like key, else the key itself. -/
def normalizeKey (key base : String) : Option String :=
  if key.isEmpty then none
  else match urlLike key base with
    | some u => some u.serialize
    | none => some key

/-- The members of a JSON object as an ordered map (JSON.parse: a repeated key keeps its first
place and its last value). -/
def members (kvs : List (String × JSON.Json)) : OMap JSON.Json :=
  kvs.foldl (fun m (k, v) => m.set k v) #[]

/-- "Sort and normalize a module specifier map", with the warnings. -/
def sortSpecifierMap (m : OMap JSON.Json) (base : String) : SpecifierMap × Array String := Id.run do
  let mut out : SpecifierMap := #[]
  let mut warn : Array String := #[]
  for (key, v) in m do
    let some nk := normalizeKey key base
      | warn := warn.push "Invalid empty string specifier key."
    match v with
    | .string addr =>
      match urlLike addr base with
      | none =>
        warn := warn.push s!"Invalid address \"{addr}\" for the specifier key \"{key}\"."
        out := out.set nk none
      | some u =>
        let s := u.serialize
        if key.endsWith "/" && !s.endsWith "/" then
          warn := warn.push s!"Invalid address \"{s}\" for package specifier key \"{key}\": package addresses must end with \"/\"."
          out := out.set nk none
        else out := out.set nk (some s)
    | _ =>
      warn := warn.push s!"Invalid address for the specifier key \"{key}\": addresses must be strings."
      out := out.set nk none
  return (out.sortDesc, warn)

/-- "Parse an import map string": the import map and its warnings, or the error to rethrow. -/
def parse (input base : String) : Except Err (ImportMap × Array String) := do
  let parsed ← match JSON.parseJson input with
    | .ok j => pure j
    | .error e => throw { isSyntax := true, msg := s!"Failed to parse import map: invalid JSON ({repr e})" }
  let .object kvs := parsed
    | throw { isSyntax := false, msg := "An import map must be a JSON object." }
  let top := members kvs
  let mut warn : Array String := #[]
  let mut imports : SpecifierMap := #[]
  if let some v := top.get? "imports" then
    let .object m := v | throw { isSyntax := false, msg := "The \"imports\" top-level key of an import map must be a JSON object." }
    let (im, w) := sortSpecifierMap (members m) base
    imports := im
    warn := warn ++ w
  let mut scopes : OMap SpecifierMap := #[]
  if let some v := top.get? "scopes" then
    let .object m := v | throw { isSyntax := false, msg := "The \"scopes\" top-level key of an import map must be a JSON object." }
    for (scopeKey, pm) in members m do
      let .object sm := pm
        | throw { isSyntax := false, msg := s!"The value of the scope with prefix \"{scopeKey}\" must be a JSON object." }
      match WHATWG.URL.parseUrl scopeKey (some base) with
      | none => warn := warn.push s!"Invalid scope \"{scopeKey}\" (parsed against base URL \"{base}\")."
      | some u =>
        let (im, w) := sortSpecifierMap (members sm) base
        scopes := scopes.set u.serialize im
        warn := warn ++ w
    scopes := scopes.sortDesc
  let mut integrity : OMap String := #[]
  if let some v := top.get? "integrity" then
    let .object m := v | throw { isSyntax := false, msg := "The \"integrity\" top-level key of an import map must be a JSON object." }
    for (key, iv) in members m do
      match urlLike key base, iv with
      | none, _ => warn := warn.push s!"Invalid integrity key \"{key}\"."
      | some u, .string s => integrity := integrity.set u.serialize s
      | some _, _ => warn := warn.push s!"Invalid integrity metadata for \"{key}\": it must be a string."
  for (k, _) in top do
    if k != "imports" && k != "scopes" && k != "integrity" then
      warn := warn.push s!"Invalid top-level key \"{k}\": only \"imports\", \"scopes\" and \"integrity\" are allowed."
  return ({ imports, scopes, integrity }, warn)

/-- "Merge module specifier maps": the old map with the new entries whose key it does not have
(a conflict keeps the old rule, with a warning). -/
def mergeMaps (new old : SpecifierMap) : SpecifierMap × Array String :=
  new.foldl (fun (m, w) (k, v) =>
    if old.contains k then (m, w.push s!"An import map rule for specifier \"{k}\" was ignored: an earlier import map has one.")
    else (m.set k v, w)) (old, #[])

/-- A specifier key applies to a specifier (a rule of "resolve an imports match"): equal to it,
or ending with "/" and a code unit prefix of it while the specifier is bare or special. -/
def keyApplies (key spec : String) (bareOrSpecial : Bool) : Bool :=
  key == spec || (key.endsWith "/" && isPrefix key spec && bareOrSpecial)

/-- A scope applies to a base URL. -/
def scopeApplies (scopePrefix base : String) : Bool :=
  scopePrefix == base || (scopePrefix.endsWith "/" && isPrefix scopePrefix base)

/-- "Merge existing and new import maps": the global with the rules of `new` added, and the
warnings for the rules that were dropped. -/
def Global.merge (g : Global) (new : ImportMap) : Global × Array String := Id.run do
  let mut old := g.map
  let mut warn : Array String := #[]
  for (scopePrefix, scopeImports0) in new.scopes do
    let mut scopeImports := scopeImports0
    for r in g.resolved do
      if scopeApplies scopePrefix r.base then
        for (key, _) in scopeImports do
          if keyApplies key r.specifier r.bareOrSpecial then
            warn := warn.push s!"An import map rule for specifier \"{key}\" in scope \"{scopePrefix}\" was ignored: a module already resolved with it."
            scopeImports := scopeImports.erase key
    match old.scopes.get? scopePrefix with
    | some prev =>
      let (m, w) := mergeMaps scopeImports prev
      old := { old with scopes := old.scopes.set scopePrefix m.sortDesc }
      warn := warn ++ w
    | none => old := { old with scopes := (old.scopes.set scopePrefix scopeImports).sortDesc }
  for (url, md) in new.integrity do
    if old.integrity.contains url then
      warn := warn.push s!"An import map integrity entry for \"{url}\" was ignored: an earlier import map has one."
    else old := { old with integrity := old.integrity.set url md }
  let mut imports := new.imports
  -- step 6: a rule that applies to an already resolved specifier, by the condition of step
  -- 4.1.1.1 (equal, or a package prefix of a bare or special specifier): WPT
  -- multiple-import-maps/already-resolved-dropped.html drops "https:/" for a resolved URL
  for r in g.resolved do
    for (key, _) in imports do
      if keyApplies key r.specifier r.bareOrSpecial then
        warn := warn.push s!"An import map rule for specifier \"{key}\" was ignored: a module already resolved with it."
        imports := imports.erase key
  let (m, w) := mergeMaps imports old.imports
  return ({ g with map := { old with imports := m.sortDesc } }, warn ++ w)

/-- "Register an import map" for the result of parsing `input` against `base`: the global after
the merge and the warnings, or the error to report at the global (the map is then unchanged). -/
def Global.register (g : Global) (input base : String) : Global × Array String × Option Err :=
  match parse input base with
  | .error e => (g, #[], some e)
  | .ok (m, w) => let (g, w2) := g.merge m; (g, w ++ w2, none)

/-! ## Resolution -/

/-- The entry of `xs` with the longest key (in code units) among those that `ok` accepts; the
first of equal length. A loop over the entries. -/
def longest {α : Type} (ok : String → Bool) (xs : List (String × α)) : Option (String × α) :=
  xs.foldl (fun acc x =>
    if ok x.1 then
      match acc with
      | some y => if (units y.1).length < (units x.1).length then some x else acc
      | none => some x
    else acc) none

/-- "Resolve an imports match": `none` when no key applies; else the URL, or the TypeError
(blocked by null, an address that does not parse, or backtracking above the prefix). In the
specification's descending order the first key that applies is the longest one (an equal key
is longer than any proper prefix), so `longest` picks it. -/
def importsMatch (spec : String) (bareOrSpecial : Bool) (m : SpecifierMap) : Option (Except String String) :=
  (longest (fun k => keyApplies k spec bareOrSpecial) m.toList).map fun (key, r) =>
    match r with
    | none => .error s!"Failed to resolve module specifier \"{spec}\": its resolution was blocked by a null entry for \"{key}\" in the import map."
    | some addr =>
      if key == spec then .ok addr
      else
        let after := (spec.drop key.length).toString
        match WHATWG.URL.parseUrl after (some addr) with
        | none => .error s!"Failed to resolve module specifier \"{spec}\": \"{after}\" does not parse against \"{addr}\"."
        | some u =>
          let s := u.serialize
          if isPrefix addr s then .ok s
          else .error s!"Failed to resolve module specifier \"{spec}\": its resolution backtracks above its prefix \"{key}\"."

/-- The scopes that apply to a base URL, tried longest first: the first import match of one of
them (the scopes are `fuel` at most). -/
def scopesMatch (spec : String) (bareOrSpecial : Bool) (base : String) :
    Nat → List (String × SpecifierMap) → Option (Except String String)
  | 0, _ => none
  | n + 1, scopes =>
    match longest (scopeApplies · base) scopes with
    | none => none
    | some (p, m) =>
      match importsMatch spec bareOrSpecial m with
      | some r => some r
      | none => scopesMatch spec bareOrSpecial base n (scopes.filter (·.1 != p))

/-- "Resolve a module specifier" against the import map of `g`, with `base` the base URL of the
referring script (or the document's): the URL, or the TypeError message; and the global with
the record added to its resolved module set on success. -/
def Global.resolve (g : Global) (base spec : String) : Except String String × Global :=
  let asURL := urlLike spec base
  let normalized := match asURL with | some u => u.serialize | none => spec
  let bareOrSpecial := match asURL with | some u => u.isSpecial | none => true
  let found := match scopesMatch normalized bareOrSpecial base (g.map.scopes.size + 1) g.map.scopes.toList with
    | some r => some r
    | none => importsMatch normalized bareOrSpecial g.map.imports
  let result : Except String String := match found with
    | some r => r
    | none => match asURL with
      | some u => .ok u.serialize
      | none => .error s!"Failed to resolve module specifier \"{spec}\": a bare specifier must be remapped by an import map, and a relative specifier must start with \"/\", \"./\" or \"../\"."
  match result with
  | .ok u => (.ok u, { g with resolved := g.resolved.push { base, specifier := normalized, bareOrSpecial } })
  | .error e => (.error e, g)

/-- "Resolve a module integrity metadata": the integrity of `url` in the import map, or "". -/
def Global.integrityOf (g : Global) (url : String) : String :=
  (g.map.integrity.get? url).getD ""

/-- `HTMLScriptElement.supports(type)`: exact, case-sensitive. -/
def supports (type : String) : Bool :=
  type == "classic" || type == "module" || type == "importmap" || type == "speculationrules"

/-! ## Theorems -/

/-- Kind: invariant (of the loop in `longest`). -/
theorem longest_foldl {α : Type} (ok : String → Bool) (xs : List (String × α)) (acc : Option (String × α))
    (hacc : ∀ y, acc = some y → ok y.1 = true) :
    (∀ r, xs.foldl (fun acc x =>
      if ok x.1 then
        match acc with
        | some y => if (units y.1).length < (units x.1).length then some x else acc
        | none => some x
      else acc) acc = some r →
      ok r.1 = true ∧ (acc = some r ∨ r ∈ xs) ∧
      (∀ y, acc = some y → (units y.1).length ≤ (units r.1).length) ∧
      (∀ x ∈ xs, ok x.1 = true → (units x.1).length ≤ (units r.1).length)) := by
  induction xs generalizing acc with
  | nil =>
    intro r h
    simp only [List.foldl_nil] at h
    subst h
    exact ⟨hacc r rfl, Or.inl rfl, fun y hy => by simp_all, fun x hx => by simp at hx⟩
  | cons x xs ih =>
    intro r h
    simp only [List.foldl_cons] at h
    by_cases hx : ok x.1 = true
    · simp only [hx, if_true] at h
      cases acc with
      | none =>
        have := ih (some x) (fun y hy => by cases hy; exact hx) r h
        refine ⟨this.1, ?_, fun y hy => by simp at hy, ?_⟩
        · rcases this.2.1 with h1 | h1
          · cases h1; exact Or.inr (List.mem_cons_self ..)
          · exact Or.inr (List.mem_cons_of_mem _ h1)
        · intro z hz hzok
          rcases List.mem_cons.mp hz with rfl | hz
          · exact this.2.2.1 z rfl
          · exact this.2.2.2 z hz hzok
      | some y =>
        simp only at h
        by_cases hl : (units y.1).length < (units x.1).length
        · simp only [hl, if_true] at h
          have := ih (some x) (fun z hz => by cases hz; exact hx) r h
          refine ⟨this.1, ?_, fun z hz => ?_, ?_⟩
          · rcases this.2.1 with h1 | h1
            · cases h1; exact Or.inr (List.mem_cons_self ..)
            · exact Or.inr (List.mem_cons_of_mem _ h1)
          · cases hz; have := this.2.2.1 x rfl; omega
          · intro z hz hzok
            rcases List.mem_cons.mp hz with rfl | hz
            · exact this.2.2.1 z rfl
            · exact this.2.2.2 z hz hzok
        · simp only [hl, if_false] at h
          have := ih (some y) hacc r h
          refine ⟨this.1, ?_, this.2.2.1, ?_⟩
          · rcases this.2.1 with h1 | h1
            · exact Or.inl h1
            · exact Or.inr (List.mem_cons_of_mem _ h1)
          · intro z hz hzok
            rcases List.mem_cons.mp hz with rfl | hz
            · have := this.2.2.1 y rfl; omega
            · exact this.2.2.2 z hz hzok
    · simp only [hx, if_false, Bool.false_eq_true] at h
      have := ih acc hacc r h
      refine ⟨this.1, ?_, this.2.2.1, ?_⟩
      · rcases this.2.1 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h1)
      · intro z hz hzok
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd hzok hx
        · exact this.2.2.2 z hz hzok

/-- Kind: specification property. Says: the entry that `longest` picks is one of the entries,
`ok` accepts it, and no entry that `ok` accepts has a longer key. With `scopeApplies · base` this
is "the scope that resolution tries first is the one with the longest prefix of the base URL";
with `keyApplies` it is the same for the specifier keys of one map. Does not say: that the
specification's descending code unit order picks the same entry (the reason is in the module
comment; it is checked by the `#guard`s below, not proved). -/
theorem longest_is_longest {α : Type} (ok : String → Bool) (xs : List (String × α)) (r : String × α)
    (h : longest ok xs = some r) :
    r ∈ xs ∧ ok r.1 = true ∧ ∀ x ∈ xs, ok x.1 = true → (units x.1).length ≤ (units r.1).length := by
  have := longest_foldl ok xs none (fun y hy => by simp at hy) r h
  refine ⟨?_, this.1, this.2.2.2⟩
  rcases this.2.1 with h1 | h1
  · simp at h1
  · exact h1

/-- Kind: specification property. Says: a scope applies to a base URL only when its key is a
code unit prefix of the base URL (so the scopes that apply to one base URL are prefixes of one
string, and the longest is the most specific). -/
theorem scopeApplies_prefix (p base : String) (h : scopeApplies p base = true) : isPrefix p base = true := by
  unfold scopeApplies at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨_, h⟩
  · subst h; simp [isPrefix, List.isPrefixOf_iff_prefix]
  · exact h

/-- Kind: equivalence (pages with no import map see no change). Says: with the empty import
map, a specifier resolves to the URL-like or absolute URL that it names, as before import maps
(`LeanJSModules.resolveSpecifier`), and fails when it names none. -/
theorem resolve_empty (base spec : String) :
    ((({} : Global).resolve base spec).1 = match urlLike spec base with
      | some u => .ok u.serialize
      | none => .error s!"Failed to resolve module specifier \"{spec}\": a bare specifier must be remapped by an import map, and a relative specifier must start with \"/\", \"./\" or \"../\".") := by
  unfold Global.resolve
  cases h : urlLike spec base <;>
    simp [scopesMatch, importsMatch, longest]

/-- Kind: specification property. Says: a failed resolution adds nothing to the resolved
module set, and a successful one adds exactly one record. -/
theorem resolve_records (g : Global) (base spec : String) :
    ((g.resolve base spec).1.isOk = false → (g.resolve base spec).2 = g) ∧
    ((g.resolve base spec).1.isOk = true → (g.resolve base spec).2.resolved.size = g.resolved.size + 1) := by
  unfold Global.resolve
  dsimp only
  constructor
  · intro h
    split <;> simp_all [Except.isOk, Except.toBool]
  · intro h
    split <;> simp_all [Except.isOk, Except.toBool]

/-! ## Examples (HTML §8.1.5.2 and the WPT data-driven cases) -/

private def B := "https://example.com/app/main.html"

private def res (m base spec : String) : String :=
  match (({} : Global).register m B).1.resolve base spec with
  | (.ok u, _) => u
  | (.error _, _) => "TypeError"

-- bare specifiers and packages (trailing slashes)
#guard res "{\"imports\":{\"moment\":\"/node_modules/moment/src/moment.js\",\"moment/\":\"/node_modules/moment/src/\"}}" B "moment"
  == "https://example.com/node_modules/moment/src/moment.js"
#guard res "{\"imports\":{\"moment\":\"/node_modules/moment/src/moment.js\",\"moment/\":\"/node_modules/moment/src/\"}}" B "moment/locale/zh-cn.js"
  == "https://example.com/node_modules/moment/src/locale/zh-cn.js"
#guard res "{\"imports\":{}}" B "moment" == "TypeError"
#guard res "{\"imports\":{}}" B "./a.js" == "https://example.com/app/a.js"
-- an address of a package key must end with "/": the key maps to null (blocked)
#guard res "{\"imports\":{\"pkg/\":\"/x\"}}" B "pkg/a" == "TypeError"
-- null blocks; it does not fall back to the URL
#guard res "{\"imports\":{\"/app/a.js\":null}}" B "./a.js" == "TypeError"
-- remapping a URL
#guard res "{\"imports\":{\"/app/a.js\":\"/b.js\"}}" B "./a.js" == "https://example.com/b.js"
-- scopes: the most specific applies, and a less specific one is a fallback
#guard res "{\"imports\":{\"a\":\"/1\"},\"scopes\":{\"/app/\":{\"a\":\"/2\"},\"/app/main.html\":{\"a\":\"/3\"}}}" B "a"
  == "https://example.com/3"
#guard res "{\"imports\":{\"a\":\"/1\"},\"scopes\":{\"/app/\":{\"a\":\"/2\"},\"/\":{\"b\":\"/4\"}}}" B "a" == "https://example.com/2"
#guard res "{\"imports\":{\"a\":\"/1\"},\"scopes\":{\"/app/\":{\"a\":\"/2\"},\"/\":{\"b\":\"/4\"}}}" B "b" == "https://example.com/4"
#guard res "{\"imports\":{\"a\":\"/1\"},\"scopes\":{\"/other/\":{\"a\":\"/2\"}}}" B "a" == "https://example.com/1"
-- a scope with no "/" at the end applies to that URL only
#guard res "{\"scopes\":{\"/app\":{\"a\":\"/2\"}}}" B "a" == "TypeError"
-- backtracking above the prefix is a TypeError
#guard res "{\"imports\":{\"p/\":\"/pkg/\"}}" B "p/../x" == "TypeError"
-- a prefix key does not apply to a URL of a scheme that is not special
#guard res "{\"imports\":{\"data:text/\":\"/x/\"}}" B "data:text/javascript,1" == "data:text/javascript,1"
-- errors: JSON (SyntaxError), types (TypeError)
#guard ((parse "{" B).toOption.isNone && match parse "{" B with | .error e => e.isSyntax | _ => false)
#guard (match parse "[]" B with | .error e => !e.isSyntax | _ => false)
#guard (match parse "{\"imports\":1}" B with | .error e => !e.isSyntax | _ => false)
#guard (match parse "{\"scopes\":{\"/\":1}}" B with | .error e => !e.isSyntax | _ => false)
-- warnings do not fail
#guard (match parse "{\"imports\":{\"\":\"/x\",\"a\":1},\"other\":2}" B with | .ok (_, w) => w.size == 3 | _ => false)
-- the specifier map is sorted in descending code unit order
#guard ((parse "{\"imports\":{\"a/\":\"/1/\",\"a/b/\":\"/2/\",\"b\":\"/3\"}}" B).toOption.map (·.1.imports.map (·.1))) ==
  some #["b", "a/b/", "a/"]
-- merging: the first map's rule persists; a new key is added
#guard (let g := ((({} : Global).register "{\"imports\":{\"a\":\"/1\"}}" B).1.register "{\"imports\":{\"a\":\"/2\",\"b\":\"/3\"}}" B).1
  (g.resolve B "a").1 == .ok "https://example.com/1" && (g.resolve B "b").1 == .ok "https://example.com/3")
-- merging: a rule for an already resolved specifier is dropped
-- merging: a package rule that would apply to an already resolved URL is dropped (WPT
-- multiple-import-maps/already-resolved-dropped.html)
#guard (let g1 := (({} : Global).resolve B "./a.js").2
  let g2 := (g1.register "{\"imports\":{\"https:/\":\"/x\"}}" B).1
  (g2.resolve B "./a.js").1 == .ok "https://example.com/app/a.js")
#guard (let g0 := (({} : Global).register "{\"imports\":{}}" B).1
  let g1 := (g0.resolve B "./a.js").2
  let g2 := (g1.register "{\"imports\":{\"https://example.com/app/a.js\":\"/z.js\"}}" B).1
  (g2.resolve B "./a.js").1 == .ok "https://example.com/app/a.js")
-- an error to rethrow leaves the map as it was
#guard ((({} : Global).register "nope" B).2.2.isSome)
-- integrity
#guard ((({} : Global).register "{\"integrity\":{\"/a.js\":\"sha384-x\",\"b\":\"sha384-y\"}}" B).1.integrityOf "https://example.com/a.js") == "sha384-x"
#guard ((({} : Global).register "{\"integrity\":{\"/a.js\":\"sha384-x\",\"b\":\"sha384-y\"}}" B).1.map.integrity.size) == 1
-- code units: a character outside the BMP is two units, and sorts below U+FFFF
#guard units ("a" ++ String.singleton (Char.ofNat 0x1F600)) == [0x61, 0xD83D, 0xDE00]
#guard unitLt (String.singleton (Char.ofNat 0x1F600)) (String.singleton (Char.ofNat 0xFFFF)) && !unitLt "b" "a" && unitLt "a" "a/" && !unitLt "a" "a"
-- supports
#guard supports "importmap" && supports "module" && !supports "IMPORTMAP" && !supports "json"

end L4Factoidal.HTML.ImportMap
