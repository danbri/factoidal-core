import L4Factoidal.Intl.TagData
import L4Factoidal.Util.ArrayQSort

/-!
# Intl: Unicode BCP 47 locale identifiers

ECMA-402 §6.2 (IsStructurallyValidLanguageTag, CanonicalizeUnicodeLocaleId) over UTS 35 part 1:
the `unicode_locale_id` grammar (§3.2, with ECMA-402's limits: no `root`, no language of four
letters, no tag that starts with a script), the canonical syntax (case, variants sorted,
extensions sorted, `-u-` keywords sorted with `true` removed, `-t-` fields sorted) and the
alias replacement of Annex C with the CLDR 49 tables (`Intl.TagData`), and the likely subtags
algorithm (Add and Remove Likely Subtags) for `Intl.Locale.prototype.maximize` and `minimize`
(https://github.com/danbri/factoidal-core/issues/1548, https://github.com/danbri/factoidal-core/issues/505).

Every loop is over the subtags of one tag or bounded by a small constant.
-/

namespace L4Factoidal.Intl.Tag

/-! ## Table lookup: binary search over sorted lines `key\tvalue` -/

/-- The line of `s` that holds byte position `i`: its start and end. -/
def lineAt (s : String) (i : Nat) : Nat × Nat := Id.run do
  let b := s.toUTF8
  let mut a := i
  for _ in [0:b.size] do
    if a == 0 then break
    if b[a - 1]! == 10 then break
    a := a - 1
  let mut e := i
  for _ in [0:b.size] do
    if e ≥ b.size then break
    if b[e]! == 10 then break
    e := e + 1
  return (a, e)

/-- The value of `key` in table `t`. -/
def lookup (t key : String) : Option String := Id.run do
  let b := t.toUTF8
  let mut lo := 0
  let mut hi := b.size
  for _ in [0:64] do
    if lo ≥ hi then break
    let mid := (lo + hi) / 2
    let (a, e) := lineAt t mid
    let line := String.fromUTF8! (b.extract a e)
    let k := (line.splitOn "\t").headD ""
    if k == key then return some ((line.splitOn "\t").getD 1 "")
    if k < key then lo := e + 1 else hi := a
  return none

/-! ## Subtags -/

def isAlpha (s : String) : Bool := !s.isEmpty && s.all Char.isAlpha
def isDigits (s : String) : Bool := !s.isEmpty && s.all Char.isDigit
def isAlnum (s : String) : Bool := !s.isEmpty && s.all Char.isAlphanum

def isLanguage (s : String) : Bool := isAlpha s && (s.length == 2 || s.length == 3 || (5 ≤ s.length && s.length ≤ 8))
def isScript (s : String) : Bool := isAlpha s && s.length == 4
def isRegion (s : String) : Bool := (isAlpha s && s.length == 2) || (isDigits s && s.length == 3)
def isVariant (s : String) : Bool :=
  isAlnum s && ((5 ≤ s.length && s.length ≤ 8) || (s.length == 4 && (s.get 0).isDigit))

def titleCase (s : String) : String :=
  match s.toList with
  | c :: cs => String.ofList (c.toUpper :: cs.map Char.toLower)
  | [] => s

/-- A `unicode_language_id`. -/
structure LangId where
  lang : String
  script : Option String := none
  region : Option String := none
  variants : List String := []
  deriving BEq, Inhabited, Repr

def LangId.toString (l : LangId) : String :=
  "-".intercalate ([l.lang] ++ l.script.toList ++ l.region.toList ++ l.variants)

/-- A locale identifier: its language id, `-u-` attributes and keywords (key, type; "" for
none), `-t-` language id and fields, the other extensions (singleton, subtags), private use. -/
structure Locale where
  id : LangId
  uAttrs : List String := []
  uKeys : List (String × String) := []
  hasU : Bool := false
  tLang : Option LangId := none
  tFields : List (String × String) := []
  hasT : Bool := false
  others : List (Char × List String) := []
  priv : List String := []
  deriving Inhabited, Repr

/-! ## Parsing (IsStructurallyValidLanguageTag) -/

/-- A language id at the front of `ts`, and the rest; `none` when it is not well formed. -/
def parseLangId (ts : List String) : Option (LangId × List String) := do
  match ts with
  | [] => none
  | l :: rest =>
    if !isLanguage l then none
    let (script, rest) := match rest with
      | s :: r => if isScript s then (some (titleCase s), r) else (none, rest)
      | [] => (none, rest)
    let (region, rest) := match rest with
      | r :: rr => if isRegion r then (some r.toUpper, rr) else (none, rest)
      | [] => (none, rest)
    let vs := rest.takeWhile isVariant
    let rest := rest.drop vs.length
    let vs := vs.map String.toLower
    -- no variant twice
    if vs.length != (vs.eraseDups).length then none
    return ({ lang := l.toLower, script, region, variants := vs }, rest)

/-- Subtags up to the next singleton. -/
def untilSingleton (ts : List String) : List String × List String :=
  let xs := ts.takeWhile (·.length != 1)
  (xs, ts.drop xs.length)

def isKey (s : String) : Bool := s.length == 2 && (s.get 0).isAlphanum && (s.get ⟨1⟩).isAlpha
def isTKey (s : String) : Bool := s.length == 2 && (s.get 0).isAlpha && (s.get ⟨1⟩).isDigit
def isType (s : String) : Bool := isAlnum s && 3 ≤ s.length && s.length ≤ 8

/-- `-u-` subtags: attributes, then keywords. -/
def parseU (xs : List String) : Option (List String × List (String × String)) := do
  if xs.isEmpty then none
  let attrs := xs.takeWhile fun x => !isKey x
  if !attrs.all isType then none
  let mut rest := xs.drop attrs.length
  let mut kws : Array (String × String) := #[]
  for _ in [0:xs.length + 1] do
    match rest with
    | [] => break
    | k :: r =>
      if !isKey k then none
      let vs := r.takeWhile fun x => !isKey x
      if !vs.all isType then none
      kws := kws.push (k, "-".intercalate vs)
      rest := r.drop vs.length
  return (attrs, kws.toList)

/-- `-t-` subtags: an optional language id, then fields. -/
def parseT (xs : List String) : Option (Option LangId × List (String × String)) := do
  if xs.isEmpty then none
  let (tl, rest) ← match xs with
    | x :: _ => if isLanguage x then (parseLangId xs).map fun (l, r) => (some l, r) else some (none, xs)
    | [] => some (none, xs)
  let mut rest := rest
  let mut fs : Array (String × String) := #[]
  for _ in [0:xs.length + 1] do
    match rest with
    | [] => break
    | k :: r =>
      if !isTKey k then none
      let vs := r.takeWhile fun x => !isTKey x
      if vs.isEmpty || !vs.all isType then none
      fs := fs.push (k, "-".intercalate vs)
      rest := r.drop vs.length
  if tl.isNone && fs.isEmpty then none
  return (tl, fs.toList)

/-- Parse a tag (case-insensitive); `none` when it is not structurally valid. -/
def parse (s : String) : Option Locale := do
  if s.isEmpty || s.any (fun (c : Char) => !(c.isAlphanum || c == '-')) || s.any (fun (c : Char) => c.toNat > 127) then failure
  let ts := (s.toLower.splitOn "-")
  if ts.any (fun (t : String) => t.isEmpty || t.length > 8) then failure
  let (id, rest) ← parseLangId ts
  let mut loc : Locale := { id }
  let mut rest := rest
  let mut seen : List Char := []
  for _ in [0:ts.length + 1] do
    match rest with
    | [] => break
    | sg :: r =>
      if sg.length != 1 then none
      let c := sg.get 0
      if c == 'x' then
        if r.isEmpty || !r.all (fun x => isAlnum x && x.length ≤ 8) then none
        loc := { loc with priv := r }
        rest := []
        break
      if seen.contains c then none
      seen := c :: seen
      let (xs, r2) := untilSingleton r
      rest := r2
      if c == 'u' then
        let (as, ks) ← parseU xs
        loc := { loc with uAttrs := as, uKeys := ks, hasU := true }
      else if c == 't' then
        let (tl, fs) ← parseT xs
        loc := { loc with tLang := tl, tFields := fs, hasT := true }
      else
        if xs.isEmpty || !xs.all (fun x => isAlnum x && 2 ≤ x.length) then none
        loc := { loc with others := loc.others ++ [(c, xs)] }
  return loc

/-! ## Alias replacement (UTS 35 Annex C) -/

def sortStrs (xs : List String) : List String :=
  (Util.ArrayQSort.qsort xs.toArray (· < ·)).toList

/-- The sub-lists of `xs` with at most two elements (the variants a language alias rule may name). -/
def smallSubsets (xs : List String) : List (List String) :=
  [[]] ++ xs.map (fun x => [x]) ++ (xs.flatMap fun x => xs.filterMap fun y => if x < y then some [x, y] else none)

/-- The language alias rule that matches `l` with the most fields, if any: its matched fields
and its replacement. -/
def langRule (l : LangId) : Option (LangId × LangId) := Id.run do
  let mut best : Option (Nat × LangId × LangId) := none
  for lang in [l.lang, "und"] do
    for sc in [none, l.script] do
      for rg in [none, l.region] do
        for vs in smallSubsets l.variants do
          let rule : LangId := { lang, script := sc, region := rg, variants := vs }
          let key := rule.toString.toLower
          match lookup TagData.languageAliases key with
          | some rep =>
            let score := (if lang == "und" then 0 else 1) + 2 * (sc.isSome.toNat + rg.isSome.toNat + vs.length)
            if best.all (fun b => score > b.1) then
              match parseLangId (rep.toLower.splitOn "-") with
              | some (r, []) => best := some (score, rule, r)
              | _ => pure ()
          | none => pure ()
  return best.map (·.2)

def lookupRegion (r : String) : Option String := lookup TagData.territoryAliases r.toLower

/-- Add likely subtags (UTS 35 §4.4, "Add Likely Subtags"): the maximal language id, or none. -/
def maximize (l : LangId) : Option LangId := Id.run do
  let tries : List LangId :=
    [{ lang := l.lang, script := l.script, region := l.region }, { lang := l.lang, region := l.region },
     { lang := l.lang, script := l.script }, { lang := l.lang }]
    -- `und` with the script: only for a tag with a script (a language with no data stays as it is)
    ++ (if l.lang == "und" || l.script.isNone then [] else [{ lang := "und", script := l.script }])
  for t in tries do
    match lookup TagData.likelySubtags t.toString.toLower with
    | some m =>
      match parseLangId (m.toLower.splitOn "-") with
      | some (r, _) =>
        return some { lang := if l.lang == "und" then r.lang else l.lang,
                      script := l.script <|> r.script, region := l.region <|> r.region, variants := l.variants }
      | none => pure ()
    | none => pure ()
  return none

/-- One pass of alias replacement; `none` when nothing changed. -/
def replaceOnce (l : LangId) : Option LangId := Id.run do
  -- language aliases (with their script, region and variants)
  if let some (rule, rep) := langRule l then
    let vs := l.variants.filter (fun v => !rule.variants.contains v)
    let script := if rule.script.isSome then rep.script else (l.script <|> rep.script)
    let region := if rule.region.isSome then rep.region else (l.region <|> rep.region)
    let lang := if rep.lang == "und" then l.lang else rep.lang
    let lang := if rule.lang == "und" && rep.lang == "und" then l.lang else lang
    let r : LangId := { lang, script, region, variants := sortStrs (vs ++ rep.variants).eraseDups }
    if r != l then return some r
  -- territory aliases: one region, or the likely one of several
  if let some rg := l.region then
    if let some rep := lookupRegion rg then
      let cands := rep.splitOn " "
      let pick := if cands.length ≤ 1 then cands.headD rg else
        match maximize { lang := l.lang, script := l.script } with
        | some m => if cands.contains (m.region.getD "") then m.region.getD "" else cands.headD rg
        | none => cands.headD rg
      if pick != rg then return some { l with region := some pick.toUpper }
  -- script aliases
  if let some sc := l.script then
    if let some rep := lookup TagData.scriptAliases sc.toLower then
      if titleCase rep != sc then return some { l with script := some (titleCase rep) }
  -- variant aliases (a variant that names a language, region or variant)
  for v in l.variants do
    if let some rep := lookup TagData.variantAliases v then
      let vs := l.variants.filter (· != v)
      if isRegion rep then return some { l with variants := vs, region := l.region <|> some rep.toUpper }
      if isVariant rep then return some { l with variants := sortStrs (rep.toLower :: vs).eraseDups }
  return none

/-- Alias replacement until nothing changes (at most 16 passes). -/
def replaceAliases (l : LangId) : LangId := Id.run do
  let mut l := { l with variants := sortStrs l.variants }
  for _ in [0:16] do
    match replaceOnce l with
    | some l' => l := l'
    | none => break
  return l

/-! ## Canonical form -/

/-- The canonical type of a `-u-` key (UTS 35 §3.6.4 and CLDR bcp47 aliases): `true` is removed;
a deprecated or alias type becomes its preferred value; a subdivision of `rg` or `sd` follows
its alias. -/
def canonType (key ty : String) : String :=
  let ty := (lookup TagData.typeAliases s!"u-{key}:{ty.toLower}").getD ty.toLower
  if ty == "true" then "" else
  if key == "rg" || key == "sd" then
    match lookup TagData.subdivisionAliases ty with
    | some rep =>
      let r := (rep.splitOn " ").headD rep
      if isRegion r then r.toLower ++ "zzzz" else r.toLower
    | none => ty
  else ty

def canonTType (key ty : String) : String :=
  let ty := ty.toLower
  (lookup TagData.typeAliases s!"t-{key}:{ty}").getD ty

/-- CanonicalizeUnicodeLocaleId: the canonical string of a parsed tag. -/
def canonicalize (loc : Locale) : String := Id.run do
  let id := replaceAliases loc.id
  let mut parts : Array (Char × String) := #[]
  if loc.hasU then
    -- keywords: the first of each key, sorted by key
    let mut ks : Array (String × String) := #[]
    for (k, t) in loc.uKeys do
      if !ks.any (·.1 == k) then ks := ks.push (k, canonType k t)
    let sorted := Util.ArrayQSort.qsort ks (fun a b => a.1 < b.1)
    let attrs := sortStrs loc.uAttrs.eraseDups
    let body := attrs ++ (sorted.toList.flatMap fun (k, t) => if t.isEmpty then [k] else [k, t])
    parts := parts.push ('u', "-".intercalate body)
  if loc.hasT then
    let tl := loc.tLang.map fun l => (replaceAliases l).toString.toLower
    let fs := (Util.ArrayQSort.qsort loc.tFields.toArray (fun a b => a.1 < b.1)).toList.flatMap fun (k, v) => [k, canonTType k v]
    parts := parts.push ('t', "-".intercalate (tl.toList ++ fs))
  for (c, xs) in loc.others do parts := parts.push (c, "-".intercalate (xs.map String.toLower))
  let ordered := Util.ArrayQSort.qsort parts (fun a b => a.1 < b.1)
  let mut out := id.toString
  for (c, body) in ordered do out := out ++ "-" ++ c.toString ++ "-" ++ body
  if !loc.priv.isEmpty then out := out ++ "-x-" ++ "-".intercalate (loc.priv.map String.toLower)
  return out

/-- The canonical form of a tag, or none when it is not structurally valid. -/
def canonical (s : String) : Option String := (parse s).map canonicalize

/-- Remove likely subtags (UTS 35 §4.4.1, favouring the region): the shortest of language,
language-region, language-script whose maximal form is the tag's maximal form. -/
def minimize (l : LangId) : LangId := Id.run do
  let some m := maximize l | return l
  let base : LangId := { lang := m.lang, script := m.script, region := m.region }
  for t in [({ lang := m.lang } : LangId), { lang := m.lang, region := m.region }, { lang := m.lang, script := m.script }] do
    if maximize t == some base then return { t with variants := l.variants }
  return { base with variants := l.variants }

/-! ## `Intl.Locale` (ECMA-402 §14.1) -/

/-- The `-u-` keys of `Intl.Locale` options, in the order the constructor applies them. -/
def localeKeys : List String := ["ca", "co", "fw", "hc", "kf", "kn", "nu"]

/-- A value that the constructor accepts for option `what` (its syntax; ECMA-402 §14.1.1). -/
def validOption (what v : String) : Bool :=
  match what with
  | "language" => isLanguage v
  | "script" => isScript v
  | "region" => isRegion v
  | "variants" =>
    let vs := v.toLower.splitOn "-"
    !v.isEmpty && vs.all isVariant && vs.length == vs.eraseDups.length
  | _ => -- a `type` of UTS 35: alphanum{3,8} (sep alphanum{3,8})*
    !v.isEmpty && (v.splitOn "-").all isType

/-- UpdateLanguageId and MakeLocaleRecord: the tag of `Intl.Locale(tag, options)`, from the
canonical tag, the language id options (`""`: not given) and the keyword options (key, value;
`""`: not given). The answer is canonical again. -/
def makeLocale (tag : String) (lang script region variants : String) (kws : List (String × String)) :
    Except String String := do
  let some loc := parse tag | throw s!"Incorrect locale information provided: {tag}"
  let loc := { loc with id := replaceAliases loc.id }
  let id := loc.id
  let id := if lang.isEmpty then id else { id with lang := lang.toLower }
  let id := if script.isEmpty then id else { id with script := some (titleCase script) }
  let id := if region.isEmpty then id else { id with region := some region.toUpper }
  let id := if variants.isEmpty then id else { id with variants := variants.toLower.splitOn "-" }
  let mut ks := loc.uKeys
  for (k, v) in kws do
    if !v.isEmpty then
      ks := (ks.filter (·.1 != k)) ++ [(k, v)]
  let loc := { loc with id, uKeys := ks, hasU := loc.hasU || kws.any (!·.2.isEmpty) }
  return canonicalize loc

/-- The parts of a canonical tag that `Intl.Locale`'s accessors read: language, script, region,
variants, baseName, then the type of each key of `localeKeys` (`none` when absent, `""` for a key
with no type). -/
def localeParts (tag : String) : Option (List (Option String)) := do
  let loc ← parse tag
  let id := loc.id
  let base := id.toString
  let kw (k : String) : Option String := (loc.uKeys.find? (·.1 == k)).map (·.2)
  return [some id.lang, id.script, id.region,
    (if id.variants.isEmpty then none else some ("-".intercalate id.variants)), some base]
    ++ localeKeys.map kw

/-- `maximize` and `minimize` (UTS 35 §4.4): the tag with its language id replaced. -/
def withLangId (tag : String) (f : LangId → LangId) : Option String := do
  let loc ← parse tag
  return canonicalize { loc with id := f (replaceAliases loc.id) }

/-! ## Locale info (`Intl.Locale.prototype.getCalendars` and the others, ECMA-402 §14.3) -/

/-- The region a locale's preferences come from: its `rg` keyword, its region, the region of
its likely subtags, else `001`. -/
def infoRegion (loc : Locale) : String :=
  match ((loc.uKeys.find? (·.1 == "rg")).map (·.2)) <|> ((loc.uKeys.find? (·.1 == "sd")).map (·.2)) with
  | some rg => if rg.length ≥ 2 then (rg.take 2).toString.toLower else "001"
  | none =>
    match loc.id.region <|> ((maximize loc.id).bind (·.region)) with
    | some r => r.toLower
    | none => "001"

/-- A field of a region's preferences (`TagData.regionInfo`), with the world's (`001`) as the default. -/
def regionField (region field : String) : String :=
  let get (r : String) : Option String :=
    (lookup TagData.regionInfo r).bind fun row =>
      ((row.splitOn ";").find? (·.startsWith (field ++ "="))).map fun kv => (kv.drop (field.length + 1)).toString
  (get region <|> get "001").getD ""

/-- Locale info `what` of a canonical tag: `ca` calendars, `hc` hour cycles, `co` collations,
`nu` numbering systems, `tz` time zones (none without a region), `dir` text direction (none when
unknown), `week` first day, minimal days, then the weekend days. The region is the `rg` keyword's,
else the `sd` keyword's, else the tag's, else the likely one. -/
def localeInfo (tag what : String) : Option (List String) := do
  let loc ← parse tag
  let kw (k : String) : Option String := (loc.uKeys.find? (·.1 == k)).map (·.2)
  let region := infoRegion loc
  match what with
  | "ca" => return match kw "ca" with
    | some c => [c]
    | none => (regionField region "ca").splitOn " "
  | "hc" => return match kw "hc" with
    | some h => [h]
    | none => (regionField region "hc").splitOn " "
  | "co" => return match kw "co" with
    | some c => [c]
    | none => ["emoji", "eor"]
  | "nu" => return [(kw "nu").getD "latn"]
  | "tz" =>
    let r ← loc.id.region
    let zs ← lookup TagData.regionZones r.toLower
    return zs.splitOn " "
  | "dir" =>
    -- the direction of the script (the tag's, else the likely one); none when CLDR gives none
    let sc ← loc.id.script <|> ((maximize loc.id).bind (·.script))
    let d ← lookup TagData.scriptDirections sc.toLower
    return [d]
  | "week" =>
    let days : List (String × Nat) := [("mon", 1), ("tue", 2), ("wed", 3), ("thu", 4), ("fri", 5), ("sat", 6), ("sun", 7)]
    let fd := match kw "fw" with
      | some d => ((days.find? (fun (p : String × Nat) => p.1 == d)).map (fun (p : String × Nat) => p.2)).getD ((regionField region "fd").toNat?.getD 1)
      | none => (regionField region "fd").toNat?.getD 1
    let ws := (regionField region "ws").toNat?.getD 6
    let we := (regionField region "we").toNat?.getD 7
    let weekend := (List.range 7).filterMap fun i =>
      let d := (ws - 1 + i) % 7 + 1
      if (ws ≤ we && d ≥ ws && d ≤ we) || (ws > we && (d ≥ ws || d ≤ we)) then some (toString d) else none
    let weekend := (Util.ArrayQSort.qsort weekend.toArray (fun a b => a.toNat! < b.toNat!)).toList
    return [toString fd, (regionField region "md")] ++ weekend
  | _ => none

#guard localeInfo "en-US" "hc" == some ["h12", "h23"]
#guard localeInfo "en-US" "week" == some ["7", "1", "6", "7"]
#guard localeInfo "ar" "dir" == some ["rtl"]
#guard localeInfo "und-Zyyy" "dir" == none
#guard localeInfo "en-u-sd-gbeng" "hc" == some ["h23", "h12"]
#guard localeInfo "en" "tz" == none
#guard (localeInfo "en-u-ca-japanese" "ca") == some ["japanese"]

/-! ## The operations the page's `Intl` calls (`n.intl(op, ...)`) -/

/-- Operation `k`: 0 the canonical tag (none: not structurally valid); 1 the parts of a canonical
tag (`localeParts`); 2 maximize, 3 minimize; 4 `makeLocale` (tag, language, script, region,
variants, then the values of `localeKeys`); 5 whether a value is valid for an option (what,
value); 6 locale info (tag, what: `localeInfo`). An error is a RangeError. -/
def op (k : Nat) (xs : Array String) : Except String (List (Option String)) := do
  let a (i : Nat) : String := xs.getD i ""
  match k with
  | 0 => return [canonical (a 0)]
  | 1 => match localeParts (a 0) with
    | some ps => return ps
    | none => throw "not a canonical locale"
  | 2 => return [withLangId (a 0) fun l => (maximize l).getD l]
  | 3 => return [withLangId (a 0) minimize]
  | 4 =>
    let kws := (localeKeys.zip (List.range 7)).map fun (key, i) => (key, a (5 + i))
    return [some (← makeLocale (a 0) (a 1) (a 2) (a 3) (a 4) kws)]
  | 5 => return [some (if validOption (a 0) (a 1) then "1" else "")]
  | 6 => return match localeInfo (a 0) (a 1) with
    | some xs => xs.map some
    | none => []
  | _ => throw "intl: unknown operation"

#guard (op 4 #["en", "de", "", "", "", "gregory", "", "", "h24", "", "", ""]).toOption == some [some "de-u-ca-gregory-hc-h24"]
#guard localeParts "de-Latn-DE-u-ca-gregory-kn" == some [some "de", some "Latn", some "DE", none, some "de-Latn-DE", some "gregory", none, none, none, none, some "", none]

/-! ## Checks (cases of the Test262 intl402/Intl/getCanonicalLocales and intl402/Locale files) -/

#guard canonical "EN-us" == some "en-US"
#guard canonical "art-lojban" == some "jbo"
#guard canonical "sgn-GR" == some "gss"
#guard canonical "cmn" == some "zh"
#guard canonical "zh-hans-cn-u-ca-chinese" == some "zh-Hans-CN-u-ca-chinese"
#guard canonical "en-u-ca-gregory-ca-buddhist" == some "en-u-ca-gregory"
#guard canonical "en-u-kn-true" == some "en-u-kn"
#guard canonical "und-u-kb-yes" == some "und-u-kb"
#guard canonical "en-u-ca-islamic-civil" == some "en-u-ca-islamic-civil"
#guard maximize { lang := "posix" } == none
#guard canonical "en-u-ca-islamicc" == some "en-u-ca-islamic-civil"
#guard canonical "de-DD" == some "de-DE"
#guard canonical "ru-SU" == some "ru-RU"
#guard canonical "hy-arevela" == some "hy"
#guard canonical "x-private" == none
#guard canonical "en-a-bbb-a-ccc" == none
#guard canonical "de-gregory-gregory" == none
#guard canonical "en-b-ccc-a-aaa-x-z" == some "en-a-aaa-b-ccc-x-z"
#guard (maximize { lang := "en" }).map LangId.toString == some "en-Latn-US"
#guard (minimize { lang := "zh", script := some "Hant", region := some "TW" }).toString == "zh-TW"

end L4Factoidal.Intl.Tag
