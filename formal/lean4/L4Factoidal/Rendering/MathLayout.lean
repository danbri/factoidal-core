import L4Factoidal.Rendering.Fragment

/-! MathML Core layout (https://w3c.github.io/mathml-core/, section 3) of the boxes whose
`display` is `block math` or `inline math`: the math formatting context.

`Style.lean` gives MathML elements their user agent styles (MathML Core Appendix A) and the
presentational hints of `mspace`. `Layout.layoutTask` lays out the contents of a MathML box
that is not a token element with `mathLayout` below, and measures them with `mathIntrinsic`:
the children are laid out through the `Children` callbacks (`Rendering/Fragment.lean`), each
at its max-content width, and placed on a common baseline.

What this layer does (issue https://github.com/danbri/factoidal-core/issues/1592): the layout
of `mrow` and of every element that falls back to it (§3.3.1.2), the spacing of embellished
operators from the operator dictionary (§3.2.4, Appendix B.1), `mspace` (§3.2.5), `display:
block math` centred in its box, `mfrac` (§3.3.2), `msqrt` and `mroot` (§3.3.3, the sign drawn
as a polygon), `msub`, `msup`, `msubsup` (§3.4.1) and `munder`, `mover`, `munderover`
(§3.4.2) with the fallback parameters of §5.1 (no font's MATH table is read). `mpadded` (§3.3.6). Not yet:
`mmultiscripts`, `movablelimits`, stretchy operators, the OpenType MATH table. -/
namespace L4Factoidal.Rendering.Layout
open DOM CSS

namespace MathML

/-- Token elements (§3.2): their contents are text, laid out by the inline layout. -/
def tokenNames : List String := ["mi", "mn", "mo", "ms", "mtext"]
/-- Grouping elements (§3.3.1): laid out as `mrow`. -/
def groupingNames : List String :=
  ["maction", "math", "merror", "mphantom", "mprescripts", "mrow", "mstyle", "none", "semantics", "a"]
/-- Scripted elements (§3.4). -/
def scriptedNames : List String := ["msub", "msup", "msubsup", "munder", "mover", "munderover", "mmultiscripts"]

def isMath (n : DOM.Node) : Bool := n.type == .element && n.ns == some DOM.mathmlNS

/-- The form of an operator (§3.2.4.2). -/
inductive OpForm where
  | inner | pre | post
  deriving Repr, BEq, Inhabited

/-- MathML Core Appendix B.1, Figure 25: the category of each (character, form) of the operator
dictionary, as ranges of code points. Generated from the specification text of
https://w3c.github.io/mathml-core/ (2026-12-09). -/
def operatorRanges : Array (Char × OpForm × Array (Nat × Nat)) := #[
  ('A', .inner, #[(0x2190,0x2195), (0x219A,0x21AE), (0x21B0,0x21B5), (0x21B9,0x21B9), (0x21BC,0x21D5), (0x21DA,0x21F0), (0x21F3,0x21FF), (0x2794,0x2794), (0x2799,0x2799), (0x279B,0x27A1), (0x27A5,0x27A6), (0x27A8,0x27AF), (0x27B1,0x27B1), (0x27B3,0x27B3), (0x27B5,0x27B5), (0x27B8,0x27B8), (0x27BA,0x27BE), (0x27F0,0x27F1), (0x27F4,0x27FF), (0x2900,0x2920), (0x2934,0x2937), (0x2942,0x2975), (0x297C,0x297F), (0x2B04,0x2B07), (0x2B0C,0x2B11), (0x2B30,0x2B3E), (0x2B40,0x2B4C), (0x2B60,0x2B65), (0x2B6A,0x2B6D), (0x2B70,0x2B73), (0x2B7A,0x2B7D), (0x2B80,0x2B87), (0x2B95,0x2B95), (0x2BA0,0x2BAF), (0x2BB8,0x2BB8)]),
  ('B', .inner, #[(0x002B,0x002B), (0x002D,0x002D), (0x00B1,0x00B1), (0x00F7,0x00F7), (0x0322,0x0322), (0x2044,0x2044), (0x2212,0x2216), (0x2227,0x222A), (0x2236,0x2236), (0x2238,0x2238), (0x228C,0x228E), (0x2293,0x2296), (0x2298,0x2298), (0x229D,0x229F), (0x22BB,0x22BD), (0x22CE,0x22CF), (0x22D2,0x22D3), (0x2795,0x2797), (0x29B8,0x29B8), (0x29BC,0x29BC), (0x29C4,0x29C5), (0x29F5,0x29FB), (0x2A1F,0x2A2E), (0x2A38,0x2A3A), (0x2A3E,0x2A3E), (0x2A40,0x2A4F), (0x2A51,0x2A63), (0x2ADB,0x2ADB), (0x2AF6,0x2AF6), (0x2AFB,0x2AFB), (0x2AFD,0x2AFD)]),
  ('C', .inner, #[(0x0025,0x0025), (0x002A,0x002A), (0x002E,0x002E), (0x003F,0x0040), (0x005E,0x005E), (0x00B7,0x00B7), (0x00D7,0x00D7), (0x0323,0x0323), (0x032E,0x032E), (0x2022,0x2022), (0x2043,0x2043), (0x2217,0x2219), (0x2240,0x2240), (0x2297,0x2297), (0x2299,0x229B), (0x22A0,0x22A1), (0x22BA,0x22BA), (0x22C4,0x22C7), (0x22C9,0x22CC), (0x2305,0x2306), (0x27CB,0x27CB), (0x27CD,0x27CD), (0x29C6,0x29C8), (0x29D4,0x29D7), (0x29E2,0x29E2), (0x2A1D,0x2A1E), (0x2A2F,0x2A37), (0x2A3B,0x2A3D), (0x2A3F,0x2A3F), (0x2A50,0x2A50), (0x2A64,0x2A65), (0x2ADC,0x2ADD), (0x2AFE,0x2AFE)]),
  ('D', .pre, #[(0x0021,0x0021), (0x002B,0x002B), (0x002D,0x002D), (0x00AC,0x00AC), (0x00B1,0x00B1), (0x0331,0x0331), (0x2018,0x2018), (0x201C,0x201C), (0x2200,0x2201), (0x2203,0x2204), (0x2207,0x2207), (0x2212,0x2213), (0x221F,0x2222), (0x2234,0x2235), (0x223C,0x223C), (0x22BE,0x22BF), (0x2310,0x2310), (0x2319,0x2319), (0x2795,0x2796), (0x27C0,0x27C0), (0x299B,0x29AF), (0x2AEC,0x2AED)]),
  ('E', .post, #[(0x0021,0x0022), (0x0025,0x0027), (0x0060,0x0060), (0x00A8,0x00A8), (0x00B0,0x00B0), (0x00B2,0x00B4), (0x00B8,0x00B9), (0x02CA,0x02CB), (0x02D8,0x02DA), (0x02DD,0x02DD), (0x0311,0x0311), (0x0320,0x0320), (0x0325,0x0325), (0x0327,0x0327), (0x0331,0x0331), (0x2019,0x201B), (0x201D,0x201F), (0x2032,0x2037), (0x2057,0x2057), (0x20DB,0x20DC), (0x23CD,0x23CD)]),
  ('F', .pre, #[(0x0028,0x0028), (0x005B,0x005B), (0x007B,0x007B), (0x007C,0x007C), (0x2016,0x2016), (0x2308,0x2308), (0x230A,0x230A), (0x2329,0x2329), (0x2772,0x2772), (0x27E6,0x27E6), (0x27E8,0x27E8), (0x27EA,0x27EA), (0x27EC,0x27EC), (0x27EE,0x27EE), (0x2980,0x2980), (0x2983,0x2983), (0x2985,0x2985), (0x2987,0x2987), (0x2989,0x2989), (0x298B,0x298B), (0x298D,0x298D), (0x298F,0x298F), (0x2991,0x2991), (0x2993,0x2993), (0x2995,0x2995), (0x2997,0x2997), (0x2999,0x2999), (0x29D8,0x29D8), (0x29DA,0x29DA), (0x29FC,0x29FC)]),
  ('G', .post, #[(0x0029,0x0029), (0x005D,0x005D), (0x007C,0x007C), (0x007D,0x007D), (0x2016,0x2016), (0x2309,0x2309), (0x230B,0x230B), (0x232A,0x232A), (0x2773,0x2773), (0x27E7,0x27E7), (0x27E9,0x27E9), (0x27EB,0x27EB), (0x27ED,0x27ED), (0x27EF,0x27EF), (0x2980,0x2980), (0x2984,0x2984), (0x2986,0x2986), (0x2988,0x2988), (0x298A,0x298A), (0x298C,0x298C), (0x298E,0x298E), (0x2990,0x2990), (0x2992,0x2992), (0x2994,0x2994), (0x2996,0x2996), (0x2998,0x2998), (0x2999,0x2999), (0x29D9,0x29D9), (0x29DB,0x29DB), (0x29FD,0x29FD)]),
  ('H', .pre, #[(0x222B,0x2233), (0x2A0B,0x2A1C)]),
  ('I', .post, #[(0x005E,0x005F), (0x007E,0x007E), (0x00AF,0x00AF), (0x02C6,0x02C7), (0x02C9,0x02C9), (0x02CD,0x02CD), (0x02DC,0x02DC), (0x02F7,0x02F7), (0x0302,0x0302), (0x203E,0x203E), (0x2322,0x2323), (0x23B4,0x23B5), (0x23DC,0x23E1)]),
  ('J', .pre, #[(0x220F,0x2211), (0x22C0,0x22C3), (0x2A00,0x2A0A), (0x2A1D,0x2A1E), (0x2AFC,0x2AFC), (0x2AFF,0x2AFF)]),
  ('K', .inner, #[(0x002F,0x002F), (0x005C,0x005C), (0x005F,0x005F), (0x2061,0x2064), (0x2206,0x2206)]),
  ('L', .pre, #[(0x2145,0x2146), (0x2202,0x2202), (0x221A,0x221C)]),
  ('M', .inner, #[(0x002C,0x002C), (0x003A,0x003A), (0x003B,0x003B)])
]

/-- The dictionary properties of an operator (§3.2.4.2): spaces in em. -/
structure OpProps where
  lspace : Float := 5/18
  rspace : Float := 5/18
  stretchy : Bool := false
  symmetric : Bool := false
  largeop : Bool := false
  movablelimits : Bool := false
  deriving Repr

/-- Figure 26: the values of each category; `'0'` is Default and ForceDefault. -/
def categoryProps : Char → OpProps
  | 'A' => {lspace := 5/18, rspace := 5/18, stretchy := true}
  | 'B' => {lspace := 4/18, rspace := 4/18}
  | 'C' => {lspace := 3/18, rspace := 3/18}
  | 'D' | 'E' | 'K' => {lspace := 0, rspace := 0}
  | 'F' | 'G' => {lspace := 0, rspace := 0, stretchy := true, symmetric := true}
  | 'H' => {lspace := 3/18, rspace := 3/18, symmetric := true, largeop := true}
  | 'I' => {lspace := 0, rspace := 0, stretchy := true}
  | 'J' => {lspace := 3/18, rspace := 3/18, symmetric := true, largeop := true, movablelimits := true}
  | 'L' => {lspace := 3/18, rspace := 0}
  | 'M' => {lspace := 0, rspace := 3/18}
  | _ => {}

/-- Figure 24: the two-character ASCII operators, in the order that gives their keys. -/
def twoCharOperators : Array String :=
  #["!!", "!=", "&&", "**", "*=", "++", "+=", "--", "-=", "->", "//", "/=", ":=", "<=", "<>", "==", ">=", "||"]

/-- The category of an operator `(content, form)` (Appendix B.1): `'0'` for Default, `'1'`
for ForceDefault. -/
def category (content : String) (form : OpForm) : Char := Id.run do
  let cs := content.toList
  let units := cs.foldl (fun n c => n + (if c.toNat ≥ 0x10000 then 2 else 1)) 0
  if units != 1 && units != 2 then return '0'
  let mut c : Nat := 0
  if units == 1 then
    c := cs[0]!.toNat
    if 0x320 ≤ c && c ≤ 0x3FF then return '0'
  else if cs.length == 1 then
    -- one character outside the basic plane (two UTF-16 units)
    let d := cs[0]!.toNat
    return if (d == 0x1EEF0 || d == 0x1EEF1) && form == .post then 'I' else '0'
  else
    let second := cs[1]!.toNat
    if second == 0x338 || second == 0x20D2 then c := cs[0]!.toNat
    else match twoCharOperators.findIdx? (· == content) with
      | some i => c := 0x320 + i
      | none => return '0'
  if form == .inner && (c == 0x7C || c == 0x223C) then return '1'
  for (cat, f, ranges) in operatorRanges do
    if f == form && ranges.any (fun (lo, hi) => lo ≤ c && c ≤ hi) then return cat
  return '0'

#guard category "+" .inner == 'B'
#guard category "(" .pre == 'F'
#guard category ")" .post == 'G'
#guard category "∑" .pre == 'J'
#guard category "|" .inner == '1'
#guard category "&&" .inner == 'B'
#guard category "x" .inner == '0'

/-- The in-flow element children of `id` (`collectItems`: not `display: none`, not
absolutely positioned). -/
def inFlowKids (dom : Dom) (styles : Array Computed) (id : Nat) : Array Nat :=
  (dom.get id).kids.filter fun k =>
    (dom.get k).type == .element && (styles[k]!).display != .none && !(styles[k]!).pos.isAbsolute

/-- The text content of a token element: its text, with white space at both ends removed
(§3.2: the text of token elements is trimmed). -/
def tokenText (dom : Dom) (id : Nat) : String :=
  ((dom.textContent id).getD "").trimAscii.toString

/-- Space-like elements (§3.2.5.1): `mtext`, `mspace`, and a grouping element or `mpadded`
whose in-flow children are all space-like. `fuel` bounds the depth. -/
def spaceLike (dom : Dom) (styles : Array Computed) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, id =>
    let n := dom.get id
    if !isMath n then false
    else if n.lname == "mtext" || n.lname == "mspace" then true
    else if groupingNames.contains n.lname || n.lname == "mpadded" then
      (inFlowKids dom styles id).all (spaceLike dom styles fuel)
    else false

/-- One depth step: invalid nodes refuse; space-like tokens have no pending
children; groups supply their existing in-flow children. -/
private def spaceLikeChildren (dom : Dom) (styles : Array Computed) (id : Nat) :
    Option (List Nat) :=
  let n := dom.get id
  if !isMath n then none
  else if n.lname == "mtext" || n.lname == "mspace" then some []
  else if groupingNames.contains n.lname || n.lname == "mpadded" then
    some (inFlowKids dom styles id).toList
  else none

/-- Kind: model linkage. Says: the original verdict at positive fuel is
one classification followed by the original verdict on all pending children.
Does not say: that the DOM is well-formed or that traversal is cheap. -/
private theorem spaceLike_step (dom : Dom) (styles : Array Computed) (fuel id : Nat) :
    spaceLike dom styles (fuel + 1) id =
      (match spaceLikeChildren dom styles id with
       | none => false
       | some kids => kids.all (spaceLike dom styles fuel)) := by
  by_cases hm : isMath (dom.get id) = true
  · by_cases ht : ((dom.get id).lname == "mtext" || (dom.get id).lname == "mspace") = true
    · simp [spaceLike, spaceLikeChildren, hm, ht]
    · by_cases hmem : (dom.get id).lname ∈ groupingNames <;>
        by_cases hpad : (dom.get id).lname = "mpadded" <;>
        simp [spaceLike, spaceLikeChildren, hm, ht, hmem, hpad, Array.all_toList]
  · simp [spaceLike, spaceLikeChildren, hm]

/-- Kind: list model. Says: collecting all one-level child lists with Option.mapM
preserves the conjunction of positive-fuel verdicts, including refusal.
Does not say: that breadth-first and depth-first evaluation have the same cost. -/
private theorem spaceLike_layer (dom : Dom) (styles : Array Computed) (fuel : Nat)
    (ids : List Nat) :
    ids.all (spaceLike dom styles (fuel + 1)) =
      (match ids.mapM (spaceLikeChildren dom styles) with
       | none => false
       | some rows => rows.flatten.all (spaceLike dom styles fuel)) := by
  induction ids with
  | nil => rfl
  | cons id rest ih =>
      simp only [List.all_cons]
      rw [spaceLike_step, ih]
      cases h : spaceLikeChildren dom styles id <;>
        cases hr : rest.mapM (spaceLikeChildren dom styles) <;>
        simp [List.mapM_cons, h, hr, List.flatten_cons, List.all_append]

/-- Kind: list model. Says: duplicate node identifiers do not change a Boolean
universal verdict. Does not say: that deduplication preserves visitation traces. -/
private theorem spaceLike_all_eraseDups (ids : List Nat) (p : Nat → Bool) :
    ids.eraseDups.all p = ids.all p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_eraseDups]

/-- Evaluate one whole depth at a time. The recursive call is a tail call
on the remaining depth; no recursive call is passed into a list combinator.
Deduplication avoids expanding the same node twice at the same depth,
even when the graph has shared children. It is not a claim of linear cost. -/
private def spaceLikeFrontier (children : Nat → Option (List Nat)) : Nat → List Nat → Bool
  | 0, ids => ids.isEmpty
  | _ + 1, [] => true
  | fuel + 1, id :: rest =>
      match (id :: rest).mapM children with
      | none => false
      | some rows => spaceLikeFrontier children fuel rows.flatten.eraseDups

/-- Kind: model refinement. Says: the frontier loop returns the conjunction
of the original verdicts on the pending nodes at the same depth fuel.
Does not say: equality of diagnostic traces, allocations or native timings. -/
private theorem spaceLike_frontier_eq (dom : Dom) (styles : Array Computed)
    (fuel : Nat) (ids : List Nat) :
    spaceLikeFrontier (spaceLikeChildren dom styles) fuel ids =
      ids.all (spaceLike dom styles fuel) := by
  induction fuel generalizing ids with
  | zero => cases ids <;> rfl
  | succ fuel ih =>
      cases ids with
      | nil => rfl
      | cons id rest =>
          rw [spaceLikeFrontier, spaceLike_layer]
          cases h : (id :: rest).mapM (spaceLikeChildren dom styles) <;>
            simp [h, ih, spaceLike_all_eraseDups]

/-- The compiled entry point uses the frontier loop; the original function
remains the specification for proofs. -/
def spaceLikeFast (dom : Dom) (styles : Array Computed) (fuel id : Nat) : Bool :=
  spaceLikeFrontier (spaceLikeChildren dom styles) fuel [id]

/-- Kind: compiler refinement. Says: the two public functions have equal
Boolean results for all inputs. Does not say: that the compiler applied the
replacement, that a malformed DOM has no diagnostics, or that the layout is
fully conformant. The compiled replacement-reach audit is separately required. -/
@[csimp] theorem spaceLike_eq_fast : @spaceLike = @spaceLikeFast := by
  funext dom styles fuel id
  simpa [spaceLikeFast] using (spaceLike_frontier_eq dom styles fuel [id]).symm

#print axioms spaceLike_step
#print axioms spaceLike_layer
#print axioms spaceLike_all_eraseDups
#print axioms spaceLike_frontier_eq
#print axioms spaceLike_eq_fast

-- Closed guards on the same frontier used by the compiled entry point.
#guard spaceLikeFrontier (fun _ => some []) 0 []
#guard !(spaceLikeFrontier (fun _ => some []) 0 [0])
#guard spaceLikeFrontier (fun _ => some []) 1 [0]
#guard !(spaceLikeFrontier (fun _ => none) 1 [0])
#guard !(spaceLikeFrontier (fun id => some [id]) 32 [0])
#guard spaceLikeFrontier (fun id => if id == 0 then some [1, 1] else some []) 2 [0]
#guard !(spaceLikeFrontier (fun id => if id == 0 then some [1, 2] else
    if id == 1 then some [] else none) 2 [0])

/-- The core operator of an embellished operator (§3.2.4.1), or `none` when `id` is not one. -/
def coreOperator (dom : Dom) (styles : Array Computed) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel+1, id =>
    let n := dom.get id
    if !isMath n then none
    else if n.lname == "mo" then some id
    else if scriptedNames.contains n.lname || n.lname == "mfrac" then
      (inFlowKids dom styles id)[0]?.bind (coreOperator dom styles fuel)
    else if groupingNames.contains n.lname || n.lname == "mpadded" then
      let kids := inFlowKids dom styles id
      let ops := kids.filterMap (coreOperator dom styles fuel)
      if ops.size == 1 && kids.all (fun k => (coreOperator dom styles fuel k).isSome || spaceLike dom styles fuel k)
      then ops[0]? else none
    else none

/-! ## Single-path embellished-operator search

Space-like elements cannot themselves have a core operator. Consequently a
group can succeed only when exactly one child occurrence is not space-like.
The original definition remains the proof specification. -/

private def coreGroup (p : Nat → Bool) (f : Nat → Option Nat) (xs : List Nat) : Option Nat :=
  let ops := xs.filterMap f
  if ops.length == 1 && xs.all (fun k => (f k).isSome || p k)
  then ops[0]? else none

/-- Kind: list refinement.
Says: filtering out space-like occurrences does not discard a core operator
when the two classifications are disjoint.
Does not say: that the predicates are cheap. -/
private theorem coreGroup_filterMap (p : Nat → Bool) (f : Nat → Option Nat)
    (hd : ∀ k, p k = true → f k = none) (xs : List Nat) :
    xs.filterMap f = (xs.filter fun k => !p k).filterMap f := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    cases hp : p k with
    | false => simp [List.filter_cons, List.filterMap_cons, hp, ih]
    | true => simp [List.filter_cons, List.filterMap_cons, hp, hd k hp, ih]

/-- Kind: list refinement.
Says: when all children qualify, the number of operator occurrences equals
the number of non-space-like occurrences.
Does not say: distinct node IDs imply distinct occurrences. -/
private theorem coreGroup_counts (p : Nat → Bool) (f : Nat → Option Nat)
    (hd : ∀ k, p k = true → f k = none) (xs : List Nat) :
    xs.all (fun k => (f k).isSome || p k) = true →
      (xs.filterMap f).length = (xs.filter fun k => !p k).length := by
  induction xs with
  | nil => simp
  | cons k ks ih =>
    intro h
    have hk := List.all_eq_true.mp h k (by simp)
    have hks : ks.all (fun k => (f k).isSome || p k) = true :=
      List.all_eq_true.mpr (fun j hj => List.all_eq_true.mp h j (by simp [hj]))
    cases hp : p k with
    | true => simp [List.filter_cons, List.filterMap_cons, hp, hd k hp, ih hks]
    | false =>
      cases hf : f k with
      | none => simp [hf, hp] at hk
      | some v => simp [List.filter_cons, List.filterMap_cons, hp, hf, ih hks]

/-- Kind: model equivalence.
Says: the original group verdict equals following its unique non-space-like
child, under the disjointness hypothesis, preserving duplicate occurrences.
Does not say: that the child has an operator, or that DOM inputs are trees. -/
private theorem coreGroup_eq (p : Nat → Bool) (f : Nat → Option Nat)
    (hd : ∀ k, p k = true → f k = none) (xs : List Nat) :
    coreGroup p f xs =
      (match xs.filter (fun k => !p k) with
       | [k] => f k
       | _ => none) := by
  have hm := coreGroup_filterMap p f hd xs
  cases h : xs.filter (fun k => !p k) with
  | nil => simp [coreGroup, hm, h]
  | cons k rest =>
    cases rest with
    | nil =>
      cases hf : f k with
      | none => simp [coreGroup, hm, h, hf]
      | some v =>
        have ha : xs.all (fun k => (f k).isSome || p k) = true := by
          apply List.all_eq_true.mpr
          intro j hj
          cases hp : p j with
          | true => simp [hp]
          | false =>
            have hj' : j ∈ xs.filter (fun k => !p k) :=
              List.mem_filter.mpr ⟨hj, by simp [hp]⟩
            rw [h] at hj'
            have he : j = k := by simpa using hj'
            subst j
            simp [hf]
        simp [coreGroup, hm, h, hf, ha]
    | cons j rest =>
      cases ha : xs.all (fun k => (f k).isSome || p k) with
      | false => simp [coreGroup, ha]
      | true =>
        have hl := coreGroup_counts p f hd xs ha
        rw [h] at hl
        have hne : (xs.filterMap f).length ≠ 1 := by simp at hl; omega
        simp [coreGroup, ha, hne]

/-- Kind: vocabulary separation.
Says: the grouping vocabulary overlaps neither the operator token nor the
scripted and fraction vocabulary.
Does not say: that the MathML vocabulary is complete. -/
private theorem coreGroup_not_scripted (s : String)
    (h : (groupingNames.contains s || s == "mpadded") = true) :
    s ≠ "mo" ∧ (scriptedNames.contains s || s == "mfrac") = false := by
  have hs : s ∈ groupingNames ∨ s = "mpadded" := by
    simpa [List.contains_iff_mem] using h
  rcases hs with hs | hs
  · simp only [groupingNames, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with h | h | h | h | h | h | h | h | h | h <;> subst s <;> decide
  · subst s
    decide

/-- Kind: source-connected invariant.
Says: a space-like node has no core operator at the same fuel, including
shared child references and cycles.
Does not say: that every node without an operator is space-like. -/
private theorem coreOperator_spaceLike_none (dom : Dom) (styles : Array Computed)
    (fuel id : Nat) (h : spaceLike dom styles fuel id = true) :
    coreOperator dom styles fuel id = none := by
  induction fuel generalizing id with
  | zero => simp [spaceLike] at h
  | succ fuel ih =>
    rw [spaceLike_step] at h
    unfold spaceLikeChildren at h
    by_cases hm : isMath (dom.get id) = true
    · by_cases ht : ((dom.get id).lname == "mtext" || (dom.get id).lname == "mspace") = true
      · have ht' : (dom.get id).lname = "mtext" ∨ (dom.get id).lname = "mspace" := by
          simpa using ht
        rcases ht' with hn | hn <;>
          simp [coreOperator, hm, hn, scriptedNames, groupingNames]
      · by_cases hg : (dom.get id).lname ∈ groupingNames ∨ (dom.get id).lname = "mpadded"
        · have hall : (inFlowKids dom styles id).toList.all (spaceLike dom styles fuel) = true := by
            simpa [hm, ht, hg] using h
          have hgb : (groupingNames.contains (dom.get id).lname || (dom.get id).lname == "mpadded") = true := by
            simpa [List.contains_iff_mem] using hg
          have hn := coreGroup_not_scripted _ hgb
          have hns : ¬ ((dom.get id).lname ∈ scriptedNames ∨ (dom.get id).lname = "mfrac") := by
            simpa [List.contains_iff_mem] using hn.2
          have hz : (inFlowKids dom styles id).toList.filterMap (coreOperator dom styles fuel) = [] :=
            List.filterMap_eq_nil_iff.mpr (fun k hk => ih k (List.all_eq_true.mp hall k hk))
          have hs : ((inFlowKids dom styles id).filterMap (coreOperator dom styles fuel)).size = 0 := by
            simpa only [← Array.toList_filterMap, Array.length_toList, List.length_nil] using congrArg List.length hz
          simp [coreOperator, hm, hn.1, hns, hg, hs]
        · simp [hm, ht, hg] at h
    · simp [hm] at h

/-- Kind: array/list adapter refinement.
Says: the actual group expression agrees with its list model and unique
non-space-like child selection.
Does not say: that either traversal has been measured. -/
private theorem coreOperator_group_eq (dom : Dom) (styles : Array Computed)
    (fuel id : Nat) :
    (let kids := inFlowKids dom styles id
     let ops := kids.filterMap (coreOperator dom styles fuel)
     if ops.size == 1 && kids.all (fun k => (coreOperator dom styles fuel k).isSome || spaceLike dom styles fuel k)
     then ops[0]? else none) =
      (match (inFlowKids dom styles id).toList.filter (fun k => !spaceLike dom styles fuel k) with
       | [k] => coreOperator dom styles fuel k
       | _ => none) := by
  simpa only [coreGroup, ← Array.toList_filterMap, Array.length_toList, Array.all_toList,
    Array.getElem?_toList] using
    coreGroup_eq (spaceLike dom styles fuel) (coreOperator dom styles fuel)
      (fun k hk => coreOperator_spaceLike_none dom styles fuel k hk) (inFlowKids dom styles id).toList

/-- At each positive fuel, either return the operator, refuse, or take a
single tail call. Group selection retains child occurrences rather than
deduplicating node IDs. The existing space-like traversal remains in use. -/
def coreOperatorFast (dom : Dom) (styles : Array Computed) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, id =>
    let n := dom.get id
    if !isMath n then none
    else if n.lname == "mo" then some id
    else if scriptedNames.contains n.lname || n.lname == "mfrac" then
      match (inFlowKids dom styles id)[0]? with
      | some k => coreOperatorFast dom styles fuel k
      | none => none
    else if groupingNames.contains n.lname || n.lname == "mpadded" then
      match (inFlowKids dom styles id).toList.filter (fun k => !spaceLike dom styles fuel k) with
      | [k] => coreOperatorFast dom styles fuel k
      | _ => none
    else none

/-- Kind: compiler refinement.
Says: the public operator lookup returns the same optional core ID for
every DOM, style array, fuel and node ID.
Does not say: that the compiler replacement reaches all native callers,
or that space-like checks have bounded allocation or measured cost. -/
@[csimp] theorem coreOperator_eq_fast : @coreOperator = @coreOperatorFast := by
  funext dom styles fuel id
  induction fuel generalizing id with
  | zero => rfl
  | succ fuel ih =>
    by_cases hm : isMath (dom.get id) = true
    · by_cases hop : (dom.get id).lname = "mo"
      · simp [coreOperator, coreOperatorFast, hm, hop]
      · by_cases hscript : (dom.get id).lname ∈ scriptedNames ∨ (dom.get id).lname = "mfrac"
        · cases hc : (inFlowKids dom styles id)[0]? <;>
            simp [coreOperator, coreOperatorFast, hm, hop, hscript, hc, ih]
        · by_cases hg : (dom.get id).lname ∈ groupingNames ∨ (dom.get id).lname = "mpadded"
          · have he : coreOperator dom styles (fuel + 1) id =
                (match (inFlowKids dom styles id).toList.filter (fun k => !spaceLike dom styles fuel k) with
                 | [k] => coreOperator dom styles fuel k
                 | _ => none) := by
                simpa [coreOperator, hm, hop, hscript, hg] using coreOperator_group_eq dom styles fuel id
            rw [he]
            cases hk : (inFlowKids dom styles id).toList.filter (fun k => !spaceLike dom styles fuel k) with
            | nil => simp [coreOperatorFast, hm, hop, hscript, hg, hk]
            | cons k rest =>
              cases rest <;> simp [coreOperatorFast, hm, hop, hscript, hg, hk, ih]
          · simp [coreOperator, coreOperatorFast, hm, hop, hscript, hg]
    · simp [coreOperator, coreOperatorFast, hm]

#print axioms coreGroup_filterMap
#print axioms coreGroup_counts
#print axioms coreGroup_eq
#print axioms coreGroup_not_scripted
#print axioms coreOperator_spaceLike_none
#print axioms coreOperator_group_eq
#print axioms coreOperator_eq_fast

#guard coreGroup (fun k => k == 2) (fun k => if k == 1 then some 9 else none) [2, 1, 2] == some 9
#guard (coreGroup (fun k => k == 2) (fun k => if k == 1 then some 9 else none) [1, 1]).isNone
#guard (coreGroup (fun k => k == 2) (fun k => if k == 1 then some 9 else none) [1, 3]).isNone
#guard (coreGroup (fun _ => true) (fun _ => none) [2, 2]).isNone

/-- The form of the embellished operator `id`, a child of `parent` (§3.2.4.2), when no
`form` attribute says otherwise. -/
def formIn (dom : Dom) (styles : Array Computed) (parent id : Nat) : OpForm :=
  let p := dom.get parent
  let kids := (inFlowKids dom styles parent).filter fun k => !spaceLike dom styles 32 k
  if groupingNames.contains p.lname || p.lname == "mpadded" || p.lname == "msqrt" then
    if kids.size > 1 && kids[0]? == some id then .pre
    else if kids.size > 1 && kids.back? == some id then .post
    else .inner
  else if scriptedNames.contains p.lname && (inFlowKids dom styles parent)[0]? != some id then .post
  else .inner

/-- `lspace` and `rspace` (px) of the embellished operator `id` in `parent` (§3.2.4.2). -/
def operatorSpacing (dom : Dom) (styles : Array Computed) (parent id core : Nat) : Float × Float :=
  let n := dom.get core
  let fontSize := (styles[core]!).fontSize
  let formAttr := (CSS.attrValue n "form").toLower
  let explicit : Option OpForm :=
    if formAttr == "prefix" then some .pre else if formAttr == "postfix" then some .post
    else if formAttr == "infix" then some .inner else none
  let form := explicit.getD (formIn dom styles parent id)
  let text := tokenText dom core
  let cat0 := category text form
  let cat := if cat0 == '0' && explicit.isNone then
      let a := category text .inner
      if a != '0' then a else
      let b := category text .post
      if b != '0' then b else category text .pre
    else cat0
  let props := categoryProps cat
  let resolve := fun (attr : String) (dflt : Float) =>
    match CSS.mathLength (CSS.attrValue n attr) fontSize with
    | some (CSS.MathLen.px v) => v
    | some (CSS.MathLen.share p) => p*dflt
    | none => dflt
  (resolve "lspace" (props.lspace*fontSize), resolve "rspace" (props.rspace*fontSize))

/-- A MathML box whose contents this module lays out: a MathML element that is not a token
element, with `display` `block math` or `inline math` (here `block` and `inline-block`). -/
def isMathBox (dom : Dom) (styles : Array Computed) (id : Nat) : Bool :=
  let n := dom.get id
  isMath n && !tokenNames.contains n.lname &&
    (let d := (styles[id]!).display
     d == .block || d == .inlineBlock)

/-- A child laid out with its margin box at `(0,0)`: its margin box width, and the distances
from the top of the margin box to its baseline (`ascent`) and from the baseline to the
bottom (`descent`). A box with no baseline sits on its bottom edge. -/
structure Placed where
  result : Result
  width : Float
  ascent : Float
  descent : Float
  deriving Inhabited

/-- The child `item` laid out at its max-content width. -/
def place (kids : Children) (item : Item) (available : Float) (measure : Bool) : Except String Placed := do
  let s := kids.style item
  let (_, hi) ← kids.intrinsic item
  let margins := s.margin.left + s.margin.right
  let r ← kids.layout item 0 0 {available, width := some (max 0 (hi - margins)), measure}
  let ascent := match r.baseline with
    | some b => b
    | none => r.height
  return {result := r, width := hi, ascent, descent := r.height - ascent}

/-- Two fragments as one: the paint, boxes and pending boxes of both. -/
def join (a b : Result) : Result :=
  {a with nodes := a.nodes ++ b.nodes, boxes := a.boxes ++ b.boxes, runs := a.runs ++ b.runs,
          pending := a.pending ++ b.pending, work := a.work + b.work, rough := a.rough || b.rough}

/-- The spaces before and after each item of the row `container` (§3.3.1.2): an embellished
operator's `lspace` and `rspace`, when the container is `math` or not itself an embellished
operator. -/
def rowSpaces (dom : Dom) (styles : Array Computed) (container : Nat) (items : Array Item) : Array (Float × Float) :=
  let addSpace := (dom.get container).lname == "math" || (coreOperator dom styles 32 container).isNone
  items.map fun item => match item with
    | .element k =>
      if !addSpace then (0, 0) else
      match coreOperator dom styles 32 k with
      | some core => operatorSpacing dom styles container k core
      | none => (0, 0)
    | .anonymous .. => (0, 0)

/-- The `mspace` metrics (§3.2.5): the requested line-ascent and line-descent, px. -/
def spaceMetrics (n : DOM.Node) (fontSize : Float) : Float × Float :=
  let get := fun (attr : String) => match CSS.mathLength (CSS.attrValue n attr) fontSize with
    | some (CSS.MathLen.px v) => max 0 v
    | _ => 0
  (get "height", get "depth")

/-- The fallback layout constants of §5.1 for a font of `fontSize` px, when no MATH table is
read: the default rule thickness (this profile's 1/20 em, at least 1 px), and the axis
height (half an x-height of half an em). -/
def ruleThickness (fontSize : Float) : Float := max 1 (fontSize/20)
def axisHeight (fontSize : Float) : Float := fontSize/4

/-- A coloured rectangle of the element `id` (a fraction bar, a radical's overbar). -/
def bar (id : Nat) (s : Computed) (x y w h : Float) : Array Node :=
  if !s.paintVisible || w <= 0 || h <= 0 then #[] else
  #[.paint ⟨some id, {geometry := .rect x y w h, style := {fill := .solid s.color}}⟩]

/-- §3.3.2: the fraction of `num` over `den` in the content box at `(x,y)`. -/
def fracLayout (dom : Dom) (id : Nat) (s : Computed) (num den : Placed) (x y : Float) : Result := Id.run do
  let n := dom.get id
  let rule := ruleThickness s.fontSize
  let thickness := match CSS.mathLength (CSS.attrValue n "linethickness") s.fontSize with
    | some (CSS.MathLen.px v) => max 0 v
    | some (CSS.MathLen.share p) => max 0 (p*rule)
    | none => rule
  let normal := CSS.mathDisplayStyle dom id
  let axis := axisHeight s.fontSize
  let width := max num.width den.width
  let (up, down) :=
    if thickness > 0 then
      let gapNum := if normal then 3*rule else rule
      let gapDen := if normal then 3*rule else rule
      (axis + thickness/2 + gapNum + num.descent, thickness/2 + gapDen + den.ascent - axis)
    else
      -- §3.3.2.2: a stack, its gap at least StackGapMin
      let gapMin := if normal then 7*rule else 3*rule
      let gap := (0 - num.descent) - (den.ascent - 0)
      let extra := if gap < gapMin then (gapMin - gap)/2 else 0
      (extra, extra)
  let up := max 0 up
  let down := max 0 down
  let ascent := max (up + num.ascent) (den.ascent - down)
  let descent := max (num.descent - up) (down + den.descent)
  let baseline := y + ascent
  let numX := x + (width - num.width)/2
  let denX := x + (width - den.width)/2
  let mut out := join (num.result.shift numX (baseline - up - num.ascent)) (den.result.shift denX (baseline + down - den.ascent))
  if thickness > 0 then
    out := {out with nodes := out.nodes ++ bar id s x (baseline - axis - thickness/2) width thickness}
  return {out with height := ascent + descent, baseline := some baseline, lastBaseline := some baseline}

/-- Placed fragments in one row on their baselines, laid at `(0,0)`: the row as a `Placed`.
`spaces` are the spaces before and after each one. -/
def rowOf (placed : Array Placed) (spaces : Array (Float × Float)) (rtl : Bool) : Placed := Id.run do
  let mut width : Float := 0
  let mut ascent : Float := 0
  let mut descent : Float := 0
  for i in [0:placed.size] do
    let p := placed[i]!
    let (l, r) := spaces[i]?.getD (0, 0)
    width := width + l + p.width + r
    ascent := max ascent p.ascent
    descent := max descent p.descent
  let mut out : Result := {}
  let mut x := 0
  for i in [0:placed.size] do
    let p := placed[i]!
    let (l, r) := spaces[i]?.getD (0, 0)
    x := x + l
    let px := if rtl then width - x - p.width else x
    out := join out (p.result.shift px (ascent - p.ascent))
    x := x + p.width + r
  return {result := {out with height := ascent + descent, baseline := some ascent}, width, ascent, descent}

/-- The radical sign of §3.3.3.1 drawn as a polygon (this profile reads no glyph for it):
`w` wide, from `top` to `bottom`, its stem `t` thick. -/
def radicalSign (id : Nat) (s : Computed) (x top bottom w t : Float) (flip : Bool := false) : Array Node :=
  if !s.paintVisible || w <= 0 then #[] else
  let h := bottom - top
  -- right to left, the sign is mirrored (§3.3.3.1: glyph-level mirroring)
  let fx := fun (p : Point) => if flip then (⟨2*x + w - p.x, p.y⟩ : Point) else p
  let pts : List Point := List.map fx [⟨x, top + h*0.55⟩, ⟨x + w*0.3, top + h*0.45⟩, ⟨x + w*0.55, bottom - h*0.25⟩,
    ⟨x + w - t, top⟩, ⟨x + w, top⟩, ⟨x + w*0.6, bottom⟩, ⟨x + w*0.5, bottom⟩, ⟨x + w*0.25, top + h*0.55⟩]
  #[.paint ⟨some id, {geometry := .polygon pts, style := {fill := .solid s.color}}⟩]

/-- §3.3.3: a radical over `base`, with the index `index` for `mroot`. -/
def radicalLayout (dom : Dom) (id : Nat) (s : Computed) (base : Placed) (index : Option Placed) (x y : Float)
    (rtl : Bool := false) : Result := Id.run do
  let rule := ruleThickness s.fontSize
  let normal := CSS.mathDisplayStyle dom id
  let gap := if normal then rule + s.fontSize/8 else 1.25*rule
  let thickness := rule
  let extra := rule
  let signW := 0.556*s.fontSize
  -- the sign covers the base with the gap and the bar
  let signAscent := base.ascent + gap + thickness
  let signDescent := base.descent
  let (lead, indexBox) := match index with
    | none => (0, none)
    | some i =>
      let before := 5/18*s.fontSize
      let after := -10/18*s.fontSize
      let raise := 0.6*(signAscent + signDescent)
      (max 0 (before + i.width + after), some (i, before, raise))
  let ascent0 := signAscent + extra
  let ascent := match indexBox with
    | some (i, _, raise) => max ascent0 (raise - signDescent + i.ascent)
    | none => ascent0
  let descent := match indexBox with
    | some (i, _, raise) => max signDescent (i.descent - (raise - signDescent))
    | none => signDescent
  let baseline := y + ascent
  -- right to left, every inline position is mirrored in the content's width
  let total := lead + signW + base.width
  let mirrorX := fun (px w : Float) => if rtl then x + total - (px - x) - w else px
  let signX := x + lead
  let baseX := signX + signW
  let mut out := base.result.shift (mirrorX baseX base.width) (baseline - base.ascent)
  if let some (i, before, raise) := indexBox then
    out := join out (i.result.shift (mirrorX (x + before) i.width) (baseline + signDescent - raise - i.ascent))
  let top := baseline - signAscent
  let paint := radicalSign id s (mirrorX signX signW) top (baseline + signDescent) signW thickness rtl ++
    bar id s (mirrorX (baseX - thickness) (base.width + thickness)) top (base.width + thickness) thickness
  out := {out with nodes := out.nodes ++ paint}
  return {out with height := ascent + descent, baseline := some baseline, lastBaseline := some baseline}

/-- §3.4.1: `base` with a subscript and/or a superscript. Fallback parameters of §5.1 with
an x-height of half an em. -/
def scriptsLayout (s : Computed) (base : Placed) (sub sup : Option Placed) (x y : Float) (rtl : Bool := false) : Result := Id.run do
  let em := s.fontSize
  let xh := em/2
  let rule := ruleThickness em
  let mut subShift : Float := 0
  let mut supShift : Float := 0
  if let some b := sub then
    subShift := max (0.15*em) (max (base.descent) (b.ascent - 4/5*xh))
  if let some p := sup then
    supShift := max (0.35*em) (max (base.ascent - 0.25*em) (p.descent + 1/4*xh))
  if let (some b, some p) := (sub, sup) then
    let gap := (supShift - p.descent) - (b.ascent - subShift)
    if gap < 4*rule then
      subShift := subShift + (4*rule - gap)
  let ascent := max base.ascent (((sup.map fun p => supShift + p.ascent)).getD 0)
  let descent := max base.descent (((sub.map fun b => subShift + b.descent)).getD 0)
  let baseline := y + ascent
  let total := base.width + max ((sub.map (·.width)).getD 0) ((sup.map (·.width)).getD 0)
  let mirrorX := fun (px w : Float) => if rtl then x + total - (px - x) - w else px
  let mut out := base.result.shift (mirrorX x base.width) (baseline - base.ascent)
  let sx := x + base.width
  if let some b := sub then out := join out (b.result.shift (mirrorX sx b.width) (baseline + subShift - b.ascent))
  if let some p := sup then out := join out (p.result.shift (mirrorX sx p.width) (baseline - supShift - p.ascent))
  return {out with height := ascent + descent, baseline := some baseline, lastBaseline := some baseline}

/-- §3.4.2: `base` with an underscript and/or an overscript, centred. -/
def underOverLayout (s : Computed) (base : Placed) (under over : Option Placed) (x y : Float) : Result := Id.run do
  let rule := ruleThickness s.fontSize
  let gap := 3*rule
  let width := max base.width (max ((under.map (·.width)).getD 0) ((over.map (·.width)).getD 0))
  let overH := (over.map fun o => o.ascent + o.descent + gap).getD 0
  let ascent := base.ascent + overH
  let descent := base.descent + (under.map fun u => gap + u.ascent + u.descent).getD 0
  let baseline := y + ascent
  let mut out := base.result.shift (x + (width - base.width)/2) (baseline - base.ascent)
  if let some o := over then
    out := join out (o.result.shift (x + (width - o.width)/2) (baseline - base.ascent - gap - o.descent - o.ascent))
  if let some u := under then
    out := join out (u.result.shift (x + (width - u.width)/2) (baseline + base.descent + gap))
  return {out with height := ascent + descent, baseline := some baseline, lastBaseline := some baseline}

/-- §3.3.6.1: an `mpadded` attribute resolved against the inner box's value `inner`: a length
(negative clamped to 0 for sizes); a percentage, absent or invalid: `inner` (MathML Core
gives percentages no meaning here; WPT `mpadded-percentage-002.html`). -/
def paddedValue (n : DOM.Node) (attr : String) (fontSize inner : Float) (size : Bool) : Float :=
  match CSS.mathLength (CSS.attrValue n attr) fontSize with
  | some (CSS.MathLen.px v) => if size then max 0 v else v
  | _ => inner

/-- §3.3.6.2: `mpadded` around its inner row `row`: the requested inline size, line-ascent and
line-descent, the content moved by `lspace` and up by `voffset`. Returns the fragment and its
width. -/
def paddedLayout (n : DOM.Node) (s : Computed) (row : Placed) (x y : Float) : Result × Float :=
  let fs := s.fontSize
  let width := paddedValue n "width" fs row.width true
  let ascent := paddedValue n "height" fs row.ascent true
  let descent := paddedValue n "depth" fs row.descent true
  let lspace := paddedValue n "lspace" fs 0 false
  let voffset := paddedValue n "voffset" fs 0 false
  let baseline := y + ascent
  let r := row.result.shift (x + lspace) (baseline - voffset - row.ascent)
  ({r with height := ascent + descent, baseline := some baseline, lastBaseline := some baseline}, width)

/-- The contents of the MathML box `id` (`isMathBox`) in its content box `box`: the result's
`height` is the content height and its baseline the box's alphabetic baseline. -/
def mathLayout (dom : Dom) (styles : Array Computed) (kids : Children) (id : Nat)
    (items : Array Item) (box : ContentBox) : Except String Result := do
  let n := dom.get id
  let s := styles[id]!
  if n.lname == "mspace" then
    let (ascent, descent) := spaceMetrics n s.fontSize
    return {height := ascent + descent, baseline := some (box.y + ascent), lastBaseline := some (box.y + ascent)}
  let mut placed : Array Placed := #[]
  for item in items do
    placed := placed.push (← place kids item box.width box.measure)
  let rtl := s.direction == .rtl
  let name := n.lname
  let count := placed.size
  -- §3.1.2: the math content starts at the inline-start edge of the content box, its right
  -- edge when the direction is right to left
  let finish := fun (r : Result) (w : Float) => if rtl then r.shift (box.width - w) 0 else r
  let wOf := fun (i : Nat) => placed[i]!.width
  -- the schemata with a fixed number of children (§3.3.2 to §3.4.2); with another number of
  -- in-flow children each is laid out as `mrow`
  if name == "mfrac" && count == 2 then
    return finish (fracLayout dom id s placed[0]! placed[1]! box.x box.y) (max (wOf 0) (wOf 1))
  let signW := 0.556*s.fontSize
  if name == "msqrt" then
    let base := rowOf placed (rowSpaces dom styles id items) rtl
    return finish (radicalLayout dom id s base none box.x box.y rtl) (signW + base.width)
  if name == "mroot" && count == 2 then
    let lead := max 0 (5/18*s.fontSize + wOf 1 - 10/18*s.fontSize)
    return finish (radicalLayout dom id s placed[0]! (some placed[1]!) box.x box.y rtl) (lead + signW + wOf 0)
  if name == "msub" && count == 2 then
    return finish (scriptsLayout s placed[0]! (some placed[1]!) none box.x box.y rtl) (wOf 0 + wOf 1)
  if name == "msup" && count == 2 then
    return finish (scriptsLayout s placed[0]! none (some placed[1]!) box.x box.y rtl) (wOf 0 + wOf 1)
  if name == "msubsup" && count == 3 then
    return finish (scriptsLayout s placed[0]! (some placed[1]!) (some placed[2]!) box.x box.y rtl) (wOf 0 + max (wOf 1) (wOf 2))
  if name == "munder" && count == 2 then
    return finish (underOverLayout s placed[0]! (some placed[1]!) none box.x box.y) (max (wOf 0) (wOf 1))
  if name == "mover" && count == 2 then
    return finish (underOverLayout s placed[0]! none (some placed[1]!) box.x box.y) (max (wOf 0) (wOf 1))
  if name == "munderover" && count == 3 then
    return finish (underOverLayout s placed[0]! (some placed[1]!) (some placed[2]!) box.x box.y) (max (wOf 0) (max (wOf 1) (wOf 2)))
  -- §3.3.1.2: the row of the in-flow children on one baseline
  let row := rowOf placed (rowSpaces dom styles id items) rtl
  if name == "mpadded" then
    let (r, w) := paddedLayout n s row box.x box.y
    return finish r w
  -- `display: block math` (§4.1): the math content centred in the content box
  let center := name == "math" && s.display == .block
  let x0 := box.x + (if center then max 0 ((box.width - row.width)/2) else if rtl then box.width - row.width else 0)
  let baseline := box.y + row.ascent
  let r := row.result.shift x0 box.y
  return {r with baseline := some baseline, lastBaseline := some baseline}

/-- The min-content and max-content widths of the contents of the MathML box `id`. -/
def mathIntrinsic (dom : Dom) (styles : Array Computed) (kids : Children) (id : Nat)
    (items : Array Item) : Except String (Float × Float) := do
  let n := dom.get id
  let s := styles[id]!
  let name := n.lname
  if name == "mspace" then return (0, 0)
  let mut sizes : Array (Float × Float) := #[]
  for item in items do
    sizes := sizes.push (← kids.intrinsic item)
  let count := sizes.size
  let widest := sizes.foldl (fun (a, b) (c, d) => (max a c, max b d)) (0, 0)
  if (name == "mfrac" && count == 2) || ((name == "munder" || name == "mover") && count == 2) ||
      (name == "munderover" && count == 3) then return widest
  let signW := 0.556*s.fontSize
  if name == "mroot" && count == 2 then
    let lead := fun (w : Float) => max 0 (5/18*s.fontSize + w - 10/18*s.fontSize)
    return (sizes[0]!.1 + signW + lead sizes[1]!.1, sizes[0]!.2 + signW + lead sizes[1]!.2)
  if (name == "msub" || name == "msup") && count == 2 then
    return (sizes[0]!.1 + sizes[1]!.1, sizes[0]!.2 + sizes[1]!.2)
  if name == "msubsup" && count == 3 then
    return (sizes[0]!.1 + max sizes[1]!.1 sizes[2]!.1, sizes[0]!.2 + max sizes[1]!.2 sizes[2]!.2)
  if name == "mpadded" then
    let spaces := rowSpaces dom styles id items
    let (lo, hi) := (List.range count).foldl (fun (lo, hi) i =>
      let (a, b) := sizes[i]!
      let (l, r) := spaces[i]!
      (lo + l + a + r, hi + l + b + r)) (0, 0)
    return (paddedValue n "width" s.fontSize lo true, paddedValue n "width" s.fontSize hi true)
  let spaces := rowSpaces dom styles id items
  let mut lo : Float := if name == "msqrt" then signW else 0
  let mut hi : Float := lo
  for i in [0:count] do
    let (a, b) := sizes[i]!
    let (l, r) := spaces[i]!
    lo := lo + l + a + r
    hi := hi + l + b + r
  return (lo, hi)

/-- The absolutely positioned children of a MathML box, pending at the start of its content
box (their static position: MathML Core §3.1.2 lays them out as CSS does). -/
def mathAbsolutes (dom : Dom) (styles : Array Computed) (id : Nat) (x y : Float) : Array Pending :=
  (dom.get id).kids.filterMap fun k =>
    let cs := styles[k]!
    if (dom.get k).type == .element && cs.display != .none && cs.pos.isAbsolute then some {id := k, x, y}
    else none

end MathML
end L4Factoidal.Rendering.Layout
