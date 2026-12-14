/-
Sufficient numeric inconsistency checks for OWL 2 Direct Semantics,
Tables 3, 4, 5, 7 and 10.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Inputs enumerate a resolved axiom closure. For a named subject and
property, collect constraints on every filler. Any DataOneOf in the
intersection supplies a finite upper bound. Remove only candidates
proved impossible, then count distinct numeric values. An unsupported
literal cannot silently disappear from a bound.
-/
import L4Factoidal.OWL.NumericCode
import L4Factoidal.OWL.DirectModels
import L4Factoidal.OWL.FiniteCardinality

namespace L4Factoidal.OWL.NumericClashes
open L4Factoidal.RDF Struct DS.Numeric

private def rejects (l : WfLiteral) : DataRange → Bool
  | .oneOf ls => ls.all fun m =>
    (readCode l).any fun q => (readCode m).any fun r => decide (q ≠ r)
  | .complement (.oneOf ls) => ls.any fun m =>
    (readCode l).any fun q => (readCode m).any fun r => decide (q = r)
  | .datatype dt => (readCode l).any fun q =>
    decide (integerType dt ∧ ¬ (q = (q.num : Rat) ∧ inBounds dt q.num))
  | _ => false

private def tooSmall (n : Nat) (rs : List DataRange) : Bool :=
  rs.any fun
    | .oneOf ls =>
      let possible := ls.filter fun l => !(rs.any (rejects l))
      possible.all (fun l => (readCode l).isSome) &&
        decide ((possible.filterMap readCode).eraseDups.length < n)
    | _ => false

private def subject : Axiom → Option WfIri
  | .classAssertion _ _ (.named x)
  | .dataPropertyAssertion _ _ (.named x) _ => some x
  | _ => none

private def asserted (xs : List Axiom) (a c : WfIri) : Bool :=
  xs.any fun
    | .classAssertion _ (.cls d) (.named b) => a == b && c == d
    | _ => false

/-- Use explicit assertions, one step of named subclass inclusion and
data property ranges. A negative assertion excludes one value from
the fillers at its own subject without requiring that a filler exists. -/
private def forced (xs : List Axiom) (a : WfIri) : Axiom → Option ClassExpr
  | .classAssertion _ c (.named b) => if a == b then some c else none
  | .subClassOf _ (.cls c) d => if asserted xs a c then some d else none
  | .dataPropertyAssertion _ p (.named b) l =>
    if a == b then some (.dataHasValue p l) else none
  | .negativeDataPropertyAssertion _ p (.named b) l =>
    if a == b then some (.dataAllValuesFrom [p] (.complement (.oneOf [l]))) else none
  | .dataPropertyRange _ p r => some (.dataAllValuesFrom [p] r)
  | _ => none

private def functional (xs : List Axiom) (p : WfIri) : Bool :=
  xs.any fun
    | .functionalDataProperty _ q => p == q
    | _ => false

private def disjoint (xs : List Axiom) (p q : WfIri) : Bool :=
  p != q && xs.any fun
    | .disjointDataProperties _ ps => ps.contains p && ps.contains q
    | _ => false

/-- At this subject, a known value of a functional property forces
every filler to coincide with it. A value of a disjoint property is
excluded from every filler of the property under consideration. -/
private def limit (xs : List Axiom) (p : WfIri) : ClassExpr → Option DataRange
  | .dataAllValuesFrom [q] r => if p == q then some r else none
  | .dataHasValue q l =>
    if p == q && functional xs p then some (.oneOf [l])
    else if disjoint xs p q then some (.complement (.oneOf [l])) else none
  | _ => none

/-- An existential restriction or a lower cardinality bound requires
at least n qualifying fillers for the given property. -/
private def lower : ClassExpr → Option (WfIri × Nat × Option DataRange)
  | .dataHasValue p l => some (p, 1, some (.oneOf [l]))
  | .dataSomeValuesFrom [p] r => some (p, 1, some r)
  | .dataMinCard n p r | .dataExactCard n p r => some (p, n, r)
  | _ => none

/-- Try to refute each lower bound against the intersection of its
qualifier and all required ranges for that property and individual. -/
def checkWhere (reject : Nat → List DataRange → Bool) (xs : List Axiom) : Bool :=
  (xs.filterMap subject).eraseDups.any fun a =>
    let facts := xs.filterMap (forced xs a)
    (facts.filterMap lower).any fun (p, n, r) =>
      reject n (r.toList ++ facts.filterMap (limit xs p))

/-- A negative result leaves consistency unknown. -/
def check (xs : List Axiom) : Bool := checkWhere tooSmall xs

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {e : RealValue → V} {I : DS.Interpretation v Obj Data} {xs : List Axiom}

private theorem rejects_sound (laws : Agrees D e) {l : WfLiteral} {r : DataRange}
    (h : rejects l r = true) : ¬ I.range r (I.literal l) := by
  unfold rejects at h
  split at h
  · rw [DS.Interpretation.range]
    rintro ⟨m, hm, eq⟩
    have hit := List.all_eq_true.mp h m hm
    simp only [Option.any_eq_true, decide_eq_true_eq, readCode_eq] at hit
    obtain ⟨q, hq, p, hp, ne⟩ := hit
    exact ne ((laws.same_value I hq hp).mp eq.symm)
  · rw [DS.Interpretation.range, DS.Interpretation.range]
    obtain ⟨m, hm, hit⟩ := List.any_eq_true.mp h
    simp only [Option.any_eq_true, decide_eq_true_eq, readCode_eq] at hit
    obtain ⟨q, hq, p, hp, eq⟩ := hit
    exact fun neg => neg ⟨m, hm, ((laws.same_value I hq hp).mpr eq).symm⟩
  · obtain ⟨q, hq, test⟩ := (Option.any_eq_true ..).mp h
    rw [readCode_eq] at hq
    obtain ⟨ty, bad⟩ := of_decide_eq_true test
    rw [DS.Interpretation.range, laws.literal I hq,
      laws.datatype_iff I ((realFamily_iff _).mpr (.inr (.inr (.inr ty)))),
      space_integer ty]
    rintro ⟨z, hz, eq⟩
    apply bad
    rw [RealValue.ofRat_eq.mp eq, Rat.num_intCast]
    exact ⟨rfl, hz⟩
  · contradiction

private theorem tooSmall_sound (laws : Agrees D e) {n : Nat} {rs : List DataRange}
    {P : Data → Prop} (many : Direct.AtLeast n P)
    (valid : ∀ y, P y → ∀ r ∈ rs, I.range r y)
    (h : tooSmall n rs = true) : False := by
  obtain ⟨r, hr, hit⟩ := List.any_eq_true.mp h
  split at hit
  · rename_i ls
    let possible := ls.filter fun l => !(rs.any (rejects l))
    let codes := (possible.filterMap readCode).eraseDups
    obtain ⟨all, short⟩ := Bool.and_eq_true_iff.mp hit
    have bound : n ≤ (codes.map fun q => I.embed (e (RealValue.ofRat q))).length := by
      refine Direct.atLeast_le_length _ ?_ many
      intro y hy
      have source := valid y hy _ hr
      rw [DS.Interpretation.range] at source
      obtain ⟨l, hl, rfl⟩ := source
      have keep : l ∈ possible := by
        apply List.mem_filter.mpr
        refine ⟨hl, ?_⟩
        rw [Bool.not_eq_true', List.any_eq_false]
        exact fun r hr h => rejects_sound laws h (valid _ hy r hr)
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all l keep)
      exact List.mem_map.mpr ⟨q, List.mem_eraseDups.mpr
        (List.mem_filterMap.mpr ⟨l, keep, hq⟩), (laws.literal I ((readCode_eq l).symm.trans hq)).symm⟩
    rw [List.length_map] at bound
    exact Nat.not_le_of_lt (of_decide_eq_true short) bound
  · contradiction

private theorem asserted_sound (sat : ∀ f ∈ xs, I.holds f) {a c : WfIri}
    (h : asserted xs a c = true) : I.expr (.cls c) (I.named a) := by
  obtain ⟨f, hf, ok⟩ := List.any_eq_true.mp h
  have hit := sat f hf
  split at ok
  · simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact hit
  · contradiction

private theorem forced_sound (sat : ∀ f ∈ xs, I.holds f) {a : WfIri} {c : ClassExpr}
    (h : c ∈ xs.filterMap (forced xs a)) : I.expr c (I.named a) := by
  obtain ⟨f, hf, ok⟩ := List.mem_filterMap.mp h
  have hit := sat f hf
  unfold forced at ok
  split at ok
  · split at ok <;> cases ok
    rename_i eq
    cases eq_of_beq eq
    exact hit
  · split at ok <;> cases ok
    exact hit _ (asserted_sound sat (by assumption))
  · split at ok <;> cases ok
    rename_i eq
    cases eq_of_beq eq
    rw [DS.Interpretation.expr]
    exact hit
  · split at ok <;> cases ok
    rename_i eq
    cases eq_of_beq eq
    rw [DS.Interpretation.expr]
    refine ⟨_, rfl, ?_⟩
    intro y edge
    rw [DS.Interpretation.range, DS.Interpretation.range]
    rintro ⟨l, hl, rfl⟩
    cases List.mem_singleton.mp hl
    exact hit edge
  · cases ok
    rw [DS.Interpretation.expr]
    exact ⟨_, rfl, hit _⟩
  · contradiction

private theorem functional_sound (sat : ∀ f ∈ xs, I.holds f) {p : WfIri}
    (h : functional xs p = true) : ∀ x y z, I.dp p x y → I.dp p x z → y = z := by
  obtain ⟨f, hf, ok⟩ := List.any_eq_true.mp h
  have hit := sat f hf
  split at ok
  · cases eq_of_beq ok
    exact hit
  · contradiction

private theorem disjoint_sound (sat : ∀ f ∈ xs, I.holds f) {p q : WfIri}
    (h : disjoint xs p q = true) : ∀ x y, ¬ (I.dp p x y ∧ I.dp q x y) := by
  obtain ⟨ne, step⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨f, hf, ok⟩ := List.any_eq_true.mp step
  have hit := sat f hf
  split at ok
  · simp only [Bool.and_eq_true, List.contains_iff_mem] at ok
    exact hit p ok.1 q ok.2 (bne_iff_ne.mp ne)
  · contradiction

private theorem limit_sound (sat : ∀ f ∈ xs, I.holds f) {x : Obj} {c : ClassExpr}
    {p : WfIri} {r : DataRange} (holds : I.expr c x) (h : limit xs p c = some r)
    {y : Data} (edge : I.dp p x y) : I.range r y := by
  unfold limit at h
  split at h
  · split at h <;> cases h
    rename_i eq
    cases eq_of_beq eq
    rw [DS.Interpretation.expr] at holds
    obtain ⟨_, eq, all⟩ := holds
    cases eq
    exact all _ edge
  · split at h
    · cases h
      rename_i test
      obtain ⟨eq, func⟩ := Bool.and_eq_true_iff.mp test
      cases eq_of_beq eq
      rw [DS.Interpretation.expr] at holds
      rw [DS.Interpretation.range]
      exact ⟨_, List.mem_singleton_self _, functional_sound sat func _ _ _ holds edge⟩
    split at h <;> cases h
    rename_i apart
    rw [DS.Interpretation.expr] at holds
    rw [DS.Interpretation.range, DS.Interpretation.range]
    rintro ⟨m, hm, rfl⟩
    cases List.mem_singleton.mp hm
    exact disjoint_sound sat apart _ _ ⟨edge, holds⟩
  · contradiction

private theorem one {P : Data → Prop} {y : Data} (hy : P y) : Direct.AtLeast 1 P :=
  ⟨fun _ => y, fun i j _ => Fin.ext (by omega), fun _ => hy⟩

private theorem lower_sound {x : Obj} {c : ClassExpr} {p : WfIri} {n : Nat}
    {r : Option DataRange} (holds : I.expr c x) (h : lower c = some (p, n, r)) :
    Direct.AtLeast n (I.dataFillers x p r) := by
  unfold lower at h
  split at h <;> cases h <;> rw [DS.Interpretation.expr] at holds
  · apply one
    refine ⟨holds, ?_⟩
    intro d hd
    cases Option.some.inj hd
    rw [DS.Interpretation.range]
    exact ⟨_, List.mem_singleton_self _, rfl⟩
  · obtain ⟨_, eq, y, edge, hy⟩ := holds
    cases eq
    apply one
    refine ⟨edge, ?_⟩
    intro d hd
    cases Option.some.inj hd
    exact hy
  · exact holds
  · exact holds.1

/-- Any refutation of the required number of simultaneous range
members can reuse the same extraction and interpretation of premises. -/
theorem soundWhere (v : DS.Vocabulary D) {reject : Nat → List DataRange → Bool}
    (bad : ∀ {Obj Data : Type} {I : DS.Interpretation v Obj Data}
      {n : Nat} {rs : List DataRange} {P : Data → Prop},
      Direct.AtLeast n P → (∀ y, P y → ∀ r ∈ rs, I.range r y) → reject n rs = true → False)
    {xs : List Axiom} (h : checkWhere reject xs = true) :
    ¬ DS.Satisfiable v (fun a => a ∈ xs) := by
  rintro ⟨_, _, J, σ, sat⟩
  obtain ⟨a, _, step⟩ := List.any_eq_true.mp h
  obtain ⟨⟨p, n, r⟩, hmem, small⟩ := List.any_eq_true.mp step
  obtain ⟨c, hc, test⟩ := List.mem_filterMap.mp hmem
  have many := lower_sound (forced_sound sat hc) test
  refine bad (I := J.reassign σ) many ?_ small
  intro y hy dr hdr
  rcases List.mem_append.mp hdr with localRange | globalRange
  · exact hy.2 dr (Option.mem_toList.mp localRange)
  · obtain ⟨d, hd, found⟩ := List.mem_filterMap.mp globalRange
    exact limit_sound sat (forced_sound sat hd) found hy.1

/-- Sound for any larger map agreeing with the real-family map. An
unknown lexical form contributes no evidence for equality or inequality. -/
theorem sound (v : DS.Vocabulary D) {e : DS.Numeric.RealValue → V}
    (laws : DS.Numeric.Agrees D e) {xs : List Axiom} (h : check xs = true) :
    ¬ DS.Satisfiable v (fun a => a ∈ xs) :=
  soundWhere v (reject := tooSmall) (tooSmall_sound laws) h

#print axioms soundWhere
#print axioms sound

namespace Tests
private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def a : Individual := .named ⟨"urn:a", rfl⟩
private def b : Individual := .named ⟨"urn:b", rfl⟩
private def c : ClassExpr := .cls ⟨"urn:C", rfl⟩
private def int (s : String) : WfLiteral := ⟨⟨s, xsdInteger, none, none⟩, rfl⟩
private def dec (s : String) : WfLiteral := ⟨⟨s, xsdDecimal, none, none⟩, rfl⟩
private def rat (s : String) : WfLiteral := ⟨⟨s, rationalIRI, none, none⟩, rfl⟩
private def short : WfLiteral :=
  ⟨⟨"2", ⟨"http://www.w3.org/2001/XMLSchema#short", rfl⟩, none, none⟩, rfl⟩
private def four : WfLiteral :=
  ⟨⟨"4", ⟨"http://www.w3.org/2001/XMLSchema#int", rfl⟩, none, none⟩, rfl⟩
private def byte : DataRange := .datatype ⟨"http://www.w3.org/2001/XMLSchema#byte", rfl⟩
private def fact := Axiom.classAssertion []
private def sub := Axiom.subClassOf [] c
private def required (r : DataRange) := fact (.dataSomeValuesFrom [p] r) a
private def every (r : DataRange) := ClassExpr.dataAllValuesFrom [p] r
private def minimum (n : Nat) := fact (.dataMinCard n p none) a
private def both := fact (every (.oneOf [dec "0.5", rat "1/2"])) a

-- Finite upper bounds count values across the whole numeric family.
#guard check [both, minimum 2]
#guard !check [both, minimum 1]
#guard !check [both, minimum 0]
#guard !check [fact (every (.oneOf [dec "0.5", rat "1/3"])) a, minimum 2]
#guard check [fact (.dataExactCard 3 p (some (.oneOf [int "0", int "1", dec "1.0"]))) a]
#guard !check [fact (every (.oneOf [int "0", Literal.string "text"])) a, minimum 2]
#guard !check [both, fact (.dataMinCard 2 q none) a]
#guard !check [both, fact (.dataMinCard 2 p none) b]

-- Only a functional property can force its fillers to coincide here.
private def func := Axiom.functionalDataProperty [] p
private def value (l : WfLiteral) := fact (.dataHasValue p l) a
#guard check [func, value (int "18"), value (int "19")]
#guard !check [value (int "18"), value (int "19")]
#guard !check [func, value (int "18"), value (dec "18.0")]
#guard !check [func, value (int "18"), .dataPropertyAssertion [] p b (int "19")]
#guard check [func, value (int "18"), .dataPropertyAssertion [] p a (int "19")]

-- Exclusions concern the same property and subject, by value.
private def negative := Axiom.negativeDataPropertyAssertion []
#guard check [negative p a (int "-0"), value (dec "0.0")]
#guard !check [negative p b (int "-0"), value (dec "0.0")]
#guard !check [negative q a (int "-0"), value (dec "0.0")]
#guard !check [negative p a (int "1"), value (dec "0.0")]
#guard !check [negative p a (int "0"), minimum 0]
#guard !check [negative p a (int "1"), required (.oneOf [int "1", int "2"])]
#guard check [negative p a (int "1"), negative p a (dec "2.0"),
  required (.oneOf [int "1", int "2"])]

-- Integer range checks apply to the value, independently of its spelling.
private def inByte (l : WfLiteral) :=
  [sub (every byte), fact c a, required (.oneOf [l])]
#guard check (inByte (int "6542145"))
#guard check (inByte (dec "1.5"))
#guard check (inByte (int "-129"))
#guard !check (inByte (dec "127.00"))
#guard !check (inByte (int "-128"))
#guard !check [sub (every byte), fact c b, required (.oneOf [int "128"])]

-- Different ranges can exclude different members of the enumeration.
private def intersection (two four' : WfLiteral) :=
  [sub (every (.oneOf [int "3", four'])), sub (every (.oneOf [two, int "3"])), fact c a]
private def without (l : WfLiteral) := required (.complement (.oneOf [l]))
#guard check (without (int "3") :: intersection (int "2") (int "4"))
#guard check (without (int "3") :: intersection short four)
#guard check (without (dec "3.0") :: intersection short four)
#guard !check (without (int "4") :: intersection short four)
#guard !check (intersection short four)

-- An asserted value of one disjoint property excludes that same value
-- at another, including aliases across datatypes.
private def apart := Axiom.disjointDataProperties [] [p, q]
private def leftValue := Axiom.dataPropertyAssertion [] q a (int "10")
#guard check [apart, leftValue, required (.oneOf [dec "10.0"])]
#guard !check [apart, leftValue, required (.oneOf [int "10", int "11"])]
#guard !check [leftValue, required (.oneOf [dec "10.0"])]
#guard !check [.disjointDataProperties [] [p, p], value (int "10")]
end Tests

end L4Factoidal.OWL.NumericClashes
