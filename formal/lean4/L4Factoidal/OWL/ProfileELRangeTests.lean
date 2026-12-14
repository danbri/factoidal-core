/-
OWL 2 Profiles §2.2.6. Controls for the EL grammar and additional
range restriction on a supplied axiom closure. OWL 2 DL's separate
global restrictions and declaration requirements are outside this test.
-/
import L4Factoidal.OWL.ProfileELRangeRefinement

namespace L4Factoidal.OWL.Profiles.EL.RangeTests
open L4Factoidal.RDF Struct Struct.Structural

def chain (p q t : WfIri) : Axiom :=
  .subObjectPropertyOf [] (.chain [.prop p, .prop q]) (.prop t)

def rangeAt (p : WfIri) (c : ClassExpr) : Axiom := .objectPropertyRange [] (.prop p) c

/-- Three singletons each pass. Taking the union of the first two
introduces an unmet obligation. Adding the third discharges it.
Thus merging a premise and a conclusion before checking each one
can give a wrong answer in either direction. -/
theorem union_changes_both_ways (p q t : WfIri) (ne : q ≠ t) {c : ClassExpr} (hc : CE c) :
    let X := fun a => a = chain p q t
    let Y := fun a => a = rangeAt t c
    let Z := fun a => a = rangeAt q c
    let XY := fun a => X a ∨ Y a
    Axioms X ∧ Axioms Y ∧ Axioms Z ∧ AxiomSet XY ∧ ¬RangeRestriction XY ∧
      Axioms (fun a => XY a ∨ Z a) := by
  intro X Y Z XY
  have onlyRange (u : WfIri) : Axioms (fun a => a = rangeAt u c) := by
    constructor
    · rintro _ rfl
      exact .objectPropertyRange ⟨u, rfl⟩ hc
    · intro _ _ _ _ h
      contradiction
  have hx : Axioms X := by
    constructor
    · rintro _ rfl
      apply chain_iff.mpr
      exact ⟨⟨by simp, by
        intro s hs
        simp at hs
        rcases hs with rfl | rfl <;> exact ⟨_, rfl⟩⟩, ⟨_, rfl⟩⟩
    · rintro _ _ _ _ _ _ ⟨_, _, _, _, ha, _⟩
      contradiction
  have hy : Axioms Y := onlyRange t
  have hz : Axioms Z := onlyRange q
  have hxy : AxiomSet XY := (AxiomSet.union_iff X Y).mpr ⟨hx.1, hy.1⟩
  refine ⟨hx, hy, hz, hxy, ?_, (AxiomSet.union_iff XY Z).mpr ⟨hxy, hz.1⟩, ?_⟩
  · intro h
    have needed : Imposes XY t (classId c) := .direct (anns := []) (.inr rfl)
    obtain ⟨u, path, anns, d, ha, _⟩ := h [] [.prop p] q t (.inl rfl) _ needed
    cases path with
    | self => simp [XY, X, Y, chain, rangeAt, ne] at ha
    | step _ e =>
      obtain ⟨_, hem⟩ := e
      simp [XY, X, Y, chain, rangeAt] at hem
  · intro anns ps last target hchain id imposed
    have tail : (ps ++ [ObjPropExpr.prop last]).getLast? = some (.prop last) :=
      List.getLast?_eq_some_iff.mpr ⟨ps, rfl⟩
    simp [XY, X, Y, Z, chain, rangeAt] at hchain
    rw [hchain.2.1] at tail
    simp at tail
    subst last
    obtain ⟨_, _, _, _, ha, eq⟩ := imposed
    simp [XY, X, Y, Z, chain, rangeAt] at ha
    have same : classId c = id := by
      rcases ha with h | h <;> exact h.2.2 ▸ eq
    rw [← same]
    exact .direct (anns := []) (.inr rfl)

theorem shuffled_duplicate (a b : Axiom) (xs : List Axiom) :
    inEL { axioms := a :: b :: a :: xs } = inEL { axioms := b :: a :: xs } := by
  apply inEL_congr
  funext x
  apply propext
  simp [Ontology.written]
  grind

private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def t : WfIri := ⟨"urn:t", rfl⟩
private def u : WfIri := ⟨"urn:u", rfl⟩
private def v : WfIri := ⟨"urn:v", rfl⟩
private def w : WfIri := ⟨"urn:w", rfl⟩
private def z : WfIri := ⟨"urn:z", rfl⟩
private def a : ClassExpr := .cls ⟨"urn:A", rfl⟩
private def b : ClassExpr := .cls ⟨"urn:B", rfl⟩
private def dp : WfIri := ⟨"urn:data", rfl⟩
private def sub (s r : WfIri) : Axiom := .subObjectPropertyOf [] (.single (.prop s)) (.prop r)
private def check (xs : List Axiom) : Bool := inEL { axioms := xs }

-- Zero-length paths on both properties. Only the final link matters.
#guard check [chain p q t]
#guard check [rangeAt t a]
#guard !check [chain p q t, rangeAt t a]
#guard check [chain p q t, rangeAt t a, rangeAt q a]
#guard !check [chain q p t, rangeAt t a, rangeAt q a]
#guard check [chain q p t, rangeAt q a]
#guard check [chain p q t, rangeAt t a, rangeAt q b, rangeAt q a]
#guard !check [chain p q t, rangeAt t a, rangeAt t b, rangeAt q a]
#guard !check [chain p q t, rangeAt t a, .objectPropertyDomain [] (.prop q) a]
#guard !check [chain p q t, rangeAt t a, .equivalentObjectProperties [] [.prop q, .prop t]]
#guard !check [chain p q t, rangeAt t a, chain q u t, rangeAt u a]
#guard check [chain p q t, rangeAt t a, sub q t]
#guard !check [chain p q t, rangeAt t a, sub t q]
#guard !check [.subObjectPropertyOf [] (.chain [.prop p, .prop q, .prop u]) (.prop t),
    rangeAt t a, rangeAt q a]
#guard check [.subObjectPropertyOf [] (.chain [.prop p, .prop q, .prop u]) (.prop t),
    rangeAt t a, rangeAt u a]

-- Inherit A and B at different depths on each side. Close both
-- simple paths to cycles. Losing either required range is observable.
private def paths : List Axiom :=
  [chain p q t, sub u v, sub w z, sub t u, sub q w, sub v u, sub z w]
private def crossed : List Axiom := [rangeAt u a, rangeAt v b, rangeAt w b, rangeAt z a]

#guard check (paths ++ crossed)
#guard check (crossed.reverse ++ paths.reverse ++ paths ++ crossed)
#guard !check (paths ++ [rangeAt u a, rangeAt v b, rangeAt w b])
#guard !check (paths ++ [rangeAt u a, rangeAt v b, rangeAt z a])
#guard !check (paths ++ [rangeAt z a, rangeAt v b, rangeAt z a, rangeAt u a])
#guard !check (paths ++ crossed ++ [rangeAt t (.intersection [a, b])])

-- Literal abbreviations and unordered, repeated operands of a nested
-- intersection are resolved by structural equivalence. Changing a
-- lexical form still matters even when the data values coincide.
private def tag : WfLiteral := ⟨⟨"x@y", rdfLangString, some "en", none⟩, rfl⟩
private def plain (s : String) : WfLiteral := ⟨⟨s, DS.rdfPlainLiteral, none, none⟩, rfl⟩
private def intVal (s : String) : ClassExpr :=
  .dataHasValue dp ⟨⟨s, xsdInteger, none, none⟩, rfl⟩
private def required : ClassExpr :=
  .intersection [a, .someValuesFrom (.prop p) (.intersection [.dataHasValue dp tag, b])]
private def offered (s : String) : ClassExpr :=
  .intersection [.someValuesFrom (.prop p) (.intersection [b, .dataHasValue dp (plain s), b]), a, a]

#guard check (paths ++ [rangeAt v required, rangeAt z (offered "x@y@en")])
#guard !check (paths ++ [rangeAt v required, rangeAt z (offered "x@y@fr")])
#guard check [chain p q t, rangeAt t (intVal "01"), rangeAt q (intVal "01")]
#guard !check [chain p q t, rangeAt t (intVal "01"), rangeAt q (intVal "1")]

-- Annotations on the chain, simple edge and range do not hide them.
private def note : List Annotation := [.mk [] ⟨"urn:note", rfl⟩ (.iri q)]
private def annotated : List Axiom :=
  [.subObjectPropertyOf note (.chain [.prop p, .prop q]) (.prop t),
   .subObjectPropertyOf note (.single (.prop t)) (.prop u),
   .objectPropertyRange note (.prop u) a]

#guard !check annotated
#guard check (rangeAt q a :: annotated)
#guard !check (rangeAt p a :: annotated)

-- Matching ranges cannot compensate for a malformed EL chain.
#guard !check [.subObjectPropertyOf [] (.chain [.prop q]) (.prop t), rangeAt q a, rangeAt t a]
#guard !check [.subObjectPropertyOf [] (.chain [.inverse p, .prop q]) (.prop t),
    rangeAt q a, rangeAt t a]

theorem direct_pass : Axioms (members [chain p q t, rangeAt t a, rangeAt q a]) :=
  (inEL_iff { axioms := [chain p q t, rangeAt t a, rangeAt q a] }).mp (by
    rw [inEL, Bool.and_eq_true]
    refine ⟨by decide +kernel, ?_⟩
    have ht : rangesImposed [chain p q t, rangeAt t a, rangeAt q a] t.val = [a] := rfl
    have hq : rangesImposed [chain p q t, rangeAt t a, rangeAt q a] q.val = [a] := rfl
    unfold chain rangeAt at ht hq
    simp [elRangeRestrictionOk, chain, rangeAt, sameClass_iff, ht, hq])

theorem direct_fail : ¬ Axioms (members [chain p q t, rangeAt t a, rangeAt p a]) := by
  rw [show members [chain p q t, rangeAt t a, rangeAt p a] =
    ({ axioms := [chain p q t, rangeAt t a, rangeAt p a] } : Ontology).written.axioms from rfl,
    ← inEL_iff]
  decide +kernel

#print axioms union_changes_both_ways
#print axioms shuffled_duplicate
#print axioms direct_pass
#print axioms direct_fail

end L4Factoidal.OWL.Profiles.EL.RangeTests
