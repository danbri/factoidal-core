/-
A sufficient consequence test for OWL 2 Direct Semantics, Tables 6, 7
and 10. https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

A common subject and disjoint object properties force different fillers.
A common literal and disjoint data properties force different subjects.
Each pair can have its own proof. The search considers named individuals
and forward properties in already resolved axiom closures.
-/
import L4Factoidal.OWL.DirectModels

namespace L4Factoidal.OWL.DisjointConsequences
open L4Factoidal.RDF Struct

private def isProp (p : WfIri) : ObjPropExpr → Bool
  | .prop r => p == r
  | .inverse _ => false

private def witnesses (xs : List Axiom) (a b : WfIri) : Axiom → Axiom → Bool
  | .objectPropertyAssertion _ (.prop p) (.named x) (.named i),
    .objectPropertyAssertion _ (.prop q) (.named y) (.named j) =>
    i == a && j == b && x == y && p != q && xs.any fun
      | .disjointObjectProperties _ ps => ps.any (isProp p) && ps.any (isProp q)
      | _ => false
  | .dataPropertyAssertion _ p (.named i) l, .dataPropertyAssertion _ q (.named j) m =>
    i == a && j == b && Structural.literalId l == Structural.literalId m && p != q &&
    xs.any fun
      | .disjointDataProperties _ ps => decide (p ∈ ps) && decide (q ∈ ps)
      | _ => false
  | _, _ => false

private def pair (xs : List Axiom) : Individual → Individual → Bool
  | .named a, .named b => a == b || xs.any fun e => xs.any (witnesses xs a b e)
  | _, _ => false

private def supported (xs : List Axiom) : Axiom → Bool
  | .declaration .. => true
  | .differentIndividuals _ is =>
    let two := is.any fun i => is.any fun j => match i, j with
      | .named a, .named b => a != b
      | _, _ => false
    two && is.all fun i => is.all (pair xs i)
  | _ => false

/-- Acceptance certifies entailment. Failure is inconclusive. -/
def check (xs ys : List Axiom) : Bool := ys.all (supported xs)

private theorem mem_prop {ps : List ObjPropExpr} {p : WfIri}
    (h : ps.any (isProp p) = true) : ObjPropExpr.prop p ∈ ps := by
  obtain ⟨r, hr, he⟩ := List.any_eq_true.mp h
  cases r with
  | inverse _ => contradiction
  | prop r => rwa [eq_of_beq (show (p == r) = true from he)]

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {xs : List Axiom}

private theorem witnesses_sound (sat : ∀ a ∈ xs, I.holds a)
    {a b : WfIri} {e f : Axiom} (he : e ∈ xs) (hf : f ∈ xs)
    (h : witnesses xs a b e f = true) : I.named a ≠ I.named b := by
  have le := sat e he
  have rt := sat f hf
  unfold witnesses at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.any_eq_true] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, ne⟩, d, hd, dis⟩ := h
    have rule := sat d hd
    split at dis
    · obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp dis
      intro eq
      apply rule _ (mem_prop hp) _ (mem_prop hq) (fun e => ne (ObjPropExpr.prop.inj e))
        _ _ ⟨le, ?_⟩
      simpa only [DS.Interpretation.holds, DS.Interpretation.individual, eq] using rt
    · contradiction
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.any_eq_true] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, same⟩, ne⟩, d, hd, dis⟩ := h
    have rule := sat d hd
    split at dis
    · obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp dis
      intro eq
      have lit := I.literal_congr (congrArg Prod.fst same)
      apply rule _ (of_decide_eq_true hp) _ (of_decide_eq_true hq) ne _ _ ⟨le, ?_⟩
      simpa only [DS.Interpretation.holds, DS.Interpretation.individual, eq, lit] using rt
    · contradiction
  · contradiction

theorem sound (v : DS.Vocabulary D) {xs ys : List Axiom} (h : check xs ys = true) :
    DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  apply (DS.entails_iff_satisfaction v _ _).mpr
  intro o d I sat
  apply I.satisfies_model
  intro g hg
  have test := List.all_eq_true.mp h g hg
  unfold supported at test
  split at test
  · trivial
  · intro a ha b hb ne
    have step := List.all_eq_true.mp
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp test).2 a ha) b hb
    unfold pair at step
    split at step
    · rcases Bool.or_eq_true_iff.mp step with eq | rule
      · exact False.elim (ne (congrArg Individual.named (eq_of_beq eq)))
      · simp only [List.any_eq_true] at rule
        obtain ⟨e, he, f, hf, hh⟩ := rule
        exact witnesses_sound sat he hf hh
    · contradiction
  · contradiction

#print axioms sound

namespace Tests
private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def r : WfIri := ⟨"urn:r", rfl⟩
private def s : Individual := .named ⟨"urn:s", rfl⟩
private def a : Individual := .named ⟨"urn:a", rfl⟩
private def b : Individual := .named ⟨"urn:b", rfl⟩
private def c : Individual := .named ⟨"urn:c", rfl⟩
private def edge (t : WfIri) := Axiom.objectPropertyAssertion [] (.prop t)
private def obj (ps : List WfIri) := Axiom.disjointObjectProperties [] (ps.map .prop)
private def dat := Axiom.disjointDataProperties []
private def link (t : WfIri) (i : Individual) (x : String) :=
  Axiom.dataPropertyAssertion [] t i (Literal.string x)
private def diff := Axiom.differentIndividuals []

#guard !check [] [diff [a, b]]
#guard !check [] [diff [a, a]]
#guard !check [edge p s a, edge q s b] [diff [a, b]]
#guard !check [obj [p, q], edge p s a, edge q c b] [diff [a, b]]
#guard !check [obj [p, p], edge p s a, edge p s b] [diff [a, b]]
#guard !check [dat [p, q], link p a "x", link q b "y"] [diff [a, b]]
#guard check [obj [p, q, r], edge p s a, edge q s b, edge r s c] [diff [b, c, a]]
#guard check [dat [p, q, r], link p a "x", link q b "x", link r c "x"] [diff [a, b, c]]

-- Disjointness of p with q and of q with r leaves p and r unconstrained.
private def partialPairs := [obj [p, q], obj [q, r], edge p s a, edge q s b, edge r s c]
#guard check partialPairs [diff [a, b], diff [b, c]]
#guard !check partialPairs [diff [a, b, c]]
#guard check (dat [p, r] :: link p a "x" :: link r c "x" :: partialPairs) [diff [a, b, c]]
end Tests

end L4Factoidal.OWL.DisjointConsequences
