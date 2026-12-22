/-
OWL 2 Direct Semantics, Tables 5, 6 and 10, second edition.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Check class axioms and restrictions on the endpoints of object property
assertions in one proposed interpretation. Unsupported expressions leave
the answer open, including under negation.
-/
import L4Factoidal.OWL.FiniteExpressions
import L4Factoidal.OWL.StructuralComparison

namespace L4Factoidal.OWL.Finite.Model
open L4Factoidal.RDF Struct

variable {n : Nat} {V : Type} {D : DS.DatatypeMap V} (m : Model n) (v : DS.Vocabulary D)

private theorem implies_iff (u v : Bool) : (!u || v) = true ↔ (u = true → v = true) := by
  cases u <;> cases v <;> decide

private theorem agrees_iff (u v : Bool) : (u == v) = true ↔ (u = true ↔ v = true) := by
  cases u <;> cases v <;> decide

/-- Table 5 ranges over structurally distinct operands. In particular,
reversing an intersection does not introduce a new disjointness demand. -/
private def separated (cs : List ClassExpr) : Bool :=
  cs.all fun a => cs.all fun b =>
    Structural.sameClass a b || every fun x => !(m.expr a x && m.expr b x)

private theorem separated_iff {cs : List ClassExpr} (ok : cs.all covers = true) :
    m.separated cs = true ↔ (m.interpret v).disjoint cs := by
  simp only [separated, List.all_eq_true, DS.Interpretation.disjoint]
  refine forall_congr' fun a => forall_congr' fun ha =>
    forall_congr' fun b => forall_congr' fun hb => ?_
  have covered := List.all_eq_true.mp ok
  simp only [Bool.or_eq_true, Structural.sameClass_iff, Classical.or_iff_not_imp_left, every_iff,
    Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, m.expr_iff v (covered a ha),
    m.expr_iff v (covered b hb), ne_eq]

private theorem equivalent_iff {cs : List ClassExpr} (ok : cs.all covers = true) :
    (cs.all fun a => cs.all fun b => every fun x => m.expr a x == m.expr b x) = true ↔
      ∀ a ∈ cs, ∀ b ∈ cs, ∀ x, (m.interpret v).expr a x ↔ (m.interpret v).expr b x := by
  simp only [List.all_eq_true, every_iff]
  refine forall_congr' fun a => forall_congr' fun ha =>
    forall_congr' fun b => forall_congr' fun hb => forall_congr' fun x => ?_
  have covered := List.all_eq_true.mp ok
  rw [agrees_iff, m.expr_iff v (covered a ha), m.expr_iff v (covered b hb)]

private theorem union_iff {cs : List ClassExpr} (ok : cs.all covers = true) (x : Point n) :
    (cs.any fun a => m.expr a x) = true ↔ ∃ a ∈ cs, (m.interpret v).expr a x := by
  rw [List.any_eq_true]
  exact exists_congr fun a => and_congr_right fun ha => m.expr_iff v (List.all_eq_true.mp ok a ha) x

/-- The Boolean result describes one interpretation with fixed individual
assignments. Only the class axioms and domain, range and class assertion
forms are examined here. -/
def classes : Axiom → Option Bool
  | .subClassOf _ a b =>
    if covers a && covers b then some (every fun x => !m.expr a x || m.expr b x) else none
  | .equivalentClasses _ cs =>
    if cs.all covers then
      some (cs.all fun a => cs.all fun b => every fun x => m.expr a x == m.expr b x)
    else none
  | .disjointClasses _ cs =>
    if cs.all covers then some (m.separated cs) else none
  | .disjointUnion _ c cs =>
    if cs.all covers then
      some ((every fun x => m.cls c x == cs.any fun a => m.expr a x) && m.separated cs)
    else none
  | .objectPropertyDomain _ p c =>
    if covers c then some (every fun x => every fun y => !m.op p x y || m.expr c x) else none
  | .objectPropertyRange _ p c =>
    if covers c then some (every fun x => every fun y => !m.op p x y || m.expr c y) else none
  | .classAssertion _ c a =>
    if covers c then some (m.expr c (m.ind a)) else none
  | _ => none

/-- Exactness for both positive and negative answers in the candidate
interpretation. The result concerns satisfaction under one assignment.
A false answer alone cannot exclude other assignments or models. -/
theorem classes_iff {a : Axiom} {b : Bool} (ok : m.classes a = some b) :
    b = true ↔ (m.interpret v).holds a := by
  unfold classes at ok
  split at ok <;> try contradiction
  all_goals split at ok <;> try contradiction
  all_goals rename_i hc
  all_goals cases ok
  · rw [Bool.and_eq_true] at hc
    obtain ⟨ha,hb⟩ := hc
    simp only [DS.Interpretation.holds, every_iff, implies_iff, m.expr_iff v ha, m.expr_iff v hb]
  · exact m.equivalent_iff v hc
  · exact m.separated_iff v hc
  · simp only [DS.Interpretation.holds, Bool.and_eq_true, every_iff, agrees_iff,
      m.cls_iff v, m.union_iff v hc, m.separated_iff v hc]
  · simp only [DS.Interpretation.holds, every_iff, implies_iff, m.op_iff v, m.expr_iff v hc]
  · simp only [DS.Interpretation.holds, every_iff, implies_iff, m.op_iff v, m.expr_iff v hc]
  · rw [DS.Interpretation.holds, ind_eq]
    exact m.expr_iff v hc _

#print axioms classes_iff

end L4Factoidal.OWL.Finite.Model
