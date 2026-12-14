/-
OWL 2 Structural Specification §2.1 and Direct Semantics §§2.3.1–2.3.7.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Satisfaction respects the structural identities of the operands. The
converse need not hold, since annotations contribute to identity and
are ignored by the Direct Semantics.
-/
import L4Factoidal.OWL.DirectAxioms
import L4Factoidal.OWL.DirectExpressionLaws

namespace L4Factoidal.OWL.DS.Interpretation
open L4Factoidal.RDF
open Struct Structural

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
variable (I : Interpretation v Obj Data)

private theorem same_pairs {cs ds : List ClassExpr} (ids : images classId cs = images classId ds)
    (R : ClassExpr → ClassExpr → Prop)
    (compatible : ∀ {a b c d}, classId a = classId c → classId b = classId d →
      (R a b ↔ R c d)) :
    (∀ a ∈ cs, ∀ b ∈ cs, R a b) ↔ ∀ a ∈ ds, ∀ b ∈ ds, R a b := by
  obtain ⟨forth, back⟩ := (image_eq_iff classId (members cs) (members ds)).mp ids
  constructor
  · intro all c hc d hd
    obtain ⟨a, ha, ac⟩ := back c hc
    obtain ⟨b, hb, bd⟩ := back d hd
    exact (compatible ac bd).mp (all a ha b hb)
  · intro all a ha b hb
    obtain ⟨c, hc, ac⟩ := forth a ha
    obtain ⟨d, hd, bd⟩ := forth b hb
    exact (compatible ac bd).mpr (all c hc d hd)

private theorem same_members {α : Type} {as bs : List α} (h : members as = members bs)
    (x : α) : x ∈ as ↔ x ∈ bs :=
  Iff.of_eq (congrFun h x)

private theorem literal_eq {a b : WfLiteral} (h : literalId a = literalId b) :
    I.literal a = I.literal b :=
  I.literal_congr (congrArg Prod.fst h)

theorem disjoint_congr {cs ds : List ClassExpr} (ids : images classId cs = images classId ds) :
    I.disjoint cs ↔ I.disjoint ds := by
  apply same_pairs ids (fun a b =>
    classId a ≠ classId b → ∀ x, ¬ (I.expr a x ∧ I.expr b x))
  intro a b c d ac bd
  rw [ac, bd, I.expr_congr ac, I.expr_congr bd]

private theorem equiv_congr {cs ds : List ClassExpr} (ids : images classId cs = images classId ds) :
    (∀ a ∈ cs, ∀ b ∈ cs, ∀ x, I.expr a x ↔ I.expr b x) ↔
    (∀ a ∈ ds, ∀ b ∈ ds, ∀ x, I.expr a x ↔ I.expr b x) := by
  apply same_pairs ids (fun a b => ∀ x, I.expr a x ↔ I.expr b x)
  intro a b c d ac bd
  rw [I.expr_congr ac, I.expr_congr bd]

private theorem union_congr {cs ds : List ClassExpr} (ids : images classId cs = images classId ds)
    (x : Obj) : (∃ c ∈ cs, I.expr c x) ↔ ∃ d ∈ ds, I.expr d x := by
  obtain ⟨forth, back⟩ := (image_eq_iff classId (members cs) (members ds)).mp ids
  constructor
  · rintro ⟨c, hc, hx⟩
    obtain ⟨d, hd, eq⟩ := forth c hc
    exact ⟨d, hd, by rwa [← I.expr_congr eq]⟩
  · rintro ⟨d, hd, hx⟩
    obtain ⟨c, hc, eq⟩ := back d hd
    exact ⟨c, hc, by rwa [I.expr_congr eq]⟩

/-- Any two structurally equivalent axioms have the same truth value
under each interpretation, including any fixed assignment to anonymous
individuals. -/
theorem holds_congr {a b : Axiom} (h : axiomId a = axiomId b) :
    I.holds a ↔ I.holds b := by
  cases a <;> cases b <;> injection h
  all_goals subst_vars
  all_goals simp only [holds]
  case subClassOf.subClassOf sub sup => rw [I.expr_congr sub, I.expr_congr sup]
  case equivalentClasses.equivalentClasses cs => exact I.equiv_congr cs
  case disjointClasses.disjointClasses cs => exact I.disjoint_congr cs
  case disjointUnion.disjointUnion cs =>
    simp only [I.union_congr cs, I.disjoint_congr cs]
  case subObjectPropertyOf.subObjectPropertyOf ps => rw [ps]
  case hasKey.hasKey c ps ds =>
    simp only [key, I.expr_congr c, same_members ps, same_members ds]
  -- All remaining conditions depend on only one operand which is
  -- represented differently in the two trees.
  all_goals
    rename_i same
    first
    | rw [I.expr_congr same]
    | rw [I.range_congr same]
    | rw [I.literal_eq same]
    | simp only [same_members same]

#print axioms disjoint_congr
#print axioms holds_congr

end L4Factoidal.OWL.DS.Interpretation
