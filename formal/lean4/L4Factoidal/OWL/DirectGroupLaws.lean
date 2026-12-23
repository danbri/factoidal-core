/-
OWL 2 Direct Semantics, Tables 4–7 and 10, §§2.4–2.5.
https://www.w3.org/TR/2009/REC-owl2-direct-semantics-20091027/
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

The operands are structural expressions. No distinct-name assumption,
choice of RDF encoding, or existence of a resource for a complement or
a list is required. Each ontology is an axiom closure standardised apart.
-/
import L4Factoidal.OWL.DirectEditions

namespace L4Factoidal.OWL.DS
open L4Factoidal.RDF Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}

namespace Interpretation
variable (I : Interpretation v Obj Data)

theorem disjoint_excludes {cs : List ClassExpr} {a b : ClassExpr} {x : Obj}
    (apart : I.disjoint cs) (ha : a ∈ cs) (hb : b ∈ cs)
    (ne : Structural.classId a ≠ Structural.classId b)
    (member : I.expr a x) : ¬ I.expr b x :=
  fun h => apart a ha b hb ne x ⟨member,h⟩

/-- The same source and distinct operands force unequal target values. -/
theorem disjoint_targets {ann : List Annotation} {ps : List ObjPropExpr}
    {p q : ObjPropExpr} {x y z : Obj}
    (apart : I.holds (.disjointObjectProperties ann ps))
    (hp : p ∈ ps) (hq : q ∈ ps) (ne : p ≠ q)
    (left : I.op p x y) (right : I.op q x z) : y ≠ z := by
  rintro rfl
  exact apart p hp q hq ne x y ⟨left,right⟩

/-- Sharing a data value forces unequal sources. Distinct lexical forms
may denote the same data value. -/
theorem disjoint_sources {ann : List Annotation} {ps : List WfIri}
    {p q : WfIri} {x y : Obj} {w : Data}
    (apart : I.holds (.disjointDataProperties ann ps))
    (hp : p ∈ ps) (hq : q ∈ ps) (ne : p ≠ q)
    (left : I.dp p x w) (right : I.dp q y w) : x ≠ y := by
  rintro rfl
  exact apart p hp q hq ne x w ⟨left,right⟩

end Interpretation

variable (v : Vocabulary D) {P : Ontology}

/-- One assignment witnesses every excluded class at once. The premise
may also contain keys, whose truth conditions differ across editions. -/
theorem group_complements {cs : List ClassExpr} {a : ClassExpr} {x : Individual}
    {ann inst : List Annotation} (group : P (.disjointClasses ann cs))
    (ha : a ∈ cs) (member : P (.classAssertion inst a x)) :
    let Q : Ontology := fun g => ∃ b ∈ cs, Structural.classId a ≠ Structural.classId b ∧
      g = .classAssertion [] (.complement b) x
    Entails v P Q ∧ FirstEdition.Entails v P Q := by
  dsimp only
  constructor <;> rintro o d I ⟨σ, sat⟩ <;> refine ⟨σ, ?_⟩ <;>
    rintro _ ⟨b, hb, ne, rfl⟩
  all_goals
    change (I.reassign σ).expr (.complement b) _
    rw [Interpretation.expr]
    exact (I.reassign σ).disjoint_excludes (sat _ group) ha hb ne (sat _ member)

/-- Any set of fillers with distinct property expressions drawn from
one disjoint group satisfies DifferentIndividuals. This includes inverse
property expressions and anonymous individuals. -/
theorem group_different {ps : List ObjPropExpr} {ann : List Annotation}
    {x : Individual} {ys : List Individual} (via : Individual → ObjPropExpr)
    (group : P (.disjointObjectProperties ann ps))
    (included : ∀ y ∈ ys, via y ∈ ps)
    (distinct : ∀ y ∈ ys, ∀ z ∈ ys, y ≠ z → via y ≠ via z)
    (links : ∀ y ∈ ys, ∃ anns, P (.objectPropertyAssertion anns (via y) x y)) :
    let Q : Ontology := (· = .differentIndividuals [] ys)
    Entails v P Q ∧ FirstEdition.Entails v P Q := by
  dsimp only
  constructor <;> rintro o d I ⟨σ, sat⟩ <;> refine ⟨σ, ?_⟩ <;>
    rintro _ rfl y hy z hz ne
  all_goals
    obtain ⟨_, left⟩ := links y hy
    obtain ⟨_, right⟩ := links z hz
    exact (I.reassign σ).disjoint_targets (ann := ann) (x := (I.reassign σ).individual x)
      (sat _ group) (included y hy) (included z hz) (distinct y hy z hz ne)
      (sat _ left) (sat _ right)

#print axioms Interpretation.disjoint_excludes
#print axioms Interpretation.disjoint_targets
#print axioms Interpretation.disjoint_sources
#print axioms group_complements
#print axioms group_different
end L4Factoidal.OWL.DS
