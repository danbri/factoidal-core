/-
OWL 2 Direct Semantics (2012), §2.3.6, Table 10.
OWL 2 RDF-Based Semantics (2012), Tables 5.3, 5.9 and 5.15.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Assertion denotations in fixed interpretations. Pairwise agreement
suffices even if an embedded subject has other successors. The RDF
conditions for a negative assertion concern one shared witness.
-/
import L4Factoidal.OWL.CorrespondenceClasses

namespace L4Factoidal.OWL.Correspondence
open L4Factoidal.RDF Struct RdfBased RL

variable {i : RDF.Interp} {params : Parameters i}

/-- Object target.
Says: The three assertion edges from one witness are equivalent to
property typing and the absence of the pair from its extension.
Does not say: failure to find a triple in a graph excludes the pair. -/
theorem negativeIndividual_iff (h : SemanticTables i params) (a p b : i.idom) :
    (∃ z, NegativeIndividual i z a p b) ↔
      icext i p (i.iIri RDFS.rdfProperty) ∧ ¬ i.iext p a b := by
  constructor
  · rintro ⟨z,edges⟩
    exact ⟨(h.vocabulary.properties.assertionProperty.2 _ _ edges.2.1).2,
      h.properties.negativeIndividual _ _ _ _ edges⟩
  · exact fun ⟨typed,missing⟩ => h.properties.negativeIndividualWitness _ _ _ typed missing

/-- Data target.
Says: A targetValue witness requires both a data property and a value
in LV. Table 5.3 gives the latter from the target edge.
Does not say: every property with a literal target is a data property. -/
theorem negativeValue_iff (h : SemanticTables i params) (a p w : i.idom) :
    (∃ z, NegativeValue i z a p w) ↔
      icext i p (i.iIri owlDatatypeProperty) ∧ icext i w (i.iIri RDFS.rdfsLiteral) ∧ ¬ i.iext p a w := by
  constructor
  · rintro ⟨z,edges⟩
    obtain ⟨typed,missing⟩ := h.properties.negativeValue _ _ _ _ edges
    exact ⟨typed,(h.vocabulary.properties.targetValue.2 _ _ edges.2.2).2,missing⟩
  · exact fun ⟨typed,lit,missing⟩ => h.properties.negativeValueWitness _ _ _ typed lit missing

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {e : Obj → i.idom}

section Object
variable {r : ObjPropExpr} {p : i.idom}
    (agree : ∀ x y, I.op r x y ↔ i.iext p (e x) (e y))
include agree

/-- The property expression may be inverse. Its denotation is p. -/
theorem objectPropertyAssertion_iff (ann : List Annotation) (a b : Individual) :
    I.holds (.objectPropertyAssertion ann r a b) ↔ i.iext p (e (I.individual a)) (e (I.individual b)) :=
  agree _ _

theorem negativeObjectPropertyAssertion_iff (h : SemanticTables i params)
    (typed : icext i p (i.iIri RDFS.rdfProperty)) (ann : List Annotation) (a b : Individual) :
    I.holds (.negativeObjectPropertyAssertion ann r a b) ↔
      ∃ z, NegativeIndividual i z (e (I.individual a)) p (e (I.individual b)) := by
  rw [negativeIndividual_iff h,and_iff_right typed]
  exact not_congr (agree _ _)

end Object

section DataProperty
variable {d : ValueEmbedding Data i} {p : WfIri}
    (agree : ∀ x y, I.dp p x y ↔ i.iext (i.iIri p) (e x) (d.val y))
include agree

/-- Both polarities use the image of the literal value. Vocabulary
membership and the lexical mapping are separate scope conditions. -/
theorem dataPropertyAssertion_iff (ann : List Annotation) (a : Individual) (l : WfLiteral) :
    I.holds (.dataPropertyAssertion ann p a l) ↔
      i.iext (i.iIri p) (e (I.individual a)) (d.val (I.literal l)) :=
  agree _ _

theorem negativeDataPropertyAssertion_iff (h : SemanticTables i params)
    (typed : icext i (i.iIri p) (i.iIri owlDatatypeProperty))
    (ann : List Annotation) (a : Individual) (l : WfLiteral) :
    I.holds (.negativeDataPropertyAssertion ann p a l) ↔
      ∃ z, NegativeValue i z (e (I.individual a)) (i.iIri p) (d.val (I.literal l)) := by
  rw [negativeValue_iff h,and_iff_right typed,and_iff_right (d.literal _)]
  exact not_congr (agree _ _)

end DataProperty

section Identity
variable (I : DS.Interpretation v Obj Data) (e : Obj → i.idom)
    (inj : ∀ x y, e x = e y → x = y) (h : SemanticTables i params)
    (ann : List Annotation) (a b : Individual)
include inj h

/-- Identity compares the denotations of the two individuals. -/
theorem sameIndividual_iff :
    I.holds (.sameIndividual ann [a,b]) ↔
      i.iext (i.iIri owlSameAs) (e (I.individual a)) (e (I.individual b)) := by
  rw [h.relations.sameAs]
  constructor
  · exact fun eq => congrArg e (eq a (by simp) b (by simp))
  · intro eq x hx y hy
    have same := inj _ _ eq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact same
    · exact same.symm
    · rfl

/-- Distinct structural operands can still denote the same object.
Repeating one operand would leave the Direct condition vacuous. -/
theorem differentIndividuals_iff (distinct : a ≠ b) :
    I.holds (.differentIndividuals ann [a,b]) ↔
      i.iext (i.iIri owlDifferentFrom) (e (I.individual a)) (e (I.individual b)) := by
  rw [h.relations.differentFrom]
  constructor
  · exact fun apart eq => apart a (by simp) b (by simp) distinct (inj _ _ eq)
  · intro apart x hx y hy ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (ne rfl).elim
    · exact fun eq => apart (congrArg e eq)
    · exact fun eq => apart (congrArg e eq.symm)
    · exact (ne rfl).elim

end Identity

#print axioms negativeIndividual_iff
#print axioms negativeValue_iff
#print axioms objectPropertyAssertion_iff
#print axioms negativeObjectPropertyAssertion_iff
#print axioms dataPropertyAssertion_iff
#print axioms negativeDataPropertyAssertion_iff
#print axioms sameIndividual_iff
#print axioms differentIndividuals_iff
end L4Factoidal.OWL.Correspondence
