/-
OWL 2 Direct Semantics (2012), §§2.3.1 and 2.3.6, Tables 5 and 10.
OWL 2 RDF-Based Semantics (2012), Tables 5.8 and 5.9.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A class assertion concerns a single denotation. The class axioms
quantify over the whole domain of each interpretation. Separate
RDF typing and any obligations on resources outside the object image.
-/
import L4Factoidal.OWL.CorrespondenceObjects
import L4Factoidal.OWL.DirectAxioms

namespace L4Factoidal.OWL.Correspondence
open L4Factoidal.RDF Struct RdfBased RL

/-- What remains to be checked on resources outside the image. -/
def Outside {α β : Type} (e : α → β) (P : β → Prop) : Prop :=
  ∀ z, (¬ ∃ x, e x = z) → P z

theorem forall_iff {α β : Type} (e : α → β) (P : β → Prop) :
    (∀ z, P z) ↔ (∀ x, P (e x)) ∧ Outside e P := by
  constructor
  · exact fun h => ⟨fun x => h (e x),fun z _ => h z⟩
  · rintro ⟨onImage,rest⟩ z
    by_cases inside : ∃ x, e x = z
    · obtain ⟨x,rfl⟩ := inside
      exact onImage x
    · exact rest z inside

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {i : RDF.Interp} {e : Obj → i.idom}
    {params : Parameters i} {values : Option (ValueEmbedding Data i)} {c d : ClassExpr} {z w : i.idom}

namespace Aligned
variable (left : Aligned I i e params values c z) (right : Aligned I i e params values d w)
    (inj : ∀ x y, e x = e y → x = y) (h : SemanticTables i params)
    (ann : List Annotation)
include left inj h

theorem classAssertion_iff (a : Individual) :
    I.holds (.classAssertion ann c a) ↔ icext i (e (I.individual a)) z :=
  left.extension inj h _

include right

/-- Binary class relations.
Says: given two corresponding descriptions, the subClassOf edge
is equivalent to class typing, the Direct subclass axiom, and
inclusion at every resource outside the image.
Does not say: the RDF resource domain is covered by Direct objects. -/
theorem subclass_iff :
    i.iext (i.iIri rdfsSubClassOf) z w ↔
      icext i z (i.iIri RDFS.rdfsClass) ∧ icext i w (i.iIri RDFS.rdfsClass) ∧
      I.holds (.subClassOf ann c d) ∧ Outside e (fun y => icext i y z → icext i y w) := by
  rw [h.relations.subClassOf,forall_iff e]
  simp only [DS.Interpretation.holds,left.extension inj h,right.extension inj h]

theorem equivalent_iff :
    i.iext (i.iIri owlEquivalentClass) z w ↔
      icext i z (i.iIri RDFS.rdfsClass) ∧ icext i w (i.iIri RDFS.rdfsClass) ∧
      I.holds (.equivalentClasses ann [c,d]) ∧ Outside e (fun y => icext i y z ↔ icext i y w) := by
  have pair : I.holds (.equivalentClasses ann [c,d]) ↔ ∀ x, I.expr c x ↔ I.expr d x := by
    constructor
    · exact fun eq => eq c (by simp) d (by simp)
    · intro eq a ha b hb x
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact Iff.rfl
      · exact eq x
      · exact (eq x).symm
      · exact Iff.rfl
  rw [h.relations.equivalentClass,forall_iff e,pair]
  simp only [left.extension inj h,right.extension inj h]

/-- A structural operand set must have two distinct elements here.
Table 5.9 on a repeated RDF resource instead forces emptiness. -/
theorem disjoint_iff (distinct : Structural.classId c ≠ Structural.classId d) :
    i.iext (i.iIri owlDisjointWith) z w ↔
      icext i z (i.iIri RDFS.rdfsClass) ∧ icext i w (i.iIri RDFS.rdfsClass) ∧
      I.holds (.disjointClasses ann [c,d]) ∧
      Outside e (fun y => icext i y z → icext i y w → False) := by
  have pair : I.holds (.disjointClasses ann [c,d]) ↔ ∀ x, I.expr c x → I.expr d x → False := by
    constructor
    · exact fun apart x a b => apart c (by simp) d (by simp) distinct x ⟨a,b⟩
    · intro apart a ha b hb ne x both
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact ne rfl
      · exact apart x both.1 both.2
      · exact apart x both.2 both.1
      · exact ne rfl
  rw [h.relations.disjointWith,forall_iff e,pair]
  simp only [left.extension inj h,right.extension inj h]

end Aligned

#print axioms forall_iff
#print axioms Aligned.classAssertion_iff
#print axioms Aligned.subclass_iff
#print axioms Aligned.equivalent_iff
#print axioms Aligned.disjoint_iff
end L4Factoidal.OWL.Correspondence
