/-
OWL 2 Direct Semantics (2012), §§2.2.1 and 2.2.3, Tables 1 and 4.
OWL 2 RDF-Based Semantics (2012), Tables 5.4, 5.6 and 5.8.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Compare the universal and existential operands of one intersection.
The two restriction nodes and the two role denotations may coincide.
-/
import L4Factoidal.OWL.CorrespondenceObjects
import L4Factoidal.OWL.RdfBased.IntersectionRestrictions

namespace L4Factoidal.OWL.Correspondence.Tests
open L4Factoidal.RDF Struct RdfBased RL RdfBased.RestrictionTables
open RdfBased.IntersectionRestrictions (Pair)

section
variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {i : RDF.Interp} {e : Obj → i.idom}
    {params : Parameters i} {z s left right p q : i.idom} {a b : WfIri}
    {r t : ObjPropExpr}
    (pair : Pair i z s [left,right] left right p q (i.iIri a) (i.iIri b))
    (universal : Role I i e r p) (existential : Role I i e t q)
    (agreeA : ∀ x, I.cls a x ↔ icext i (e x) (i.iIri a))
    (agreeB : ∀ x, I.cls b x ↔ icext i (e x) (i.iIri b))

include pair universal existential agreeA agreeB

/-- Composition.
Says: a two-position RDF list aligns with the intersection of the
corresponding Direct universal and existential restrictions.
Does not say: one role must be a subproperty of the other. -/
theorem paired :
    Aligned I i e params none (.intersection [.allValuesFrom r (.cls a),.someValuesFrom t (.cls b)]) z := by
  refine Aligned.inter [(.allValuesFrom r (.cls a),left),(.someValuesFrom t (.cls b),right)]
    pair.meet pair.seq ?_
  intro operand mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact .allValues pair.onU universal pair.allU (.named a agreeA)
  · obtain rfl := List.mem_singleton.mp tail
    exact .someValues pair.onV existential pair.someV (.named b agreeB)

/-- Operand sets.
Says: reversing the structural intersection and repeating one operand
leaves its correspondence with the very same RDF sequence intact.
Does not say: the sequence itself is unordered. -/
theorem paired_reordered :
    Aligned I i e params none (.intersection [.someValuesFrom t (.cls b),
      .allValuesFrom r (.cls a),.someValuesFrom t (.cls b)]) z := by
  refine .structural ?_ (paired pair universal existential agreeA agreeB)
  apply (Structural.classId_eq_iff ..).mpr
  refine ⟨rfl,congrArg (Structural.image Structural.classId) ?_⟩
  funext x
  apply propext
  change x ∈ [_,_] ↔ x ∈ [_,_,_]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  exact ⟨fun h => h.elim (fun u => .inr (.inl u)) Or.inl,
    fun h => h.elim Or.inr id⟩

variable (inj : ∀ x y, e x = e y → x = y) (tables : SemanticTables i params)
include inj tables

/-- Membership.
Says: both readings test the same intersection at an embedded object.
Does not say: every RDF resource belongs to the image of the embedding. -/
theorem paired_extension (x : Obj) :
    I.expr (.intersection [.allValuesFrom r (.cls a),.someValuesFrom t (.cls b)]) x ↔
      icext i (e x) z :=
  (paired pair universal existential agreeA agreeB).extension inj tables x

/-- Disjoint fillers.
Says: an instance with disjoint fillers has an existential successor
that the universal role cannot reach from that same instance.
Does not say: the roles have no common edges elsewhere. -/
theorem separating_edge {x : Obj}
    (member : I.expr (.intersection [.allValuesFrom r (.cls a),.someValuesFrom t (.cls b)]) x)
    (apart : i.iext (i.iIri owlDisjointWith) (i.iIri a) (i.iIri b)) :
    ∃ y, I.op t x y ∧ ¬ I.op r x y := by
  have hit := (paired_extension pair universal existential agreeA agreeB inj tables x).mp member
  obtain ⟨w,edge,miss⟩ := (IntersectionRestrictions.separate tables pair hit apart).1
  obtain ⟨y,hy,rfl⟩ := (existential x w).mp edge
  exact ⟨y,hy,fun h => miss ((universal x _).mpr ⟨y,h,rfl⟩)⟩
end

/-- Necessity of successor closure.
Says: even an injective embedding with agreement on every pair of source
objects can miss a target successor and change the exact count of one.
Does not say: this two-element relation is a full OWL interpretation. -/
theorem extra_successor :
    ∃ (e : Unit → Bool) (P : Unit → Unit → Prop) (Q : Bool → Bool → Prop),
      (∀ x y, e x = e y → x = y) ∧
      (∀ x y, P x y ↔ Q (e x) (e y)) ∧
      (∃ z, Q (e ()) z ∧ ¬ ∃ y, e y = z) ∧
      ¬ Image e (P ()) (Q (e ())) ∧
      Bound.exactly.holds 1 (P ()) ∧ ¬ Bound.exactly.holds 1 (Q (e ())) := by
  refine ⟨fun _ => false,fun _ _ => True,fun _ _ => True,
    fun _ _ _ => Subsingleton.elim _ _,fun _ _ => Iff.rfl,⟨true,trivial,?_⟩,?_,?_,?_⟩
  · rintro ⟨_,eq⟩
    contradiction
  · intro image
    obtain ⟨_,_,eq⟩ := (image true).mp trivial
    contradiction
  · refine ⟨(minimum_one (fun _ : Unit => True)).mpr ⟨(),trivial⟩,?_⟩
    rintro ⟨f,inj,_⟩
    exact (by decide : (0 : Fin 2) ≠ 1) (inj 0 1 (Subsingleton.elim _ _))
  · intro one
    exact one.2 ⟨fun j => decide (j.val = 1),by decide,fun _ => trivial⟩

#print axioms paired
#print axioms paired_reordered
#print axioms paired_extension
#print axioms separating_edge
#print axioms extra_successor
end L4Factoidal.OWL.Correspondence.Tests
