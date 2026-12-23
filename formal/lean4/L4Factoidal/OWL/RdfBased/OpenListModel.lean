/-
Consistency and non-entailment using an interpretation with collection
edges and no nonempty sequence readings. A non-entailment proof must
refute all assignments of the conclusion's blank nodes.
-/
import L4Factoidal.OWL.RdfBased.OpenListCheck
import L4Factoidal.OWL.RdfBased.OpenListCounter
import L4Factoidal.OWL.RdfBased.BasisAssignment
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpenListCarrier
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpenListExistence
import L4Factoidal.OWL.RdfBased.AliasJoint

namespace L4Factoidal.OWL.RdfBased.OpenListCheck
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck Model.Expanded
open JointDatatypes (rdf)

theorem sound {M : Family} (lit : WfLiteral → U M) (a : BnodeAssignment (U M)) :
    GraphDen.HoldsAll (OpenList.interp lit) a (.ofList facts) := by
  have h := (OpenList.vocabulary lit false).classes
  have full := h.thing.2
  intro t ht
  simp only [GraphDen.mem_ofList,facts,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (h.cls.2 _).mpr h.thing.1
  · exact full _
  · exact full _
  · exact full _
  · exact full _
  · exact full _
  · exact full _
  · exact full _
  · exact full _

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
    {r : Reading} {multiple : Bool} {xs ys : List Triple}

theorem satisfies_valid (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (ok : check xs = true) :
    ∃ v l p e, Rdf2004.Satisfies (i := Rename.rename (OpenList.interp
      (M := family o pair) (fun _ => Model.Expanded.nil)) plan.change)
      (rdf o iri tag r) multiple v l p e (graph2004 xs hx) := by
  let b := OpenList.basis o pair iri tag r accept (fun _ => Model.Expanded.nil)
    (fun _ => False) (fun _ h => h.elim)
  have base := OpenList.interpretation _ b multiple
  obtain ⟨_,sat⟩ := BasisAssignment.witness b plan base
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) hx well
    (holds (sound _ _) ok)
  exact ⟨_,_,_,_,sat⟩

theorem consistent (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (ok : check xs = true) :
    Rdf2004.Consistent (rdf o AliasJoint.admitted tag r) multiple (· = graph2004 xs hx) := by
  obtain ⟨_,_,_,_,sat⟩ := satisfies_valid (multiple := multiple) pair AliasJoint.vocabulary hx
    (AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
      (fun _ h => .inr h) hx (names ok)) ok
  exact Rdf2004.consistent_singleton.mpr ⟨_,_,_,_,_,sat⟩

theorem nonentailment (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true)
    (ok : check xs = true) (refuted : OpenListCounter.check ys = true) :
    ¬ Rdf2004.Entails (rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  obtain ⟨_,_,_,_,model,sat⟩ := satisfies_valid (multiple := multiple) pair AliasJoint.vocabulary hx
    (AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
      (fun _ h => .inr h) hx (names ok)) ok
  intro ent
  have result := ent _ _ _ _ _ model (by rintro _ rfl; exact sat) _ rfl
  have sol := ((model.rdf.toRdfs.toRdf.satisfies_project
    (compatible_resource hy _)).mp result).2
  rw [project_resource] at sol
  exact OpenListCounter.refutes _ plan refuted sol

#print axioms sound
#print axioms satisfies_valid
#print axioms consistent
#print axioms nonentailment
end L4Factoidal.OWL.RdfBased.OpenListCheck
