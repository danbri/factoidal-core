/-
Soundness of the restricted assignment search at the joint datatype
map. The underlying model and all of its table proofs are independent
of this particular strategy for assigning graph names.
-/
import L4Factoidal.OWL.RdfBased.RestrictionModelCheck
import L4Factoidal.OWL.RdfBased.Model.Expanded.LinkedExistence
import L4Factoidal.OWL.RdfBased.AliasJoint

namespace L4Factoidal.OWL.RdfBased.RestrictionModelCheck
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck Model.Expanded
open JointDatatypes (rdf)

theorem sound {M : Family} (lit : WfLiteral → U M) (a : BnodeAssignment (U M)) :
    GraphDen.HoldsAll (Linked.interp lit) a (.ofList facts) := by
  have h := Linked.vocabulary lit false
  have r := Linked.relations lit
  have top := h.properties.topObjectProperty
  have cls := h.classes.thing.1
  have full := h.classes.thing.2
  have eq := (r.equivalentClass _ _).mpr ⟨cls,cls,fun _ => Iff.rfl⟩
  intro t ht
  simp only [GraphDen.mem_ofList,facts,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cls
  · exact cls
  · exact full _
  · exact full _
  · exact full _
  · exact (h.classes.objectProperty.2 _).mpr top.1
  · exact full _
  · exact full _
  · exact full _
  · exact (Linked.link lit (Model.Expanded.cls 4) (prop 13)).mpr ⟨rfl,rfl⟩
  · exact eq
  · exact eq
  · exact eq
  · exact eq
  · exact (r.subClassOf _ _).mpr ⟨cls,cls,fun _ h => h⟩
  · exact (r.subPropertyOf _ _).mpr ⟨top.1,top.1,fun _ _ h => h⟩
  · exact top.2 _ _

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
    {r : Reading} {multiple : Bool} {xs : List Triple}

theorem consistent_valid (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (ok : check xs = true) :
    Rdf2004.Consistent (rdf o iri tag r) multiple (· = graph2004 xs hx) := by
  obtain ⟨p,base⟩ := Linked.interpretation o pair iri tag r accept
    (fun _ => Model.Expanded.nil) (fun _ => False) (fun _ h => h.elim) multiple
  exact AliasReduction.of_assignment (plan := plan xs) base
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) hx well (absent ok)
    (holds (sound _ _) ok)

theorem consistent (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (ok : check xs = true) :
    Rdf2004.Consistent (rdf o AliasJoint.admitted tag r) multiple (· = graph2004 xs hx) :=
  consistent_valid pair AliasJoint.vocabulary hx
    (AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
      (fun _ h => .inr h) hx (names ok)) ok

#print axioms sound
#print axioms consistent_valid
#print axioms consistent
end L4Factoidal.OWL.RdfBased.RestrictionModelCheck
