/-
Soundness of an empty property assignment at the joint datatype
map. The underlying model and all of its table proofs are independent
of this particular strategy for assigning graph names.
-/
import L4Factoidal.OWL.RdfBased.EmptyRoleModelCheck
import L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRoleExistence
import L4Factoidal.OWL.RdfBased.AliasJoint

namespace L4Factoidal.OWL.RdfBased.EmptyRoleModelCheck
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck Model.Expanded
open JointDatatypes (rdf)

theorem sound {M : Family} (lit : WfLiteral → U M) (a : BnodeAssignment (U M)) :
    GraphDen.HoldsAll (EmptyRole.interp .value lit) a (.ofList facts) := by
  have h := EmptyRole.vocabulary .value lit false
  have r := EmptyRole.relations .value lit
  have p := EmptyRole.properties .value lit
  have empty := h.properties.bottomObjectProperty
  have cls := h.classes.nothing.1
  have full := h.classes.thing.2
  intro t ht
  simp only [GraphDen.mem_ofList,facts,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cls
  · exact cls
  · exact full _
  · exact full _
  · exact full _
  · exact (h.classes.objectProperty.2 _).mpr empty.1
  · exact full _
  · exact full _
  · exact full _
  · exact (EmptyRole.link .value (Model.Expanded.cls 5) (prop 24)).mpr ⟨rfl,rfl⟩
  · exact (EmptyRole.link .value (Model.Expanded.cls 5) (prop 24)).mpr ⟨rfl,rfl⟩
  · exact (r.equivalentClass _ _).mpr ⟨cls,cls,fun _ => Iff.rfl⟩
  · exact (p.functional _).mpr ⟨empty.1,fun _ _ _ e _ => (empty.2 _ _ e).elim⟩
  · exact (p.inverseFunctional _).mpr ⟨empty.1,fun _ _ _ e _ => (empty.2 _ _ e).elim⟩
  · exact (r.domain _ _).mpr ⟨empty.1,cls,fun _ _ e => (empty.2 _ _ e).elim⟩
  · exact (r.range _ _).mpr ⟨empty.1,cls,fun _ _ e => (empty.2 _ _ e).elim⟩
  · exact (r.equivalentProperty _ _).mpr ⟨empty.1,empty.1,fun _ _ => Iff.rfl⟩

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
    {r : Reading} {multiple : Bool} {xs : List Triple}

theorem consistent_valid (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (ok : check xs = true) :
    Rdf2004.Consistent (rdf o iri tag r) multiple (· = graph2004 xs hx) := by
  obtain ⟨p,base⟩ := EmptyRole.interpretation .value o pair iri tag r accept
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
end L4Factoidal.OWL.RdfBased.EmptyRoleModelCheck
