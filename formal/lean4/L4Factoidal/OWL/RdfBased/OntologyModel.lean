/-
OWL 2 RDF-Based Semantics §§4–5 (2012).
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A consistency certificate for a single resource graph of ontology
links and declarations. The witness interprets every name directly.
No alias search or assumption about an imported ontology is needed.
-/
import L4Factoidal.OWL.RdfBased.OntologyModelCheck
import L4Factoidal.OWL.RdfBased.Model.Expanded.OntologyExistence
import L4Factoidal.OWL.RdfBased.AliasJoint

namespace L4Factoidal.OWL.RdfBased.OntologyModelCheck
open L4Factoidal.RDF Spec2004 SharedRestrictionCheck Model.Expanded
open JointDatatypes (rdf)

variable {xs : List Triple}

private theorem link {M : Family} (lit : WfLiteral → U M) {p : WfIri} (hp : p ∈ links)
    (x y : U M) : (Ontology.interp lit).iext ((Ontology.interp lit).iIri p) x y := by
  have top := (Ontology.vocabulary lit false).properties.topObjectProperty.2 x y
  simp only [links,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> exact top

/-- The same assignment works for every triple, including all uses of
a blank node in subject and object positions. -/
theorem sound {M : Family} (lit : WfLiteral → U M) (a : BnodeAssignment (U M))
    (ok : check xs = true) : GraphDen.HoldsAll (Ontology.interp lit) a (.ofList xs) := by
  intro t ht
  unfold TripleHolds
  rcases accepted ok t ht with prop | ⟨pred,obj⟩
  · exact link lit prop _ _
  · rw [pred,obj]
    exact Ontology.ontology lit _

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
    {r : Reading} {multiple : Bool}

theorem consistent_valid (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (ok : check xs = true) :
    Rdf2004.Consistent (rdf o iri tag r) multiple (· = graph2004 xs hx) := by
  obtain ⟨p,base⟩ := Ontology.interpretation o pair iri tag r accept
    (fun _ => Model.Expanded.nil) (fun _ => False) (fun _ h => h.elim) multiple
  refine Rdf2004.consistent_singleton.mpr ⟨_,_,_,p,_,base,?_⟩
  apply (base.rdf.toRdfs.toRdf.satisfies_project (compatible_resource hx _)).mpr
  constructor
  · apply Vocabulary.covers_iff.mpr
    refine ⟨well.1,?_,?_⟩
    · rintro l ⟨⟨s,q,b⟩,⟨proj,mem⟩,rfl⟩
      have res := List.all_eq_true.mp hx _ mem
      obtain ⟨_,_ | _⟩ := l <;> contradiction
    · rintro _ ⟨⟨s,q,b⟩,⟨proj,mem⟩,rfl⟩
      have res := List.all_eq_true.mp hx _ mem
      contradiction
  · rw [project_resource]
    exact ⟨fun _ => Model.Expanded.nil,sound _ _ ok⟩

theorem consistent (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (ok : check xs = true) :
    Rdf2004.Consistent (rdf o AliasJoint.admitted tag r) multiple (· = graph2004 xs hx) :=
  consistent_valid pair AliasJoint.vocabulary hx
    (AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
      (fun _ h => .inr h) hx (names ok)) ok

#print axioms sound
#print axioms consistent_valid
#print axioms consistent
end L4Factoidal.OWL.RdfBased.OntologyModelCheck
