/-
Soundness of the collection assignment check for resource graphs.
Use the complete interpretation with its original rdf:first relation.
Its facet space is the image of the specified datatype facets.
-/
import L4Factoidal.OWL.RdfBased.ClassListModel
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListCarrier
import L4Factoidal.OWL.RdfBased.AliasJoint

namespace L4Factoidal.OWL.RdfBased.ClassListCheck
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck Model.Expanded
open JointDatatypes (rdf)

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
    {r : Reading} {multiple : Bool} {xs : List Triple}

private theorem stable {A : Type} {D : Rdf2004.Specification A} {P : Plain → Prop}
    {i : RDF.Interp} {e : A → i.idom} (b : Model.Basis D P i e) {f : Rename.Change}
    (fac : Rename.FixesFacets D f) : Rename.Stable (b.parameters multiple) f := by
  intro _ _ u _ active
  obtain ⟨w,k,hw,_,v,hv,_⟩ := active
  exact fac w k hw u v hv

theorem consistent_valid (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (ok : check xs = true) :
    Rdf2004.Consistent (rdf o iri tag r) multiple (· = graph2004 xs hx) := by
  let b := ClassList.basis o pair iri tag r accept (fun _ => Model.Expanded.nil)
    (fun _ => False) (fun _ h => h.elim)
  have base := ClassList.interpretation _ b multiple
  obtain ⟨fix,fac⟩ := AliasReduction.protected_names (D := rdf o iri tag r)
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) (plan xs).change
  have model := Rename.interpretation base fix (stable b fac) fac
  refine Rdf2004.consistent_singleton.mpr ⟨_,_,_,_,_,model,?_⟩
  apply (model.rdf.toRdfs.toRdf.satisfies_project
    (compatible_resource hx (Rename.assign _ (plan xs).change))).mpr
  refine ⟨AliasSearch.covered _ _ hx well,?_⟩
  rw [project_resource]
  exact ⟨_,holds (sound _ _) ok⟩

theorem consistent (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (ok : check xs = true) :
    Rdf2004.Consistent (rdf o AliasJoint.admitted tag r) multiple (· = graph2004 xs hx) :=
  consistent_valid pair AliasJoint.vocabulary hx
    (AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
      (fun _ h => .inr h) hx (names ok)) ok

#print axioms stable
#print axioms consistent_valid
#print axioms consistent
end L4Factoidal.OWL.RdfBased.ClassListCheck
