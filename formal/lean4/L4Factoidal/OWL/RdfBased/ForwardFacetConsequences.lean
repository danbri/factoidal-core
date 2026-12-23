/-
OWL 2 Mapping to RDF Graphs (2012) §2.1, Table 1.
OWL 2 RDF-Based Semantics (2012), Tables 5.3 and 5.7.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#Semantic_Conditions_for_Datatype_Restrictions

Keep the graph mapping, the consequence of the printed IP guard,
and the choice of datatype map separate. These consequences apply
even to a restriction on a class with no instances.
-/
import L4Factoidal.OWL.RdfBased.ForwardListConsequences
import L4Factoidal.OWL.RdfBased.JointRestrictions

namespace L4Factoidal.OWL.RdfBased.ForwardFacets
open L4Factoidal.RDF Spec2004 Mapping.ForwardLists VocabularyTables
open Mapping.ForwardData (Document)
open JointDatatypes

variable {v : Vocabulary} {i : RDF.Interp} {l : Assignment i} {p : Parameters i}
  {d : Document} {g : Graph2004} {q : Bool} {c a t : WfIri} {fs : List (WfIri × Typed)}
  {multiple : Bool}

/-- Sequence extraction.
Says: The datatype and list edges refer to the same resource. There
is a nonempty reading of the generated head whenever a facet occurs.
Does not say: all readings of the head have the same length. -/
theorem sequence (sat : ForwardLists.Realises d v l)
    (hit : Has d (.facets q c a t fs)) (ne : fs ≠ []) :
    ∃ z s u us, i.iext (i.iIri owlOnDatatype) z (i.iIri t) ∧
      i.iext (i.iIri owlWithRestrictions) z s ∧ SeqIs i s (u :: us) ∧
      (u :: us).length = fs.length := by
  obtain ⟨f,rows⟩ := sat
  obtain ⟨n,holds⟩ := rows _ hit
  have ok : ForwardLists.Meets l f v (datatypeRestriction n t fs) :=
    fun u hu => holds u (.inr (.inr hu))
  obtain ⟨ys,seq,len⟩ := Mapping.FacetSequence.realise
    (cell := facetCells n) (fs := fs) (l := l) (f := f) (v := v)
    (fun u hu => ok u (.inr (.inr (.inr hu))))
  cases ys with
  | nil => exact (ne (List.length_eq_zero_iff.mp len.symm)).elim
  | cons u us => exact ⟨f (n 1),_,u,us,(ok _ (.inr (.inl rfl))).2.2,
      (ok _ (.inr (.inr (.inl rfl)))).2.2,seq,len⟩

/-- Necessary condition for any datatype map with the printed IP guard.
Says: Every active element is an argument of some facet of the base.
Does not say: the property chosen by the guard occurs in the source. -/
theorem all_arguments {A : Type} {D : Rdf2004.Specification A} {e : A → i.idom}
    (sem : Rdf2004.Interpretation D multiple v l p e)
    (sat : ForwardLists.Realises d v l) (hit : Has d (.facets q c a t fs)) (ne : fs ≠ [])
    {dt : DatatypeMaps.Datatype A} (entry : D.map t = some dt)
    {x : A} (active : D.data.Active v x) : ∃ f, dt.facet f x := by
  obtain ⟨_,_,_,_,base,decl,seq,_⟩ := sequence sat hit ne
  exact sem.all_arguments entry base decl seq active

/-- Specialisation to the joint map.
Says: A nonempty restriction on a standard datatype precludes a model
for every translation under this map and the printed Table 5.7.
Does not say: the bounds conflict or Direct Semantics rejects them. -/
theorem inconsistent (o : Options) (iri : WfIri → Prop) (tag : String → Prop)
    (r : Reading) (multiple : Bool) (m : Maps d g)
    (hit : Has d (.facets q c a t fs)) (ne : fs ≠ []) (named : t ∈ datatypeNames) :
    ¬ Rdf2004.Consistent (rdf o iri tag r) multiple (· = g) := by
  rintro ⟨_,_,_,_,_,sem,sat⟩
  obtain ⟨_,_,_,_,base,decl,seq,_⟩ := sequence (ForwardLists.realise m (sat g rfl)) hit ne
  exact no_nonempty o iri tag r sem named base decl seq

#print axioms sequence
#print axioms all_arguments
#print axioms inconsistent
end L4Factoidal.OWL.RdfBased.ForwardFacets
