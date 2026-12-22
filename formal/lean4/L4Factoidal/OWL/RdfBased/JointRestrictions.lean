/-
OWL 2 RDF-Based Semantics, Tables 5.3 and 5.7 as printed.
For any fixed map a nonempty restriction on a mapped datatype
would require every active element to be one of its facet arguments.
The joint construction has datatype entities outside the union of
value spaces. This extra disjointness is a choice of the construction.
-/
import L4Factoidal.OWL.RdfBased.JointDatatypes
import L4Factoidal.OWL.RdfBased.FacetConsequences

namespace L4Factoidal.OWL.RdfBased
open L4Factoidal.RDF Spec2004 RL VocabularyTables

variable {A : Type} {D : Rdf2004.Specification A} {i : RDF.Interp} {p : Parameters i}
  {e : A → i.idom} {multiple : Bool} {v : Vocabulary} {l : Assignment i}
  {z s u : i.idom} {us : List i.idom} {t : WfIri}

/-- Every active carrier element is forced into the facet space. This
includes the datatype entities themselves, as well as all mapped
values, whether or not a lexical form denotes them. -/
theorem Rdf2004.Interpretation.all_arguments
    (sem : Rdf2004.Interpretation D multiple v l p e)
    {d : DatatypeMaps.Datatype A} (entry : D.map t = some d)
    (base : i.iext (i.iIri owlOnDatatype) z (i.iIri t))
    (decl : i.iext (i.iIri owlWithRestrictions) z s) (seq : SeqIs i s (u :: us))
    {x : A} (active : D.data.Active v x) : ∃ f, d.facet f x := by
  obtain ⟨f,_,hit⟩ := (sem.tables.top_as_facet base decl seq (e x)).2.2
  obtain ⟨b,hb,eq⟩ := (sem.values.space t d entry f _).mp hit
  obtain ⟨w,k,hk,mem⟩ := sem.values.covers _ _ entry _ _ hb
  obtain ⟨a,ha,val,_⟩ := D.meaning w k hk
  have eb := sem.rdf.faithful b x (.inr ⟨w,a,ha,.inr ((val b).mpr mem)⟩) active eq
  exact ⟨f,eb ▸ hb⟩

namespace JointDatatypes
open Assembly DS

variable (o : Options) (iri : WfIri → Prop) (tag : String → Prop) (r : Reading)

/-- The summand reserved for datatype entities contributes no values,
even for composite or nonlexical datatypes. -/
theorem outside (a b : WfIri) :
    ¬ (direct o).space a (Input.code o.xml b) := by
  change ¬ (DatatypeMap.empty WfIri).space a b
  exact id

theorem no_nonempty {embed : Domain o → i.idom}
    (sem : Rdf2004.Interpretation (rdf o iri tag r) multiple v l p embed)
    (standardName : t ∈ VocabularyTables.datatypeNames)
    (base : i.iext (i.iIri owlOnDatatype) z (i.iIri t))
    (decl : i.iext (i.iIri owlWithRestrictions) z s) (seq : SeqIs i s (u :: us)) : False := by
  have named := (standard o t).mpr standardName
  have mapped := (entry o iri tag r (t := t) (d := DirectMap.meaning (direct o) t)).mpr
    ⟨standardName,rfl⟩
  have active : (rdf o iri tag r).data.Active v (Input.code o.xml t) :=
    .inr ⟨t,_,(source o iri tag).entry.mpr ⟨named,rfl⟩,.inl rfl⟩
  obtain ⟨f,hf⟩ := sem.all_arguments mapped base decl seq active
  obtain ⟨a,ha⟩ := (coverage o).arguments t f (Input.code o.xml t) hf
  exact outside o a t ha

/-- A sequence, if it exists, is empty. This does not require the
graph to use a canonical collection spelling or a unique list reading. -/
theorem only_empty {embed : Domain o → i.idom}
    (sem : Rdf2004.Interpretation (rdf o iri tag r) multiple v l p embed)
    (standardName : t ∈ VocabularyTables.datatypeNames)
    (base : i.iext (i.iIri owlOnDatatype) z (i.iIri t))
    (decl : i.iext (i.iIri owlWithRestrictions) z s) (seq : SeqIs i s us) : us = [] := by
  cases us with
  | nil => rfl
  | cons a as => exact (no_nonempty o iri tag r sem standardName base decl seq).elim

#print axioms Rdf2004.Interpretation.all_arguments
#print axioms outside
#print axioms no_nonempty
#print axioms only_empty
end JointDatatypes
end L4Factoidal.OWL.RdfBased
