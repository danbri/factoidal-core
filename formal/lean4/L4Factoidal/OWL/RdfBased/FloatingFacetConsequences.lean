/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.1–4.2 and Table 5.7.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/
OWL 2 Structural Specification (2012), §§4.1–4.2.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

The bounds of a floating datatype use that format's value space.
Every real value is outside it. Table 5.7 as printed tests every
property, including the universal object property, at each position
of a restriction list. The argument uses no lexical forms.
-/
import L4Factoidal.OWL.RdfBased.FacetConsequences
import L4Factoidal.OWL.RdfBased.DirectMap
import L4Factoidal.OWL.RdfBased.Rdf2004

namespace L4Factoidal.OWL.RdfBased
open L4Factoidal.RDF VocabularyTables DatatypeMaps

variable {i : RDF.Interp} {p : Parameters i} {A : Type} {embed : A → i.idom}

/-- A mapped value excluded from every facet of one datatype stays
excluded in IR. Coverage makes the embedding faithful on constraining
values even when they lie outside the restricted datatype. -/
theorem DatatypeMaps.RealisesValues.excluded_facet
    {ref : Reference A} {m : Map A} {iri : WfIri → Prop}
    (rv : RealisesValues ref m iri i p embed)
    {t w : WfIri} {d c : Datatype A} {x : A}
    (entry : m t = some d) (source : m w = some c) (hx : c.value x)
    (outside : ∀ g, ¬ d.facet g x) :
    ∀ g, ¬ p.facets.space (i.iIri t) g (embed x) := by
  intro g hs
  obtain ⟨y,hy,eq⟩ := (rv.space _ _ entry _ _).mp hs
  obtain ⟨u,k,hk,val⟩ := rv.covers _ _ entry _ _ hy
  exact outside g (rv.faithful _ _ _ _ _ _ hk source val hx eq ▸ hy)

namespace FloatingFacetConsequences
open DS.Floating DS.Numeric
variable {N : DS.DatatypeMap A} {e : Format → Value → A} {r : RealValue → A}

/-- No real, even zero, is a constraining value in either format. -/
theorem outside (laws : DS.Floating.Agrees N e r) (f : Format) (x : RealValue) (g : WfIri) :
    ¬ (DirectMap.meaning N f.iri).facet g (r x) := by
  change ¬ N.facetSpace f.iri g (r x)
  rw [(laws.agreement _ (laws.name f) ⟨f,format_iri f⟩).2.2.1]
  rintro ⟨_,_,_,_,h,eq⟩
  exact laws.separate h x eq

/-- A concrete map admits the floating zero at every bound and has a
real zero, while excluding that real zero at all floating facets. -/
theorem zeros (T : DS.Strings.Tags) (f : Format) :
    let N := DS.Floating.witness T
    let z := real (RealValue.ofRat 0)
    (DirectMap.meaning N realIRI).value z ∧
      (∀ g, Struct.DL.DatatypeVocabulary.Bound g.val →
        (DirectMap.meaning N f.iri).facet g (encode f (.finite 0))) ∧
      ∀ g, ¬ (DirectMap.meaning N f.iri).facet g z :=
  ⟨(DS.Floating.agrees T).real.mem (space_real _),
    fun _ hg => (DS.Floating.agrees T).facet_space (space_zero f) hg,
    outside (DS.Floating.agrees T) f _⟩

/-- Nonempty restrictions on xsd:float and xsd:double are impossible
under these two standard entries, for either tuple setting. -/
theorem no_nonempty {D : Rdf2004.Specification A} {multiple : Bool}
    {v : Spec2004.Vocabulary} {l : Spec2004.Assignment i}
    (laws : DS.Floating.Agrees N e r) (sem : Rdf2004.Interpretation D multiple v l p embed)
    (f : Format) (meaning : D.ref.meaning f.iri = DirectMap.meaning N f.iri)
    (real : D.ref.meaning realIRI = DirectMap.meaning N realIRI)
    {z s u : i.idom} {us : List i.idom}
    (base : i.iext (i.iIri owlOnDatatype) z (i.iIri f.iri))
    (decl : i.iext (i.iIri owlWithRestrictions) z s)
    (seq : SeqIs i s (u :: us)) : False := by
  obtain ⟨d,hd,ag⟩ := D.standard f.iri (by cases f <;> decide +kernel)
  obtain ⟨c,hc,ar⟩ := D.standard realIRI (by decide +kernel)
  rw [meaning] at ag
  rw [real] at ar
  have hz := (ar.1 _).mpr (laws.real.mem (space_real (RealValue.ofRat 0)))
  apply sem.tables.no_missing_value base decl seq
  apply sem.values.excluded_facet hd hc hz
  exact fun g h => outside laws f _ g ((ag.2.2.1 g _).mp h)

#print axioms DatatypeMaps.RealisesValues.excluded_facet
#print axioms outside
#print axioms zeros
#print axioms no_nonempty
end FloatingFacetConsequences
end L4Factoidal.OWL.RdfBased
