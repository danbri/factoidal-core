/-
RDF Semantics (2004) §§3–5 and OWL 2 RDF-Based Semantics §4.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Changing the denotations of other names leaves a datatype basis
intact. The property extensions stay fixed on resources. In particular
a property IRI with a new denotation may now select different edges.
-/
import L4Factoidal.OWL.RdfBased.Model.Basis

namespace L4Factoidal.OWL.RdfBased.Model.Basis
open L4Factoidal.RDF Spec2004 L4Factoidal.RDFS

variable {A : Type} {D : Rdf2004.Specification A} {P : Plain → Prop}
    {i : RDF.Interp} {e : A → i.idom} (ρ : WfIri → i.idom)
    (same : ∀ {u}, rdfVocabulary u ∨ rdfsVocabulary u → ρ u = i.iIri u)

include same

private theorem axioms_over {G : GraphDen}
    (over : ∀ {t}, t ∈ G → IriTripleOver (fun u => rdfVocabulary u ∨ rdfsVocabulary u) t)
    (h : GraphDen.Satisfies i G) : GraphDen.Satisfies ({ i with iIri := ρ } : RDF.Interp) G := by
  obtain ⟨a,holds⟩ := h
  refine ⟨a,?_⟩
  intro t mem
  obtain ⟨s,p,b,rfl,hs,hp,hb⟩ := over mem
  change i.iext (ρ p) (ρ s) (ρ b)
  rw [same hs,same hp,same hb]
  exact holds _ mem

/-- Transport at the chosen datatype map.
Says: Preserving the RDF and RDFS vocabularies, datatype names and
admitted facet names is sufficient for the original embedding to give
another basis. This includes every container membership property.
Does not say: the OWL tables or a particular graph remain true. -/
theorem reassign (b : Basis D P i e)
    (data : ∀ u d, D.map u = some d → ρ u = i.iIri u)
    (facet : ∀ u d, D.map u = some d → ∀ f x, d.facet f x → ρ f = i.iIri f) :
    Basis D P ({ i with iIri := ρ } : RDF.Interp) e := by
  have typeEq : ρ rdfType = i.iIri rdfType := same (.inl (.inl (by decide +kernel)))
  have rdfName {u d} (hd : D.data.entry u = some d) : ρ u = i.iIri u := by
    cases h : D.map u with
    | some k => exact data _ _ h
    | none => rw [(D.entries u).mpr h] at hd; contradiction
  have typed (x : i.idom) {u : WfIri} (hu : rdfVocabulary u ∨ rdfsVocabulary u) :
      TypeOf ({ i with iIri := ρ } : RDF.Interp) x u ↔ TypeOf i x u := by
    change i.iext (ρ rdfType) x (ρ u) ↔ _
    rw [typeEq,same hu]
    exact Iff.rfl
  refine ⟨⟨b.names,b.rdfNames,b.schemaNames,b.expanded,b.plainSyntax,?_,?_,
    axioms_over ρ same ?_ b.axioms,axioms_over ρ same rdfsAxioms_over b.schemaAxioms,
    ?_,b.faithful,fun _ _ h => (rdfName h).trans (b.named _ _ h),?_⟩,?_,⟨?_,?_⟩,
    b.covers,b.facetNames⟩
  · exact fun a h => (typed _ (.inr (by unfold rdfsVocabulary; decide +kernel))).mpr (b.plain a h)
  · exact fun q x y h => (typed _ (.inl (.inl (by decide +kernel)))).mpr (b.properties q x y h)
  · intro t mem
    obtain ⟨s,p,o,eq,hs,hp,ho⟩ := rdfAxioms_over mem
    exact ⟨s,p,o,eq,.inl hs,.inl hp,.inl ho⟩
  · intro x hx
    change i.iext (ρ rdfsSubPropertyOf) x (ρ rdfsMember)
    rw [same (.inr (by unfold rdfsVocabulary; decide +kernel)),same (.inr (by unfold rdfsVocabulary; decide +kernel))]
    exact b.member x ((typed _ (.inr (by unfold rdfsVocabulary; decide +kernel))).mp hx)
  · intro u d hd
    change TypeOf ({ i with iIri := ρ } : RDF.Interp) (ρ u) rdfsDatatype
    rw [rdfName hd]
    exact (typed _ (.inr (by unfold rdfsVocabulary; decide +kernel))).mpr (b.datatype u d hd)
  · intro u d hu y
    change i.iext (ρ rdfType) y (ρ u) ↔ _
    rw [typeEq,data u d hu]
    exact b.values _ _ hu y
  · intro u d w k hu hw eq
    exact b.compatible.space u d w k hu hw ((data u d hu).symm.trans (eq.trans (data w k hw)))
  · intro u d w k hu hw eq f v g x hf hg fg
    exact b.compatible.restrictions u d w k hu hw
      ((data u d hu).symm.trans (eq.trans (data w k hw))) f v g x hf hg
      ((facet u d hu f v hf).symm.trans (fg.trans (facet w k hw g x hg)))

#print axioms reassign
end L4Factoidal.OWL.RdfBased.Model.Basis
