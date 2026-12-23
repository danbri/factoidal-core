/-
OWL 2 Direct Semantics (2012), Tables 2–3.
OWL 2 RDF-Based Semantics (2012), §§4.1–4.2, Table 5.7.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Use a common datatype map to discharge the value and facet
agreements in the interpretation construction.
-/
import L4Factoidal.OWL.CorrespondenceReduct

namespace L4Factoidal.OWL.Correspondence
open L4Factoidal.RDF Struct RdfBased RL

variable {V : Type} {D : DS.DatatypeMap V} {i : RDF.Interp}
    {v : Spec2004.Vocabulary} {l : Spec2004.Assignment i}
    {params : Parameters i} {embed : V → i.idom} {multiple : Bool}
    (S : DirectReference.Source D) (r : Spec2004.Reading)
    (xml : DS.XmlLiteral.Laws S.xmlSyntax (S.excluded r) D)
    (sem : Rdf2004.Interpretation (DirectReference.spec S r xml) multiple v l params embed)
    (voc : DS.Vocabulary D) (anon : String → i.idom)

local notation "J" => reduct S r xml sem voc anon

theorem reduct_literal {w : WfLiteral} {a : V} (read : D.value w = some a) :
    ((J).literal w).val = embed a := by
  rw [(J).literal_of_value read]
  exact value_eq S r xml sem (D.value_mem read)

/-- Shared typed literal.
Says: with the same expanded lexical form and datatype, and a value
in the Direct vocabulary, the RDF 2004 assignment agrees exactly.
Does not say: an unrecognised datatype or ill-typed term has to
denote the arbitrary default of the Direct interpretation. -/
theorem reduct_typed {w : WfLiteral} {t : Spec2004.Typed}
    (seen : v.typed t) (legal : voc.literals w)
    (same : DS.literalTerm w = (t.datatype,t.text)) :
    ((J).literal w).val = l.typed t := by
  obtain ⟨a,read⟩ := legal
  rw [reduct_literal S r xml sem voc anon read]
  have dir := D.value_direction (l := w) (by rw [read]; simp)
  simp only [DS.DatatypeMap.value,dir,ite_true,same] at read
  have mapped := (DirectReference.entry S r xml (u := t.datatype)).mpr
    ⟨D.space_name (D.lexical_mem read),rfl⟩
  refine (sem.rdf.valid t seen a ⟨_,⟨sem.rdf.expanded _ _ mapped,_,mapped,rfl⟩,?_⟩).symm
  rw [DirectReference.lexical S r xml mapped]
  exact read

/-- Atomic facet correspondence.
Says: Direct facet membership agrees with IF2V on a legal pair. The
coherence of facets covers any other IRI for the same resource.
Does not say: Table 5.7 ranges only over the written facet edges. -/
theorem reduct_facet {u f : WfIri} {w : WfLiteral} {a : V}
    (read : D.value w = some a) (ok : D.facetSpace u f a) (y : LiteralDomain i) :
    (J).facet u f w y ↔ params.facets.IF2V (i.iIri u) (i.iIri f) ((J).literal w).val y.val := by
  have mapped := (DirectReference.mapped S r xml).mpr ⟨D.facet_name ok,rfl⟩
  have legal := (sem.values.space _ _ mapped f _).mpr ⟨a,ok,rfl⟩
  rw [reduct_literal S r xml sem voc anon read,params.facets.denotation legal,
    sem.values.restrictions _ _ mapped f a ok]
  constructor
  · rintro ⟨b,x,other,mem,eq,hit⟩
    obtain rfl := Option.some.inj (read.symm.trans other)
    exact ⟨x,⟨mem,hit⟩,(value_eq S r xml sem mem).symm.trans (congrArg Subtype.val eq)⟩
  · rintro ⟨x,⟨mem,hit⟩,eq⟩
    exact ⟨a,x,read,mem,Subtype.ext ((value_eq S r xml sem mem).trans eq),hit⟩

#print axioms reduct_literal
#print axioms reduct_typed
#print axioms reduct_facet
end L4Factoidal.OWL.Correspondence
