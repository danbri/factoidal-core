/-
Transport of OWL 2 RDF-Based datatype and facet meanings.
Mapped entries and active facet names remain fixed. The proof works
for arbitrary datatype value spaces and nonempty facet spaces.
-/
import L4Factoidal.OWL.RdfBased.Rename

namespace L4Factoidal.OWL.RdfBased.Rename
open L4Factoidal.RDF Spec2004

variable {A : Type} {D : Rdf2004.Specification A} {multiple : Bool} {v : Vocabulary}
    {i : RDF.Interp} {l : Assignment i} {p : Parameters i} {embed : A → i.idom}
    {f : Change}

theorem ifs (ok : Stable p f) (same : f.dropFirst = false) (d q y : i.idom) :
    (params ok).facets.IFS d q y ↔ p.facets.IFS d q y := by
  constructor
  · rintro ⟨u,eq,space⟩
    change i.iIri (target f u) = q at eq
    rw [space.2] at eq
    exact ⟨u,eq,space.1⟩
  · rintro ⟨u,eq,space⟩
    refine ⟨u,?_,⟨space,ok same d u y space⟩⟩
    change i.iIri (target f u) = q
    rw [ok same d u y space,eq]

theorem if2v (ok : Stable p f) (same : f.dropFirst = false) (d q y x : i.idom) :
    (params ok).facets.IF2V d q y x ↔ p.facets.IF2V d q y x := by
  constructor
  · rintro ⟨u,eq,space,mem⟩
    change i.iIri (target f u) = q at eq
    rw [space.2] at eq
    exact ⟨u,eq,space.1,mem⟩
  · rintro ⟨u,eq,space,mem⟩
    refine ⟨u,?_,⟨space,ok same d u y space⟩,mem⟩
    change i.iIri (target f u) = q
    rw [ok same d u y space,eq]

theorem facets (h : FacetTable i p.facets) (bottom : EmptyBottom i) (ok : Stable p f) :
    FacetTable (rename i f) (params ok).facets := by
  intro z d s nodes read onType restrictions q y props links
  have old := seq f bottom s nodes read
  cases same : f.dropFirst with
  | false =>
    obtain ⟨valid,ext⟩ := h z d s nodes old onType restrictions q y props links
    refine ⟨fun j => ⟨(valid j).1,(valid j).2.1,(ifs ok same _ _ _).mpr (valid j).2.2⟩,?_⟩
    intro x
    simp only [if2v ok same]
    exact ext x
  | true =>
    cases nodes with
    | nil =>
      exact ⟨fun j => j.elim0,fun x => (h.empty onType restrictions old x).trans
        (and_iff_left (fun j => j.elim0)).symm⟩
    | cons x xs =>
      obtain ⟨_,first,_⟩ := read
      change i.iext (i.iIri (if f.dropFirst then RL.owlBottomObjectProperty else RL.rdfFirst)) s x at first
      rw [same] at first
      exact (bottom s x first).elim

theorem fixedEntry (fix : Fixes D f) (u : WfIri) (d : DatatypeMaps.Datatype A)
    (entry : D.map u = some d) : target f u = u := by
  obtain ⟨_,hit,_⟩ := D.meaning u d entry
  exact fix u _ hit

theorem values (h : Rdf2004.Interpretation D multiple v l p embed)
    (fix : Fixes D f) (ok : Stable p f) (fac : FixesFacets D f) :
    DatatypeMaps.RealisesValues D.ref D.map (vocab D v).iri (rename i f) (params ok) embed where
  covers := h.values.covers
  facetsInVocabulary u d entry w x active :=
    h.syntaxValid.1 w (h.values.facetsInVocabulary u d entry w x active)
  faithful := h.values.faithful
  values := by
    intro u d entry y
    have eq : (rename i f).iIri u = i.iIri u := congrArg i.iIri (fixedEntry fix u d entry)
    rw [eq]
    exact h.values.values u d entry y
  numbers := h.values.numbers
  space := by
    intro u d entry w y
    have eq : (rename i f).iIri u = i.iIri u := congrArg i.iIri (fixedEntry fix u d entry)
    rw [eq]
    change p.facets.space (i.iIri u) w y ∧ target f w = w ↔ _
    rw [h.values.space u d entry w y]
    constructor
    · exact And.left
    · rintro ⟨x,active,eq⟩
      exact ⟨⟨x,active,eq⟩,fac u d entry w x active⟩
  restrictions := by
    intro u d entry w x active y
    have eq : (rename i f).iIri u = i.iIri u := congrArg i.iIri (fixedEntry fix u d entry)
    rw [eq]
    exact h.values.restrictions u d entry w x active y

#print axioms facets
#print axioms values
end L4Factoidal.OWL.RdfBased.Rename
