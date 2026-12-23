/-
OWL 2 RDF-Based Semantics, second edition, Definitions 4.1–4.4,
Tables 5.3–5.6, 5.8 and 5.13.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Transport conflicts to every graph of the forward mapping fragment.
The map is fixed throughout the interpretation. In particular a range
constraint cannot choose a second embedding of the lexical value.
-/
import L4Factoidal.OWL.RdfBased.ForwardConsequences
import L4Factoidal.OWL.RdfBased.JointRange

namespace L4Factoidal.OWL.RdfBased.Forward
open L4Factoidal.RDF Spec2004 Mapping.ForwardData JointDatatypes VocabularyTables

/-- Sufficient conditions on a set of structural axioms. Equality of
lexical strings is neither assumed nor used as data value identity. -/
inductive Conflict (o : Options) (d : Document) : Prop where
  | functional {q x s t u w} : Has d (.functional q) → Link d q x s → Link d q x t →
      (direct o).lexical s.datatype s.text = some u →
      (direct o).lexical t.datatype t.text = some w → u ≠ w → Conflict o d
  | range {q x a t u} : Has d (.range q a) → Link d q x t → a ∈ datatypeNames →
      (direct o).lexical t.datatype t.text = some u →
      ¬ (direct o).space a u → Conflict o d
  | excluded {q x c t} : Link d q x t → Has d (.valueSub q c t) →
      Has d (.outside x c) → Conflict o d
  | fillers {q x c a b} : Has d (.member x c) → Has d (.someData c q a) →
      Has d (.allData c q b) → a ∈ datatypeNames → b ∈ datatypeNames →
      (∀ u, (direct o).space a u → (direct o).space b u → False) → Conflict o d

variable {o : Options} {iri : WfIri → Prop} {tag : String → Prop} {r : Reading}
  {multiple : Bool} {v : Vocabulary} {i : RDF.Interp} {l : Assignment i}
  {p : Parameters i} {e : Domain o → i.idom}
  {d : Document} {g : Graph2004}
  (sem : Rdf2004.Interpretation (rdf o iri tag r) multiple v l p e)

section
include sem

/-- Datatype transfer.
Says: The covered literal denotes its embedded lexical value.
Does not say: Every literal is recognised. -/
theorem typed_value {t : Typed} {x : Domain o} (covered : v.typed t)
    (hit : (direct o).lexical t.datatype t.text = some x) : l.typed t = e x := by
  have name := (direct o).space_name ((direct o).lexical_mem hit)
  let S := source o iri tag
  have en : S.data.entry t.datatype = some (S.code t.datatype) := S.entry.mpr ⟨name,rfl⟩
  exact sem.rdf.valid t covered x
    ⟨_,sem.rdf.denotes en,(S.lexical name t.text).trans hit⟩

/-- Faithfulness.
Says: Equal images of mapped values recover equal data values.
Does not say: The embedding must be injective elsewhere. -/
theorem same_value {a b : WfIri} {x y : Domain o}
    (u : (direct o).space a x) (w : (direct o).space b y) (eq : e x = e y) : x = y := by
  have ea := (entry o iri tag r (t := a) (d := DirectMap.meaning (direct o) a)).mpr
    ⟨(standard o a).mp ((direct o).space_name u),rfl⟩
  have eb := (entry o iri tag r (t := b) (d := DirectMap.meaning (direct o) b)).mpr
    ⟨(standard o b).mp ((direct o).space_name w),rfl⟩
  exact sem.values.faithful _ _ _ _ _ _ ea eb u w eq

/-- Membership.
Says: A member of a mapped datatype comes from its value space.
Does not say: Every member has a lexical form. -/
theorem in_space {a : WfIri} {y : i.idom} (name : a ∈ datatypeNames)
    (mem : icext i y (i.iIri a)) : ∃ x, (direct o).space a x ∧ e x = y := by
  have ea := (entry o iri tag r (t := a) (d := DirectMap.meaning (direct o) a)).mpr ⟨name,rfl⟩
  exact (sem.values.values _ _ ea _).mp mem

/-- Refutation.
Says: No one interpretation realises the conflicting rows.
Does not say: The search detects every possible contradiction. -/
theorem impossible (clash : Conflict o d) (h : Realises d v l) : False := by
  cases clash with
  | functional func left right lx ly distinct =>
    obtain ⟨cs,ct,eq⟩ := functional sem h func left right
    rw [typed_value sem cs lx,typed_value sem ct ly] at eq
    exact distinct (same_value sem ((direct o).lexical_mem lx) ((direct o).lexical_mem ly) eq)
  | range rng val name lex out =>
    obtain ⟨ct,mem⟩ := range sem h rng val
    obtain ⟨u,hu,eq⟩ := in_space sem name mem
    have same := same_value sem hu ((direct o).lexical_mem lex) (eq.trans (typed_value sem ct lex))
    exact out (same ▸ hu)
  | excluded val sub neg => exact excluded sem h val sub neg
  | fillers mem ex un ha hb apart =>
    obtain ⟨_,ma,mb⟩ := common sem h mem ex un
    obtain ⟨u,hu,eu⟩ := in_space sem ha ma
    obtain ⟨w,hw,ew⟩ := in_space sem hb mb
    have same := same_value sem hu hw (eu.trans ew.symm)
    exact apart w (same ▸ hu) hw
end

/-- Refutation.
Says: Every Table 1 output for the conflicting document is inconsistent.
Does not say: A translation exists for every document. -/
theorem Conflict.inconsistent (clash : Conflict o d) (m : Maps d g) :
    ¬ Rdf2004.Consistent (rdf o iri tag r) multiple (· = g) := by
  rintro ⟨_,_,_,_,_,model,sat⟩
  exact impossible model clash (realise m (sat g rfl))

#print axioms typed_value
#print axioms same_value
#print axioms in_space
#print axioms impossible
#print axioms Conflict.inconsistent
end L4Factoidal.OWL.RdfBased.Forward
