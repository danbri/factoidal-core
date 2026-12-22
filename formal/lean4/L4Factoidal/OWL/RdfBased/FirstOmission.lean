/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.1–4.5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

An interpretation need not contain any nonempty RDF lists. Reassign
only rdf:first to the bottom object property. Every occurrence of
SeqIs in the normative conditions guards an implication. The change
can remove readings but cannot introduce one. A graph that omits
this name retains the very same witnesses for all its blank nodes.

This argument concerns the normative semantics. It does not apply
with the additional hypothesis of sequence comprehension (§8.1).
-/
import L4Factoidal.OWL.RdfBased.RenameModel

namespace L4Factoidal.OWL.RdfBased.FirstOmission
open L4Factoidal.RDF Spec2004 RL Rename

variable {A : Type} {D : Rdf2004.Specification A} {multiple : Bool} {v : Vocabulary}
    {i : RDF.Interp} {l : Assignment i} {p : Parameters i} {embed : A → i.idom}
    {g h : Graph2004}

/-- Definition 4.1 permits extensions. Check the extra names as well
as the required ones. -/
structure Available (D : Rdf2004.Specification A) : Prop where
  datatype : D.data.entry rdfFirst = none
  facet : ∀ u d, D.map u = some d → ∀ x, ¬ d.facet rdfFirst x

/-- The conditions hold automatically if the datatype names are
exactly those of Table 3.3, for any admissible meanings. -/
theorem standard (only : ∀ u d, D.map u = some d → u ∈ VocabularyTables.datatypeNames) :
    Available D where
  datatype := by
    apply (D.entries _).mpr
    cases eq : D.map rdfFirst with
    | none => rfl
    | some d =>
      exact (show rdfFirst ∉ VocabularyTables.datatypeNames by decide +kernel) (only _ d eq) |>.elim
  facet := by
    intro u d entry x active
    have name := only u d entry
    obtain ⟨e,he,agree⟩ := D.standard u name
    rw [entry] at he
    cases he
    have mem := D.ref.facets u name rdfFirst x ((agree.2.2.1 _ _).mp active)
    exact (show rdfFirst ∉ VocabularyTables.facetNames by decide +kernel) mem

def change : Change := ⟨id,true⟩

theorem fixed {u : WfIri} (ne : u ≠ rdfFirst) : target change u = u := by
  simp [target,change,ne]

theorem stable (p : Parameters i) : Stable p change := by
  intro h
  contradiction

theorem model (base : Rdf2004.Interpretation D multiple v l p embed)
    (free : Available D) :
    Rdf2004.Interpretation D multiple (vocab D v) (assign l change) (params (stable p)) embed := by
  refine interpretation base ?_ (stable p) ?_
  · intro u d entry
    apply fixed
    rintro rfl
    rw [free.datatype] at entry
    contradiction
  · intro u d entry w x active
    apply fixed
    rintro rfl
    exact free.facet _ _ entry x active

/-- Retain both plain literals and typed literals in the given map.
Unmapped typed literals would need a separate vocabulary argument. -/
def Mapped (D : Rdf2004.Specification A) (g : Graph2004) : Prop :=
  ∀ t, g.vocabulary.typed t → ∃ d, D.data.entry t.datatype = some d

theorem preserve (base : Rdf2004.Interpretation D multiple v l p embed)
    (sat : Spec2004.Satisfies v l g) (absent : ¬ g.vocabulary.iri rdfFirst)
    (mapped : Mapped D g) : Spec2004.Satisfies (vocab D v) (assign l change) g := by
  obtain ⟨covers,a,holds⟩ := sat
  refine ⟨?_,a,?_⟩
  · obtain ⟨iri,plain,typed⟩ := Vocabulary.covers_iff.mp covers
    exact Vocabulary.covers_iff.mpr ⟨fun u m => base.syntaxValid.1 _ (iri u m),
      plain,fun t m => ⟨typed t m,mapped t m⟩⟩
  · rintro ⟨s,q,o⟩ mem
    have eq := fixed (u := q) (fun h => absent ⟨_,mem,.inr (.inl h)⟩)
    have subj : denotSubject (rename i change) a s = denotSubject i a s := by
      cases s with
      | iri u => exact congrArg i.iIri (fixed (fun h => absent ⟨_,mem,.inl (congrArg Subject.iri h)⟩))
      | bnode => rfl
    have obj : (assign l change).object a o = l.object a o := by
      cases o with
      | iri u => exact congrArg i.iIri (fixed (fun h => absent ⟨_,mem,.inr (.inr (congrArg Object.iri h))⟩))
      | bnode | plain | typed => rfl
    change TypeOf i (i.iIri (target change q)) RDFS.rdfProperty ∧
      i.iext (i.iIri (target change q)) (denotSubject (rename i change) a s) ((assign l change).object a o)
    rw [eq,subj,obj]
    exact holds _ mem

/-- Joint obligation for a consistency test and a positive entailment
test on the very same graph, with one choice of semantics. -/
def JointExpectations (D : Rdf2004.Specification A) (multiple : Bool) (g h : Graph2004) : Prop :=
  Rdf2004.Consistent D multiple (· = g) ∧ Rdf2004.Entails D multiple (· = g) (· = h)

/-- The two expected truth values cannot both hold at this same
datatype map and tuple setting. No assumption about the existence
of a model of the external datatype meanings is needed. -/
theorem incompatible (free : Available D) (absent : ¬ g.vocabulary.iri rdfFirst)
    (mapped : Mapped D g) (required : ∃ t, h t ∧ t.p = rdfFirst) :
    ¬ (Rdf2004.Consistent D multiple (· = g) ∧
       Rdf2004.Entails D multiple (· = g) (· = h)) := by
  rintro ⟨consistent,entails⟩
  obtain ⟨v,i,l,p,embed,base,sat⟩ := Rdf2004.consistent_singleton.mp consistent
  have sat' := preserve base sat absent mapped
  obtain ⟨_,a,holds⟩ := entails _ _ _ _ _ (model base free) (by rintro _ rfl; exact sat') _ rfl
  obtain ⟨⟨s,q,o⟩,mem,eq⟩ := required
  change q = rdfFirst at eq
  subst q
  exact base.tables.vocabulary.properties.bottomObjectProperty.2 _ _ (holds _ mem).2

#print axioms standard
#print axioms model
#print axioms preserve
#print axioms incompatible
end L4Factoidal.OWL.RdfBased.FirstOmission
