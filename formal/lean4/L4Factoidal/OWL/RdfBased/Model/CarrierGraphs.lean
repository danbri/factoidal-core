/-
Transport satisfaction on sets of graphs in OWL 2 RDF-Based
Semantics (2012), Definitions 4.3–4.5. A typed literal must have a
well-defined value at a mapped name. The shared vocabulary still
matters for entailment, even if no literal occurs in the conclusion.
-/
import L4Factoidal.OWL.RdfBased.Model.Completion

namespace L4Factoidal.OWL.RdfBased.Model.Carrier
open L4Factoidal.RDF Spec2004

variable {A : Type} {D : Rdf2004.Specification A}
    {i : RDF.Interp} {p : Parameters i} {e : A → i.idom} {multiple : Bool}
    {v : Vocabulary} {l : Assignment i} {g : Graph2004} {gs hs : Collection}

/-- A graph can use arbitrary plain literals. No typed term in the
graph needs a decision about an unmapped or ill-typed lexical form. -/
def Readable (D : Rdf2004.Specification A) (g : Graph2004) : Prop :=
  ∀ t, g.vocabulary.typed t → ∃ d x,
    D.data.entry t.datatype = some d ∧ D.data.lexical d t.text = some x

/-- Agreement at a fixed blank assignment is stronger than agreement
on satisfiability. All occurrences of a blank node keep one witness. -/
theorem holds_iff (model : Rdf2004.Interpretation D multiple v l p e)
    (readable : Readable D g) (covers : v.Covers g)
    (a : BnodeAssignment i.idom) (t : Statement) (hit : g t) :
    Holds l a t ↔ Holds (assignment D e) a t := by
  have eq : l.object a t.o = (assignment D e).object a t.o := by
    obtain ⟨s,q,o⟩ := t
    have obj := (covers _ hit).2.2
    cases o with
    | iri | bnode => rfl
    | plain x => exact model.rdf.plainValue x obj
    | typed y =>
      obtain ⟨d,x,entry,read⟩ := readable y ⟨_,hit,rfl⟩
      exact (model.rdf.valid y obj x ⟨d,model.rdf.denotes entry,read⟩).trans
        (typed (t := y) entry read).symm
  unfold Holds
  rw [eq]

theorem satisfies_iff (model : Rdf2004.Interpretation D multiple v l p e)
    (readable : Readable D g) (covers : v.Covers g) :
    Spec2004.Satisfies v l g ↔
      Spec2004.Satisfies (scope D v.plain) (assignment D e) g := by
  obtain ⟨iris,plain,_⟩ := Vocabulary.covers_iff.mp covers
  have covers' : (scope D v.plain).Covers g := Vocabulary.covers_iff.mpr
    ⟨fun u hu => model.syntaxValid.1 u (iris u hu),plain,readable⟩
  rw [Spec2004.Satisfies,Spec2004.Satisfies,and_iff_right covers,and_iff_right covers']
  exact exists_congr fun a => forall_congr' fun t =>
    forall_congr' fun hit => holds_iff model readable covers a t hit

theorem consistent_iff (ok : ∀ g, gs g → Readable D g) :
    Rdf2004.Consistent D multiple gs ↔
      ∃ (P : Plain → Prop) (i : RDF.Interp) (p : Parameters i) (e : A → i.idom),
        Carrier D P multiple i p e ∧
        ∀ g, gs g → Spec2004.Satisfies (scope D P) (assignment D e) g := by
  constructor
  · rintro ⟨v,i,l,p,e,model,sat⟩
    refine ⟨v.plain,i,p,e,extract model (fun _ h => h),?_⟩
    intro g hg
    exact (satisfies_iff model (ok g hg) (sat g hg).1).mp (sat g hg)
  · rintro ⟨P,i,p,e,h,sat⟩
    exact ⟨_,_,_,_,_,h.complete,sat⟩

/-- Vocabulary guard for the reverse implication. A conclusion IRI
may be forced by the Recommendations even if absent from the premise.
A fresh, unconstrained name would invalidate this reduction. -/
def Covered (D : Rdf2004.Specification A) (gs hs : Collection) : Prop :=
  ∀ v : Vocabulary, Names.required v.iri →
    (∀ u, rdfVocabulary u ∨ rdfsVocabulary u → v.iri u) →
    (∀ u d, D.data.entry u = some d → v.iri u) →
    D.data.LiteralCoverage D.reading v →
    (∀ g, gs g → v.Covers g) → ∀ h, hs h → v.Covers h

theorem entails_iff (src : ∀ g, gs g → Readable D g) (dst : ∀ h, hs h → Readable D h)
    (scopeOk : Covered D gs hs) :
    Rdf2004.Entails D multiple gs hs ↔
      ∀ P (i : RDF.Interp) (p : Parameters i) (e : A → i.idom),
        Carrier D P multiple i p e →
        (∀ g, gs g → Spec2004.Satisfies (scope D P) (assignment D e) g) →
        ∀ h, hs h → Spec2004.Satisfies (scope D P) (assignment D e) h := by
  constructor
  · exact fun ent _ _ _ _ frame => ent _ _ _ _ _ frame.complete
  · intro ent v i l p e model sat h hh
    have covered := scopeOk v model.names
      (fun u hu => hu.elim (model.rdf.names u) (model.rdf.schemaNames u))
      model.rdf.expanded model.coverage (fun g hg => (sat g hg).1) h hh
    apply (satisfies_iff model (dst h hh) covered).mpr
    apply ent v.plain i p e (extract model (fun _ m => m)) _ h hh
    exact fun g hg => (satisfies_iff model (src g hg) (sat g hg).1).mp (sat g hg)

#print axioms holds_iff
#print axioms satisfies_iff
#print axioms consistent_iff
#print axioms entails_iff
end L4Factoidal.OWL.RdfBased.Model.Carrier
