/-
A model existence criterion for OWL 2 RDF-Based Semantics §§4–5.
No condition is added to Definition 4.2. For graphs omitting rdf:first
we prove that it suffices to look for models in a restricted form.
The universe can be infinite and the extension of each datatype is
determined by its given value space.
-/
import L4Factoidal.OWL.RdfBased.Model.Basis
import L4Factoidal.OWL.RdfBased.Model.CarrierGraphs
import L4Factoidal.OWL.RdfBased.FirstOmission

namespace L4Factoidal.OWL.RdfBased.Model.Basis
open L4Factoidal.RDF Spec2004 RL

variable {A : Type} {D : Rdf2004.Specification A} {multiple : Bool} {P : Plain → Prop}
    {i : RDF.Interp} {p : Parameters i} {e : A → i.idom} {v : Vocabulary}
    {l : Assignment i} {gs : Collection}

/-- Change the interpretation and extract just the obligations on its
resource relations. This uses the same datatype map and tuple option. -/
theorem normalise (base : Rdf2004.Interpretation D multiple v l p e)
    (free : FirstOmission.Available D) (plain : ∀ a, P a → v.plain a) :
    ∃ b : Basis D P (Rename.rename i FirstOmission.change) e, b.Laws multiple := by
  have h := Carrier.extract (FirstOmission.model base free) plain
  exact ⟨of_carrier h,laws_of_carrier h base.tables.vocabulary.properties.bottomObjectProperty.2⟩

/-- The empty collection requires no terms. In particular there is
no need to postulate any denotations of unmapped typed literals. -/
theorem empty_iff (free : FirstOmission.Available D) :
    Rdf2004.Consistent D multiple (fun _ => False) ↔
      ∃ (i : RDF.Interp) (e : A → i.idom) (b : Basis D (fun _ => False) i e),
        b.Laws multiple := by
  constructor
  · rintro ⟨v,i,l,p,e,model,_⟩
    exact ⟨_,_,normalise model free (fun _ h => h.elim)⟩
  · rintro ⟨i,e,b,laws⟩
    exact Carrier.empty_iff.mpr ⟨_,_,_,carrier b laws⟩

/-- A common embedding is required across all the graphs. Each graph
can have its own blank-node assignment. The left-to-right proof does
not inspect a finite presentation of the input. -/
theorem consistent_iff (free : FirstOmission.Available D)
    (avoids : ∀ g, gs g → ¬ g.vocabulary.iri rdfFirst)
    (readable : ∀ g, gs g → Carrier.Readable D g) :
    Rdf2004.Consistent D multiple gs ↔
      ∃ (P : Plain → Prop) (i : RDF.Interp) (e : A → i.idom) (b : Basis D P i e),
        b.Laws multiple ∧ ∀ g, gs g → Spec2004.Satisfies (scope D P) (assignment D e) g := by
  constructor
  · rintro ⟨v,i,l,p,e,base,sat⟩
    obtain ⟨b,laws⟩ := normalise base free (P := v.plain) (fun _ h => h)
    refine ⟨_,_,_,b,laws,?_⟩
    intro g hg
    have mapped : FirstOmission.Mapped D g := by
      intro t ht
      obtain ⟨d,_,entry,_⟩ := readable g hg t ht
      exact ⟨d,entry⟩
    have sat' := FirstOmission.preserve base (sat g hg) (avoids g hg) mapped
    exact (Carrier.satisfies_iff (FirstOmission.model base free)
      (readable g hg) sat'.1).mp sat'
  · rintro ⟨_,_,_,b,laws,sat⟩
    exact ⟨_,_,_,_,_,(carrier b laws).complete,sat⟩

#print axioms normalise
#print axioms empty_iff
#print axioms consistent_iff
end L4Factoidal.OWL.RdfBased.Model.Basis
