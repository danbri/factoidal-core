/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.2–4.5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A collection is a set of graphs, each itself a set of triples. In a
single interpretation each graph has its own existential blank-node
assignment. There is no order on the collection and no implicit union
that could identify blank nodes of separate graphs.
-/
import L4Factoidal.OWL.RdfBased.SemanticTables

namespace L4Factoidal.OWL.RdfBased
open L4Factoidal.RDF

/-- Parameterise the RDF definitions imported by §4.2. The type D
ranges over the selected OWL 2 datatype maps, V over vocabularies.
The supplier specifies vocabulary inclusion (§3), D-interpretations
with facets (§4.1), and how their numerical values and facet spaces
determine the parameters of §5. No RDF reader or rule engine enters
these relations. Use RDF graphs in the language of the Recommendation. -/
structure Background (D V : Type) where
  includesVocabulary : V → Prop
  interprets : D → V → (i : RDF.Interp) → Parameters i → Prop

abbrev Graphs := GraphDen → Prop

namespace Background
variable {D V : Type} (b : Background D V) (d : D)

/-- Definition 4.2 for one fixed choice of the optional extension. -/
def Interpretation (multiple : Bool) (v : V) (i : RDF.Interp) (p : Parameters i) : Prop :=
  b.includesVocabulary v ∧ b.interprets d v i p ∧ p.tuples.isSome = multiple ∧ SemanticTables i p

/-- Definition 4.3. -/
def Satisfies (multiple : Bool) (v : V) (i : RDF.Interp) (p : Parameters i) (g : GraphDen) : Prop :=
  b.Interpretation d multiple v i p ∧ g.Satisfies i

/-- Definition 4.4 requires an interpretation even for the empty collection. -/
def Consistent (multiple : Bool) (gs : Graphs) : Prop :=
  ∃ v i p, b.Interpretation d multiple v i p ∧ ∀ g, gs g → GraphDen.Satisfies i g

/-- Definition 4.5 quantifies over all eligible vocabularies. The
interpretation, vocabulary and datatype map are fixed across both sides. -/
def Entails (multiple : Bool) (gs hs : Graphs) : Prop :=
  ∀ v i p, b.Interpretation d multiple v i p →
    (∀ g, gs g → GraphDen.Satisfies i g) → ∀ h, hs h → GraphDen.Satisfies i h

variable {multiple : Bool} {gs hs ks : Graphs}

theorem consistent_singleton (g : GraphDen) :
    b.Consistent d multiple (· = g) ↔ ∃ v i p, b.Satisfies d multiple v i p g := by
  simp [Consistent,Satisfies]

theorem entails_trans (left : b.Entails d multiple gs hs) (right : b.Entails d multiple hs ks) :
    b.Entails d multiple gs ks :=
  fun v i p model sat => right v i p model (left v i p model sat)

theorem entails_preserves_consistency (ent : b.Entails d multiple gs hs)
    (sat : b.Consistent d multiple gs) : b.Consistent d multiple hs := by
  obtain ⟨v,i,p,model,all⟩ := sat
  exact ⟨v,i,p,model,ent v i p model all⟩

/-- Forget the vocabulary only after checking eligibility and fixing D. -/
def reduct (multiple : Bool) (i : RDF.Interp) (p : Parameters i) : Prop :=
  ∃ v, b.includesVocabulary v ∧ b.interprets d v i p ∧ p.tuples.isSome = multiple

theorem entails_singletons (g h : GraphDen) :
    b.Entails d multiple (· = g) (· = h) ↔
      GraphDen.EntailsUnder (UnderTables (b.reduct d multiple)) g h := by
  constructor
  · rintro ent i ⟨p,⟨v,scope,base,mode⟩,tables⟩ premise
    exact ent v i p ⟨scope,base,mode,tables⟩ (by simpa using premise) h rfl
  · rintro ent v i p ⟨scope,base,mode,tables⟩ premise _ rfl
    exact ent i ⟨p,⟨v,scope,base,mode⟩,tables⟩ (premise g rfl)

#print axioms consistent_singleton
#print axioms entails_trans
#print axioms entails_preserves_consistency
#print axioms entails_singletons
end Background
end L4Factoidal.OWL.RdfBased
