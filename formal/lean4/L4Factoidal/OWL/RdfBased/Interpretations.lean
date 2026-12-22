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
these relations. This interface applies to graphs faithfully encoded
on the shared carrier. Rdf2004 gives the language with separate plain
and typed literal terms. -/
structure Background (D V : Type) where
  includesVocabulary : V → Prop
  interprets : D → V → (i : RDF.Interp) → Parameters i → Prop
  /-- RDF Semantics (2004), §§1.4–1.5. Every name in a true graph
  belongs to the interpretation's vocabulary. Totalising the term
  maps supplies no semantic values for names outside it. -/
  covers : D → V → GraphDen → Prop

abbrev Graphs := GraphDen → Prop

namespace Background
variable {D V : Type} (b : Background D V) (d : D)

/-- Definition 4.2 for one fixed choice of the optional extension. -/
def Interpretation (multiple : Bool) (v : V) (i : RDF.Interp) (p : Parameters i) : Prop :=
  b.includesVocabulary v ∧ b.interprets d v i p ∧ p.tuples.isSome = multiple ∧ SemanticTables i p

def TrueGraph (v : V) (i : RDF.Interp) (g : GraphDen) : Prop :=
  b.covers d v g ∧ g.Satisfies i

/-- Definition 4.3. -/
def Satisfies (multiple : Bool) (v : V) (i : RDF.Interp) (p : Parameters i) (g : GraphDen) : Prop :=
  b.Interpretation d multiple v i p ∧ b.TrueGraph d v i g

/-- Definition 4.4 requires an interpretation even for the empty collection. -/
def Consistent (multiple : Bool) (gs : Graphs) : Prop :=
  ∃ v i p, b.Interpretation d multiple v i p ∧ ∀ g, gs g → b.TrueGraph d v i g

/-- Definition 4.5 quantifies over all eligible vocabularies. The
interpretation, vocabulary and datatype map are fixed across both sides. -/
def Entails (multiple : Bool) (gs hs : Graphs) : Prop :=
  ∀ v i p, b.Interpretation d multiple v i p →
    (∀ g, gs g → b.TrueGraph d v i g) → ∀ h, hs h → b.TrueGraph d v i h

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

/-- Retain exactly the reducts admitting a vocabulary for the premise. -/
def reduct (multiple : Bool) (g : GraphDen) (i : RDF.Interp) (p : Parameters i) : Prop :=
  ∃ v, b.includesVocabulary v ∧ b.interprets d v i p ∧ p.tuples.isSome = multiple ∧
    b.covers d v g

/-- The vocabulary obligation is universal over the original models.
Existence of *some* larger vocabulary for a reduct is insufficient. -/
def CoversGoal (multiple : Bool) (g h : GraphDen) : Prop :=
  ∀ v i p, b.Satisfies d multiple v i p g → b.covers d v h

theorem entails_singletons (g h : GraphDen) :
    b.Entails d multiple (· = g) (· = h) ↔
      b.CoversGoal d multiple g h ∧
      GraphDen.EntailsUnder (UnderTables (b.reduct d multiple g)) g h := by
  constructor
  · intro ent
    constructor
    · rintro v i p ⟨model,sat⟩
      exact (ent v i p model (by simpa using sat) h rfl).1
    · rintro i ⟨p,⟨v,scope,base,mode,names⟩,tables⟩ premise
      have sat : b.TrueGraph d v i g := ⟨names,premise⟩
      exact (ent v i p ⟨scope,base,mode,tables⟩ (by simpa using sat) h rfl).2
  · rintro ⟨names,ent⟩ v i p model premise _ rfl
    obtain ⟨scope,base,mode,tables⟩ := model
    have sat := premise g rfl
    exact ⟨names v i p ⟨⟨scope,base,mode,tables⟩,sat⟩,
      ent i ⟨p,⟨v,scope,base,mode,sat.1⟩,tables⟩ sat.2⟩

#print axioms consistent_singleton
#print axioms entails_trans
#print axioms entails_preserves_consistency
#print axioms entails_singletons
end Background
end L4Factoidal.OWL.RdfBased
