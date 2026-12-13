/-
Atomic Direct Semantics over sets of RDF triples, with a common blank-node
scope. RDF 1.1 Concepts §3, OWL 2 Mapping to RDF Graphs Tables 7, 13 and 16,
OWL 2 Direct Semantics §1, Tables 4, 5, 6 and 10, and §2.5.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

The logical reading below has the scope of AtomicDirect, including its
relaxations for object restrictions. Declarations and annotations have
no logical effect. Admission is a separate requirement on every definite
answer. A satisfiable set of logical clauses alone cannot certify that an
arbitrary input is a supported OWL ontology.
-/
import L4Factoidal.RDF.GraphDenotation
import L4Factoidal.OWL.AtomicModel

namespace L4Factoidal.OWL.AtomicGraph

open L4Factoidal.RDF AtomicDirect

/-- Each restriction uses the same node for the two supporting triples.
In an admitted input each of the two properties has a unique value. -/
inductive Logical (g : GraphDen) : Axiom → Prop where
  | equivalent {l r : WfIri} {a b : AtomicClass}
      (edge : ⟨.iri l, equivalentClass, .iri r⟩ ∈ g)
      (left : MapsClass l a) (right : MapsClass r b) : Logical g (.equivalent a b)
  | subClass {l r : WfIri} {a b : AtomicClass}
      (edge : ⟨.iri l, subClassOf, .iri r⟩ ∈ g)
      (left : MapsClass l a) (right : MapsClass r b) : Logical g (.subClass a b)
  | classAssertion {i c : WfIri} {a : AtomicClass}
      (edge : ⟨.iri i, rdfType, .iri c⟩ ∈ g)
      (ordinary : reserved i = false) (mapped : MapsClass c a) :
      Logical g (.classAssertion i.val a)
  | same {i j : WfIri} (edge : ⟨.iri i, sameAs, .iri j⟩ ∈ g)
      (left : reserved i = false) (right : reserved j = false) :
      Logical g (.same i.val j.val)
  | different {i j : WfIri} (edge : ⟨.iri i, differentFrom, .iri j⟩ ∈ g)
      (left : reserved i = false) (right : reserved j = false) :
      Logical g (.different i.val j.val)
  | subClassSome {l p c : WfIri} {x : BNodeId} {a b : AtomicClass}
      (edge : ⟨.iri l, subClassOf, .bnode x⟩ ∈ g)
      (left : MapsClass l a) (ordinary : reserved p = false)
      (property : ⟨.bnode x, onProperty, .iri p⟩ ∈ g)
      (filler : ⟨.bnode x, someValuesFrom, .iri c⟩ ∈ g)
      (right : MapsClass c b) : Logical g (.subClassSome a p.val b)
  | assertSome {i p c : WfIri} {x : BNodeId} {a : AtomicClass}
      (edge : ⟨.iri i, rdfType, .bnode x⟩ ∈ g)
      (individual : reserved i = false) (ordinary : reserved p = false)
      (property : ⟨.bnode x, onProperty, .iri p⟩ ∈ g)
      (filler : ⟨.bnode x, someValuesFrom, .iri c⟩ ∈ g)
      (right : MapsClass c a) : Logical g (.assertSome i.val p.val a)
  | transitive {p : WfIri} (edge : ⟨.iri p, rdfType, .iri owlTransitiveProperty⟩ ∈ g)
      (ordinary : reserved p = false) : Logical g (.transitive p.val)

def Model {δ : Type} (I : Interp δ) (σ : Ind → δ) (g : GraphDen) : Prop :=
  ∀ ax, Logical g ax → axiomHolds I σ ax

def Satisfiable (g : GraphDen) : Prop :=
  ∃ (δ : Type) (I : Interp δ) (σ : Ind → δ), Model I σ g

def Entails (g h : GraphDen) : Prop :=
  ∀ (δ : Type) (I : Interp δ) (σ : Ind → δ), Model I σ g → Model I σ h

/-- The list-based source contract factors through graph membership.
This is independent of the reader, search, fuel and any uniqueness premise. -/
theorem model_iff {δ : Type} (I : Interp δ) (σ : Ind → δ) (xs : Graph) :
    SourceModel I σ xs ↔ Model I σ (GraphDen.ofList xs) := by
  constructor
  · intro source ax logical
    cases logical with
    | equivalent h l r => exact source _ h _ (.equivalent _ _ _ _ l r)
    | subClass h l r => exact source _ h _ (.subClass _ _ _ _ l r)
    | classAssertion h i c => exact source _ h _ (.classAssertion _ _ _ i c)
    | same h l r => exact source _ h _ (.same _ _ l r)
    | different h l r => exact source _ h _ (.different _ _ l r)
    | subClassSome h l p hp hf f => exact source _ h _ (.subClassSome _ _ _ _ _ _ l p hp hf f)
    | assertSome h i p hp hf f => exact source _ h _ (.assertSome _ _ _ _ _ i p hp hf f)
    | transitive h p => exact source _ h _ (.transitive _ p)
  · intro model t h ax mapped
    cases mapped with
    | equivalent _ _ _ _ l r => exact model _ (.equivalent h l r)
    | subClass _ _ _ _ l r => exact model _ (.subClass h l r)
    | classAssertion _ _ _ i c => exact model _ (.classAssertion h i c)
    | same _ _ l r => exact model _ (.same h l r)
    | different _ _ l r => exact model _ (.different h l r)
    | subClassSome _ _ _ _ _ _ l p hp hf f => exact model _ (.subClassSome h l p hp hf f)
    | assertSome _ _ _ _ _ i p hp hf f => exact model _ (.assertSome h i p hp hf f)
    | transitive _ p => exact model _ (.transitive h p)
    | _ => exact True.intro

theorem satisfiable_iff (xs : Graph) :
    AtomicDirect.Satisfiable xs ↔ Satisfiable (GraphDen.ofList xs) := by
  simp only [AtomicDirect.Satisfiable, Satisfiable, model_iff]

theorem entails_iff (xs ys : Graph) :
    AtomicModel.Entails xs ys ↔ Entails (GraphDen.ofList xs) (GraphDen.ofList ys) := by
  simp only [AtomicModel.Entails, Entails, model_iff]

/-- Both polarities of the consistency contract used by the JSON producer. -/
theorem consistency_answer {xs : Graph} {b : Bool} (h : Meaning xs (some b)) :
    Accepted xs ∧ (b = true ↔ Satisfiable (GraphDen.ofList xs)) := by
  cases b <;> simpa [Meaning, satisfiable_iff] using h

/-- Both polarities of the entailment contract used by the JSON producer. -/
theorem entailment_answer {xs ys : Graph} {b : Bool}
    (h : AtomicModel.EntailmentMeaning xs ys (some b)) :
    Accepted xs ∧ Accepted ys ∧
      (b = true ↔ Entails (GraphDen.ofList xs) (GraphDen.ofList ys)) := by
  cases b <;> simpa [AtomicModel.EntailmentMeaning, entails_iff] using h

theorem consistency_agrees {xs ys : Graph} {a b : Bool}
    (same : GraphDen.ofList xs = GraphDen.ofList ys)
    (ha : Meaning xs (some a)) (hb : Meaning ys (some b)) : a = b := by
  have h := (consistency_answer ha).2
  rw [same, ← (consistency_answer hb).2] at h
  cases a <;> cases b <;> simp_all

/-- Any two definite answers agree, including when one enumeration
repeats a triple or the two searches have different budgets. -/
theorem entailment_agrees {xs ys us vs : Graph} {a b : Bool}
    (premise : GraphDen.ofList xs = GraphDen.ofList us)
    (goal : GraphDen.ofList ys = GraphDen.ofList vs)
    (ha : AtomicModel.EntailmentMeaning xs ys (some a))
    (hb : AtomicModel.EntailmentMeaning us vs (some b)) : a = b := by
  have h := (entailment_answer ha).2.2
  rw [premise, goal, ← (entailment_answer hb).2.2] at h
  cases a <;> cases b <;> simp_all

section Regression

private def a : WfIri := ⟨"urn:a", rfl⟩
private def c : WfIri := ⟨"urn:C", rfl⟩
private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩

private def restriction : Graph :=
  [⟨.iri a, rdfType, .bnode "x"⟩, ⟨.bnode "x", rdfType, .iri owlRestriction⟩,
   ⟨.bnode "x", onProperty, .iri p⟩, ⟨.bnode "x", someValuesFrom, .iri c⟩]

private def annotated : Graph :=
  [⟨.iri a, rdfType, .iri c⟩, ⟨.bnode "x", rdfType, .iri owlAxiom⟩,
   ⟨.bnode "x", annotatedSource, .iri a⟩, ⟨.bnode "x", annotatedProperty, .iri rdfType⟩,
   ⟨.bnode "x", annotatedTarget, .iri c⟩]

-- Table 13 and Table 17 count distinct edges at one node. Repetition
-- and reversal preserve both examples. A second value violates uniqueness.
#guard (readOntology restriction).isSome
#guard (readOntology (⟨.bnode "x", onProperty, .iri p⟩ :: restriction.reverse)).isSome
#guard (readOntology (⟨.bnode "x", onProperty, .iri q⟩ :: restriction)).isNone
#guard (readOntology annotated).isSome
#guard (readOntology (⟨.bnode "x", annotatedSource, .iri a⟩ :: annotated.reverse)).isSome
#guard (readOntology (⟨.bnode "x", annotatedSource, .iri q⟩ ::
  ⟨.iri q, rdfType, .iri c⟩ :: annotated)).isNone

end Regression

#print axioms model_iff
#print axioms consistency_answer
#print axioms entailment_answer
#print axioms consistency_agrees
#print axioms entailment_agrees

end L4Factoidal.OWL.AtomicGraph
