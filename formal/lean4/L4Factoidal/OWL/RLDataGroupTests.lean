/-
OWL 2 Profiles (2012), §4.3, Tables 3–9.
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#Reasoning_in_OWL_2_RL_and_RDF_Graphs_using_Rules

New-Feature-DisjointDataProperties-002 uses the same RDF 2004 graphs
here as in the RDF-Based analysis. This file tests first-order
consequence of the RL/RDF rules, with and without RDF axioms.
The original plain literal occurs in all three property assertions.
-/
import L4Factoidal.OWL.RLDataGroupModel
import L4Factoidal.OWL.RdfBased.DataGroupEntailmentTests

namespace L4Factoidal.OWL.RL.FO.DataGroupTests
open L4Factoidal.RDF Spec2004
open RdfBased.GroupEntailment (Resources graph2004)
open RdfBased.DataGroupEntailment.DisjointDataProperties002
open EmptyModel (Node)
open DataGroupModel (model)

variable {A : Type} (d : RdfBased.Rdf2004.Specification A)

/-- The property list and the ontology header use only resources.
Its three cells receive different witnesses in this model. -/
private def blanks (b : BNodeId) : Node A :=
  if b = labels.head then .symbol 0 3 else
  if b = labels.middle then .symbol 0 2 else
  if b = labels.last then .symbol 0 1 else .top

private def resourceAtom {D : Type} (m : Model D) (a : BNodeId → D) (t : Triple) : Prop :=
  match t.o with
  | .iri u => m.T (m.subject a t.s) (m.iri t.p) (m.iri u)
  | .bnode b => m.T (m.subject a t.s) (m.iri t.p) (a b)
  | _ => False

/-- Projection lemma.
Says: a resource atom gives the exact first-order atom of its RDF 2004 preimage.
Does not say: literal projection preserves the distinction between plain and typed strings. -/
private theorem atom_of_resource {D : Type} {m : Model D} {a : BNodeId → D}
    {t : Statement} (ok : t.o.Projectable) (h : resourceAtom m a (t.project ok)) :
    m.atom a t := by
  obtain ⟨s,p,o⟩ := t
  cases o with
  | iri | bnode => exact h
  | plain x => obtain ⟨_,_ | _⟩ := x <;> contradiction
  | typed => contradiction

/-- Projection lemma.
Says: every resource triple in the group has a corresponding RDF 2004 statement.
Does not say: a typed literal has a unique preimage. -/
private theorem resource_of_atoms {D : Type} (m : Model D) (a : BNodeId → D)
    {g : GraphDen} (only : Resources g)
    (sat : ∀ t, graph2004 g only t → m.atom a t) :
    ∀ t ∈ g, resourceAtom m a t := by
  rintro ⟨s,p,o⟩ hit
  have resource := only _ hit
  cases o with
  | iri u => exact sat ⟨s,p,.iri u⟩ ⟨True.intro,hit⟩
  | bnode b => exact sat ⟨s,p,.bnode b⟩ ⟨True.intro,hit⟩
  | literal | tripleTerm => contradiction

/-- Semantic consequence of rules eq-ref, eq-rep-s, eq-rep-o and prp-adp.
Says: the three sources are distinct and no pair can satisfy owl:sameAs.
Does not say: owl:differentFrom triples occur in every model. -/
theorem separate_sources {D : Type} {m : Model D} (r : Rules d m) (sat : m.Satisfies source) :
    (¬ m.same (m.iri peter) (m.iri griffin) ∧ m.iri peter ≠ m.iri griffin) ∧
    (¬ m.same (m.iri peter) (m.iri petre) ∧ m.iri peter ≠ m.iri petre) ∧
    (¬ m.same (m.iri griffin) (m.iri petre) ∧ m.iri griffin ≠ m.iri petre) := by
  unfold source RdfBased.DataGroupEntailment.premise at sat
  obtain ⟨a,group,rest⟩ := (m.satisfies_union _ _).mp sat
  unfold RdfBased.DataGroupEntailment.group at group
  have resource : Resources
      (RdfBased.GroupGraph.graph labels owlAllDisjointProperties name address zip) := by
    simp [Resources,RdfBased.GroupGraph.graph,or_imp,forall_and,RdfBased.GroupEntailment.ResourceIn]
  have facts := resource_of_atoms m a resource group
  simp only [RdfBased.GroupGraph.graph,GraphDen.mem_union,GraphDen.mem_singleton,
    or_imp,forall_and,forall_eq,and_assoc] at facts
  obtain ⟨_,decl,link,f₁,r₁,f₂,r₂,f₃,r₃⟩ := facts
  have typed : m.T (a labels.group) (m.iri rdfType) (m.iri owlAllDisjointProperties) := decl
  have members : m.T (a labels.group) (m.iri owlMembers) (a labels.head) := link
  have list : m.LIST (a labels.head) [m.iri name,m.iri address,m.iri zip] :=
    .cons (z := a labels.middle) f₁ r₁ (.cons (z := a labels.last) f₂ r₂ (.single f₃ r₃))
  simp only [or_imp,forall_and,forall_eq] at rest
  obtain ⟨_,_,_,first,second,third⟩ := rest
  let y := m.object a value
  have left : m.T (m.iri peter) (m.iri name) y := first
  have mid : m.T (m.iri griffin) (m.iri address) y := second
  have right : m.T (m.iri petre) (m.iri zip) y := third
  have shared := (r.equality.eqRef left).2.2
  exact ⟨r.disjoint_sources typed members list (.first (by simp)) left mid shared,
    r.disjoint_sources typed members list (.first (by simp)) left right shared,
    r.disjoint_sources typed members list (.skip (.first (by simp))) mid right shared⟩

/-- Model witness.
Says: the header, group and all six first and rest atoms share one assignment.
Does not say: the group has to denote a resource distinct from the header. -/
private theorem group_holds (t : Triple)
    (mem : t ∈ RdfBased.GroupGraph.graph labels owlAllDisjointProperties name address zip) :
    resourceAtom (model d) blanks t := by
  simp only [RdfBased.GroupGraph.graph,GraphDen.mem_union,GraphDen.mem_singleton,or_assoc] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact ⟨2,rfl,rfl⟩
  · exact ⟨2,rfl,rfl⟩
  · exact ⟨1,rfl,rfl⟩
  · exact ⟨1,rfl,rfl⟩
  · exact ⟨0,rfl,rfl⟩
  · exact ⟨0,rfl,rfl⟩

/-- Model witness.
Says: all fifteen statements hold, including the three assertions with one plain literal.
Does not say: this first-order model satisfies the OWL RDF-Based conditions. -/
theorem premise_holds : (model d).Satisfies source := by
  refine ⟨blanks,?_⟩
  rintro t (group | rfl | rfl | rfl | rfl | rfl | rfl)
  · obtain ⟨ok,mem⟩ := group
    exact atom_of_resource (t := t) ok (group_holds d _ mem)
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · rfl
  · rfl
  · rfl

/-- Countermodel lemma.
Says: no assignment witnesses the AllDifferent declaration in the goal.
Does not say: the subject denotations coincide. -/
theorem goal_fails : ¬ (model d).Satisfies goal := by
  rintro ⟨a,sat⟩
  have mem : goal ⟨.bnode labels.group,rdfType,.iri owlAllDifferent⟩ := by
    refine ⟨True.intro,?_⟩
    simp [RdfBased.DifferentConclusion.graph,RdfBased.GroupGraph.graph,
      Statement.project,Object.project]
  exact sat _ mem

/-- A ground test for an explicit name pair, independent of list existence. -/
def explicitDifference : Graph2004 :=
  Graph2004.singleton ⟨.iri peter,owlDifferentFrom,.iri petre⟩

/-- Countermodel lemma.
Says: the model omits the explicit owl:differentFrom atom even for two distinct nodes.
Does not say: the antecedent of the disjoint-property rule can hold for a shared pair. -/
theorem difference_fails : ¬ (model d).Satisfies explicitDifference := by
  rintro ⟨a,sat⟩
  have h := sat ⟨.iri peter,owlDifferentFrom,.iri petre⟩ rfl
  change ∃ u v : A, (Node.symbol 2 2 : Node A) = .value u ∧
    (Node.symbol 2 0 : Node A) = .value v ∧ u ≠ v at h
  obtain ⟨_,_,bad,_⟩ := h
  cases bad

/-- Conditional consistency and non-consequence.
Says: the same model refutes both consequences for every extension it satisfies.
Does not say: every extension has this model. -/
theorem with_extra {extra : Extra} (ok : extra (model d)) :
    Consistent d source extra ∧ ¬ Consequence d source goal extra ∧
      ¬ Consequence d source explicitDifference extra := by
  have r := DataGroupModel.rules d
  have sat := premise_holds d
  exact ⟨⟨_,model d,r,ok,sat⟩,fun ent => goal_fails d (ent (model d) r ok sat),
    fun ent => difference_fails d (ent (model d) r ok sat)⟩

/-- Consistency and non-consequence.
Says: the published RL/RDF rules admit the source and force neither goal.
Does not say: absence of a rule-engine derivation suffices for this result. -/
theorem bare :
    Consistent d source ∧ ¬ Consequence d source goal ∧
      ¬ Consequence d source explicitDifference :=
  with_extra d (extra := published) True.intro

/-- Consistency and non-consequence.
Says: both counterexamples persist after adding the RDF axiomatic triples.
Does not say: the analysis includes additional RDFS axioms. -/
theorem with_axioms :
    Consistent d source EmptyModel.withRdfAxioms ∧
      ¬ Consequence d source goal EmptyModel.withRdfAxioms ∧
      ¬ Consequence d source explicitDifference EmptyModel.withRdfAxioms :=
  with_extra d (extra := EmptyModel.withRdfAxioms) (DataGroupModel.axioms d)

#print axioms atom_of_resource
#print axioms resource_of_atoms
#print axioms separate_sources
#print axioms group_holds
#print axioms premise_holds
#print axioms goal_fails
#print axioms difference_fails
#print axioms with_extra
#print axioms bare
#print axioms with_axioms
end L4Factoidal.OWL.RL.FO.DataGroupTests
