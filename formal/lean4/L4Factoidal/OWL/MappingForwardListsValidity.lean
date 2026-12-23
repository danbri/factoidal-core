/-
RDF Concepts (2004) §§6.4–6.5 and OWL 2 RDF-Based Semantics §2.1.
https://www.w3.org/TR/2004/REC-rdf-concepts-20040210/
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Extend the finite reference check to enumerations, complements,
datatype restrictions, assertions and disjoint properties. Check the
facet and the datatype of its argument at every sequence position.
-/
import L4Factoidal.OWL.MappingForwardListsCheck
import L4Factoidal.OWL.MappingForwardValidity

namespace L4Factoidal.OWL.Mapping.ForwardLists.Check
open L4Factoidal.RDF Spec2004 Struct RL RdfBased.VocabularyTables
open RdfBased.AliasInput (input)
open ForwardData.Check (vocab)

private def fixed : List WfIri :=
  [RL.rdfFirst,RL.rdfRest,RL.rdfNil,RDFS.rdfsDatatype,owlOneOf,owlDatatypeComplementOf,
    owlNegativePropertyAssertion,owlSourceIndividual,owlAssertionProperty,owlTargetValue,
    owlOnDatatype,owlWithRestrictions,owlPropertyDisjointWith] ++
  ForwardData.Check.fixed

private def parameters : Row → List WfIri
  | .basic k => ForwardData.Check.parameters k
  | .someList x p ts | .allList x p ts | .memberSome x p ts | .outsideSome x p ts =>
    x :: p :: ts.map Typed.datatype
  | .negative p x t | .subValue p x t => [p,x,t.datatype]
  | .facets _ c p d fs => c :: p :: d :: (fs.map Prod.fst ++ fs.map (fun a => a.2.datatype))
  | .disjoint p q => [p,q]

/-- A finite upper bound on the names used in a translation. -/
def Required (d : ForwardData.Document) (i : WfIri) : Prop :=
  i ∈ fixed ∨ ∃ k, Has d k ∧ i ∈ parameters k

def iris (u : Ontology) : Bool :=
  fixed.all input && (rows u).all fun k => (parameters k).all input

/-- Extensionality.
Says: the IRI guard depends only on the written ontology sets.
Does not say: the guard accepts every IRI allowed by RFC 3987. -/
theorem iris_congr {o u : Ontology} (same : o.written = u.written) :
    iris o = iris u := by
  apply Bool.eq_iff_iff.mpr
  simp only [iris,Bool.and_eq_true,List.all_eq_true,mem,same]

variable {σ : Spec2004.Syntax} (std : ∀ i ∈ fixed, σ.Reference i)
include std

private theorem coversHead (cell : Nat → BNodeId) (ts : List Typed) :
    (vocab σ).CoversObject (TypedSequence.head cell ts) := by
  cases ts with
  | nil => exact std _ (by simp [fixed])
  | cons => exact True.intro

private theorem coversEdges (cell : Nat → BNodeId) (ts : List Typed)
    (args : ∀ t ∈ ts, σ.Reference t.datatype) :
    (vocab σ).Covers (TypedSequence.edges cell ts) := by
  induction ts generalizing cell with
  | nil => exact fun _ h => h.elim
  | cons t more ih =>
    intro u hit
    rcases hit with rfl | rfl | later
    · exact ⟨trivial,std _ (by simp [fixed]),args t (by simp)⟩
    · exact ⟨trivial,std _ (by simp [fixed]),coversHead std _ _⟩
    · exact ih _ (fun a mem => args a (List.mem_cons_of_mem _ mem)) u later

private theorem coversEnumeration {x p : WfIri} {ts : List Typed}
    (args : ∀ i ∈ x :: p :: ts.map Typed.datatype, σ.Reference i) (n : Nat → BNodeId) :
    (vocab σ).Covers (enumeration n ts) := by
  rintro u (rfl | rfl | later)
  · exact ⟨trivial,std _ (by simp [fixed,ForwardData.Check.fixed]),std _ (by simp [fixed])⟩
  · exact ⟨trivial,std _ (by simp [fixed]),coversHead std _ _⟩
  · refine coversEdges std _ _ (fun t mem => args _ ?_) u later
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mem))

private theorem coversFacetHead (cell : Nat → BNodeId) (fs : List (WfIri × Typed)) :
    (vocab σ).CoversObject (FacetSequence.head cell fs) := by
  cases fs with
  | nil => exact std _ (by simp [fixed])
  | cons => exact True.intro

private theorem coversFacetEdges (cell : Nat → BNodeId) (fs : List (WfIri × Typed))
    (args : ∀ a ∈ fs, σ.Reference a.1 ∧ σ.Reference a.2.datatype) :
    (vocab σ).Covers (FacetSequence.edges cell fs) := by
  induction fs generalizing cell with
  | nil => exact fun _ h => h.elim
  | cons a more ih =>
    intro u hit
    rcases hit with rfl | rfl | rfl | later
    · exact ⟨trivial,std _ (by simp [fixed]),trivial⟩
    · exact ⟨trivial,args a (List.mem_cons_self ..)⟩
    · exact ⟨trivial,std _ (by simp [fixed]),coversFacetHead std (fun j => cell (j + 2)) more⟩
    · exact ih (fun j => cell (j + 2)) (fun b mem => args b (List.mem_cons_of_mem _ mem)) u later

private theorem coversFacets {q : Bool} {c p d : WfIri} {fs : List (WfIri × Typed)}
    (args : ∀ i ∈ parameters (.facets q c p d fs), σ.Reference i) (n : Nat → BNodeId) :
    (vocab σ).Covers (triples n (.facets q c p d fs)) := by
  rintro u (rfl | (rfl | rfl | rfl) | (rfl | rfl | rfl | later))
  · exact ⟨args _ (by simp [parameters]),std _ (by simp [fixed,ForwardData.Check.fixed]),trivial⟩
  · exact ⟨trivial,std _ (by simp [fixed,ForwardData.Check.fixed]),
      std _ (by simp [fixed,ForwardData.Check.fixed])⟩
  · exact ⟨trivial,std _ (by simp [fixed,ForwardData.Check.fixed]),args _ (by simp [parameters])⟩
  · exact ⟨trivial,std _ (by cases q <;> simp [fixed,ForwardData.Check.fixed]),trivial⟩
  · exact ⟨trivial,std _ (by simp [fixed,ForwardData.Check.fixed]),std _ (by simp [fixed])⟩
  · exact ⟨trivial,std _ (by simp [fixed]),args _ (by simp [parameters])⟩
  · exact ⟨trivial,std _ (by simp [fixed]),coversFacetHead std _ _⟩
  · refine coversFacetEdges std _ _ ?_ u later
    intro a mem
    constructor <;> apply args <;>
      refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))
    · exact List.mem_append_left _ (List.mem_map_of_mem mem)
    · exact List.mem_append_right _ (List.mem_map_of_mem mem)

private theorem covers (k : Row) (args : ∀ i ∈ parameters k, σ.Reference i)
    (n : Nat → BNodeId) : (vocab σ).Covers (triples n k) := by
  cases k
  · exact ForwardData.Check.covers (fun i h => std i (List.mem_append_right _ h)) _ args _
  case facets => exact coversFacets std args n
  all_goals
    intro t ht
    simp only [triples,ForwardData.restriction] at ht
    repeat' first | exact coversEnumeration std args n t ht | subst t | rcases ht with ht | ht
  all_goals
    simp only [Vocabulary.CoversStatement,Vocabulary.CoversSubject,Vocabulary.CoversObject,
      vocab,Typed.Valid,true_and,and_true]
    repeat' first
      | (apply args; simp [parameters]; done)
      | (apply std; simp [fixed,ForwardData.Check.fixed]; done)
      | apply And.intro

omit std in
/-- Syntax preservation.
Says: every translation is a valid RDF graph under the required external
absolute-IRI judgements.
Does not say: typed literals denote values in their datatype spaces. -/
theorem valid {u : Ontology} {g : Graph2004} {σ : Spec2004.Syntax}
    (accept : ∀ i, Required u.written i → isAbsoluteIri i.val = true → σ.absolute i)
    (ok : iris u = true) (m : Maps u.written g) : g.Valid σ := by
  have ref (i : WfIri) (used : Required u.written i) (hi : input i = true) : σ.Reference i := by
    simp only [input,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hi
    exact ⟨hi.2,accept i used hi.1⟩
  simp only [iris,Bool.and_eq_true,List.all_eq_true,mem] at ok
  have std := fun i hi => ref i (.inl hi) (ok.1 i hi)
  have hv : (vocab σ).Valid σ := ⟨fun _ h => h,fun _ h => h.elim,fun _ h => h⟩
  obtain ⟨_,n,rfl⟩ := m
  apply hv.graph
  rintro _ (rfl | ⟨k,hk,ht⟩)
  · exact ⟨trivial,std _ (by simp [fixed,ForwardData.Check.fixed]),
      std _ (by simp [fixed,ForwardData.Check.fixed])⟩
  · exact covers std k (fun i hi => ref i (.inr ⟨k,hk,hi⟩) (ok.2 k hk i hi)) (n.cell k) _ ht

#print axioms iris_congr
#print axioms valid
end L4Factoidal.OWL.Mapping.ForwardLists.Check
