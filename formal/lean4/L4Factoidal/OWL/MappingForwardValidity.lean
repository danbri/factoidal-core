/-
OWL 2 RDF-Based Semantics §2.1 and RDF Concepts (2004) §§6.4–6.5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/
https://www.w3.org/TR/2004/REC-rdf-concepts-20040210/

A finite check of the IRIs used in every translation. The standard
names include the Table 1 predicates and the types of generated nodes.
The external IRI standard is a parameter. No language tag is generated.
-/
import L4Factoidal.OWL.MappingForwardCheck
import L4Factoidal.OWL.RdfBased.AliasInput

namespace L4Factoidal.OWL.Mapping.ForwardData.Check
open L4Factoidal.RDF Spec2004 Struct RL RdfBased.VocabularyTables
open RdfBased.AliasInput (input)

private def fixed : List WfIri := [rdfType,owlOntology,owlNamedIndividual,owlDatatypeProperty,
  owlClass,owlFunctionalProperty,rdfsRange,owlRestriction,owlOnProperty,owlHasValue,
  owlComplementOf,rdfsSubClassOf,owlSomeValuesFrom,owlAllValuesFrom]

private def parameters : Row → List WfIri
  | .individual x | .property x | .className x | .functional x => [x]
  | .range x y | .member x y | .outside x y => [x,y]
  | .assertion p x t | .value p x t | .valueSub p x t => [p,x,t.datatype]
  | .someData c p d | .allData c p d => [c,p,d]

/-- Only these names need the external absolute-IRI judgement.
This finite superset includes unused vocabulary from the same fragment. -/
def Required (d : Document) (i : WfIri) : Prop :=
  i ∈ fixed ∨ ∃ k, Has d k ∧ i ∈ parameters k

def iris (u : Ontology) : Bool :=
  fixed.all input && (rows u).all fun k => (parameters k).all input

/-- Extensionality.
Says: The IRI guard depends only on the written ontology sets.
Does not say: All RDF terms of a larger fragment are checked. -/
theorem iris_congr {o u : Ontology} (same : o.written = u.written) :
    iris o = iris u := by
  apply Bool.eq_iff_iff.mpr
  simp only [iris,Bool.and_eq_true,List.all_eq_true,mem,same]

private def vocab (σ : Spec2004.Syntax) : Vocabulary :=
  ⟨σ.Reference,fun _ => False,fun t => t.Valid σ⟩

/-- Table coverage.
Says: The fixed vocabulary and row arguments suffice for each generated
statement.
Does not say: An external IRI grammar has been decided. -/
private theorem covers {σ : Spec2004.Syntax} (std : ∀ i ∈ fixed, σ.Reference i)
    (k : Row) (args : ∀ i ∈ parameters k, σ.Reference i) (b : BNodeId) :
    (vocab σ).Covers (triples b k) := by
  intro t ht
  cases k <;> simp only [triples,restriction] at ht <;>
    repeat' first | subst t | rcases ht with ht | ht
  all_goals
    simp only [Vocabulary.CoversStatement,Vocabulary.CoversSubject,Vocabulary.CoversObject,
      vocab,Typed.Valid,true_and,and_true]
    repeat' first
      | (apply args; simp [parameters]; done)
      | (apply std; simp [fixed]; done)
      | apply And.intro

/-- Syntax preservation.
Says: Every translation is a valid graph when the external grammar admits the
checked names.
Does not say: The finite IRI guard decides RFC 3987. -/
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
  · exact ⟨trivial,std _ (by simp [fixed]),std _ (by simp [fixed])⟩
  · exact covers std k (fun i hi => ref i (.inr ⟨k,hk,hi⟩) (ok.2 k hk i hi)) (n.cell k) _ ht

#print axioms iris_congr
#print axioms valid
end L4Factoidal.OWL.Mapping.ForwardData.Check
