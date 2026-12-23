/-
Resource graphs of OWL 2 ontology declarations and ontology links.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#Semantic_Conditions_for_the_Vocabulary_Properties

The checker identifies a sufficient condition for consistency of one
graph. Its input is a finite presentation. Acceptance depends only on
the set of triples. No resolution or loading of imports takes place.
-/
import L4Factoidal.OWL.RdfBased.AliasInput

namespace L4Factoidal.OWL.RdfBased.OntologyModelCheck
open L4Factoidal.RDF RL VocabularyTables
open SharedRestrictionCheck (resourceOnly)

/-- The five ontology properties from Table 5.3. -/
def links : List WfIri :=
  [owlBackwardCompatibleWith,owlImports,owlIncompatibleWith,owlPriorVersion,owlVersionIRI]

def row (t : Triple) : Bool :=
  decide (t.p ∈ links ∨ (t.p = rdfType ∧ t.o = .iri owlOntology))

/-- Limit this search to presentations containing an ontology link. -/
def check (xs : List Triple) : Bool :=
  (xs.any fun t => decide (t.p ∈ links)) && resourceOnly xs &&
    xs.all AliasInput.names && xs.all row

variable {xs ys : List Triple}

theorem check_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,resourceOnly,List.any_eq_true,List.all_eq_true,Bool.and_eq_true,same]

theorem resource (ok : check xs = true) : resourceOnly xs = true := by
  simp only [check,Bool.and_eq_true] at ok
  exact ok.1.1.2

theorem names (ok : check xs = true) : xs.all AliasInput.names = true := by
  simp only [check,Bool.and_eq_true] at ok
  exact ok.1.2

theorem accepted (ok : check xs = true) (t : Triple) (mem : t ∈ xs) :
    t.p ∈ links ∨ (t.p = rdfType ∧ t.o = .iri owlOntology) :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 t mem)

#print axioms check_congr
#print axioms resource
#print axioms names
#print axioms accepted
end L4Factoidal.OWL.RdfBased.OntologyModelCheck
