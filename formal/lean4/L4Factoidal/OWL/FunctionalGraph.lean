/-
Functional-Style Syntax to RDF, finite graph client.
RDF 1.1 Concepts §3 and OWL 2 Mapping to RDF Graphs §2.
The result is a set of triples. Blank-node renaming across scopes
is a separate relation.
-/
import L4Factoidal.OWL.FunctionalSyntax
import L4Factoidal.RDF.FiniteGraph

namespace L4Factoidal.OWL.FS
open L4Factoidal.RDF

/-- The graph in one blank-node scope. Failure is distinct from
a successful reading of a graph with no triples. -/
def parseFiniteGraph (input : String) : Option FiniteGraph :=
  (parseFunctionalSyntax input).map FiniteGraph.ofList

/-- Representation.
Says: the graph has exactly the triples emitted by the proposed
structure, independently of order and multiplicity.
Does not say: the reader or forward mapping is complete. -/
theorem parseFiniteGraph_iff (input : String) (g : FiniteGraph) :
    parseFiniteGraph input = some g ↔
      ∃ o, parseOntology input = some o ∧ g.denote = GraphDen.ofList o.toGraph := by
  simp only [parseFiniteGraph,parseFunctionalSyntax,Option.map_map,Option.map_eq_some_iff,
    Function.comp_apply]
  exact ⟨fun ⟨o,ok,eq⟩ => ⟨o,ok,congrArg FiniteGraph.denote eq.symm⟩,
    fun ⟨o,ok,eq⟩ => ⟨o,ok,FiniteGraph.ext eq.symm⟩⟩

#print axioms parseFiniteGraph_iff
end L4Factoidal.OWL.FS
