/-
The input checker and GroupEntailment both use RDF 2004 statements
on the common resource fragment. Equality of the sets of triples is
enough to transfer the full graph, with its blank-node labels intact.
-/
import L4Factoidal.OWL.RdfBased.GroupEntailment
import L4Factoidal.OWL.RdfBased.SharedRestrictionTransfer

namespace L4Factoidal.OWL.RdfBased.SharedRestrictionCheck
open L4Factoidal.RDF

theorem group_graph {xs : List Triple} {g : GraphDen}
    {ok : resourceOnly xs = true} {resources : GroupEntailment.Resources g}
    (eq : GraphDen.ofList xs = g) :
    graph2004 xs ok = GroupEntailment.graph2004 g resources := by
  subst g
  rfl

#print axioms group_graph
end L4Factoidal.OWL.RdfBased.SharedRestrictionCheck
