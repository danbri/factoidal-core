/-
One interpretation for the conjunction of Tables 5.1–5.15 of OWL 2
RDF-Based Semantics. This is a client of the normative predicates.
The proof of the RDF 2004 and datatype conditions is separate.
-/
import L4Factoidal.OWL.RdfBased.Model.Vocabulary
import L4Factoidal.OWL.RdfBased.Model.Relations
import L4Factoidal.OWL.RdfBased.Model.Properties
import L4Factoidal.OWL.RdfBased.Model.Parameters

namespace L4Factoidal.OWL.RdfBased.Model

theorem tables (multiple : Bool) : SemanticTables model (parameters multiple) where
  vocabulary := vocabulary _
  boolean := boolean
  restrictions := restrictions
  multiple t _ := tuple_conditions t
  facets := facet_table _
  relations := relations
  properties := property_tables

theorem satisfiable (multiple : Bool) :
    ∃ i : RDF.Interp, ∃ p : Parameters i, p.tuples.isSome = multiple ∧ SemanticTables i p :=
  ⟨model,parameters multiple,mode multiple,tables multiple⟩

#print axioms tables
#print axioms satisfiable
end L4Factoidal.OWL.RdfBased.Model
