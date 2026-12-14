/-
OWL 2 Direct Semantics, second edition, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Entry point for the model theory on structural objects. Use namespace
L4Factoidal.OWL.DS. Read the clauses in this order.

  §2.1       DirectData, DirectScope
  §2.2       DirectExpressions (Tables 1, 3, 4)
  §2.3       DirectAxioms (Tables 5–10), DirectModels
  §§2.4–2.5  DirectModels, DirectQueries

DirectEditions isolates the 2009 treatment of keys for comparison.
DirectImportsModel proves how standardisation apart permits one global
assignment. DirectExpressionLaws, DirectAxiomLaws and DirectOntologyLaws
relate the truth conditions to §2.1 of the Structural Specification.
DirectFragment proves the correspondence with the smaller named object
language of DirectSpec.

The inputs are disambiguated structural objects. The datatype map is
a parameter. Context records vocabulary and reference-map conditions.
The calculus does not certify a parser, a complete OWL datatype map,
DL global restrictions, profile membership or a decision procedure.
-/
import L4Factoidal.OWL.DirectQueries
import L4Factoidal.OWL.DirectEditions
import L4Factoidal.OWL.DirectImportsModel
import L4Factoidal.OWL.DirectFragment
