/-
Examples under the substitute datatype map. No results from this
review contribute to the standard OWL 2 reasoning scores.
-/
import Harness.OwlRdfReplay
import L4Factoidal.OWL.RdfBased.AliasExample

namespace OwlRdfModelReview
open L4Factoidal.OWL.RdfBased L4Factoidal.RDF

def exampleCheck (xs : List Triple) (goal : Option (List Triple)) : Option String :=
  match goal with
  | none => if AliasExample.check xs then some "example model" else none
  | some ys => if AliasExample.counter xs ys then some "example countermodel" else none

#eval OwlRdfReplay.replay .exampleMap fun xs goal =>
  (exampleCheck xs goal).map (fun s => .witness s)
end OwlRdfModelReview
