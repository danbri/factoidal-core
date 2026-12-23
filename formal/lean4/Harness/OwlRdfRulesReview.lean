/-
Review the original RDF/XML with the clients of Rdf2004.Entails and
Rdf2004.Consistent. Each client receives only graphs. The harness
selects tasks and compares the resulting evidence with the label.
No negative answer is inferred from the absence of a derivation.
-/
import Harness.OwlRdfReplay
import L4Factoidal.OWL.RdfBased.ResourceEvidence

namespace OwlRdfRulesReview
open L4Factoidal.OWL.RdfBased

def describe : ResourceEvidence.Evidence → String
  | .rules => "resource rules"
  | .shared => "shared restriction"
  | .enumeration => "universal enumeration"
  | .clash => "RL clash"
  | .point => "membership contradiction"
  | .implication => "implication"
  | .conflict => "impossible body"
  | .vocabulary => "vocabulary"
  | .chain => "property chain"
  | .booleanClass => "boolean class"
  | .oneOf => "enumeration consequence"
  | .substitution => "blank node substitution"
  | .existential => "existential witness"
  | .nominal => "enumerated classes"
  | .derivedWitness => "derived blank node substitution"

#eval OwlRdfReplay.replay .rules fun xs goal =>
  (ResourceEvidence.check xs goal).map (fun e => .derivation (describe e))

end OwlRdfRulesReview
