/-
Review the original RDF/XML with the clients of Rdf2004.Entails and
Rdf2004.Consistent. Each client receives only graphs. The harness
selects tasks and compares the resulting evidence with the label.
No negative answer is inferred from the absence of a derivation.
-/
import Harness.OwlCatalogue
import L4Factoidal.OWL.RdfBased.ResourceEvidence

namespace OwlRdfRulesReview
open L4Factoidal.OWL.RdfBased L4Factoidal.RDF OwlProbe
open ResourceEvidence

/-- Use each normative RDF/XML document independently. Inputs with
imports require separate treatment of the imported graphs. -/
def read (c : Case) (target : Option String) (needsTarget : Bool) :
    Except String (List Triple × Option (List Triple)) := do
  unless c.normSyntax.contains "RDFXML" do throw "no normative RDF/XML"
  unless c.imports.isEmpty do throw "import context"
  let some src := c.premise | throw "missing premise"
  let .ok xs := parseDoc "premise" c.iri src | throw "premise parse"
  if needsTarget then
    let some text := target | throw "missing target"
    let .ok ys := parseDoc "target" c.iri text | throw "target parse"
    return (xs,some ys)
  else return (xs,none)

def row (c : Case) (kind outcome evidence : String) : IO Unit :=
  IO.println s!"ROW\t{c.id}\t{kind}\t{statusOf c}\t{outcome}\t{evidence}\t{c.iri}"

def reasoning := ["ConsistencyTest","InconsistencyTest",
                  "PositiveEntailmentTest","NegativeEntailmentTest"]

def replay : IO Unit := do
  let some catalogue ← readCatalog "../../third_party/testing/owl/all.rdf" |
    throw (IO.userError "Missing OWL catalogue")
  let mut total := 0
  let mut count := 0
  let mut bad := 0
  let mut seen : List (String × String) := []
  IO.println "ROW\tid\ttype\tstatus\toutcome\tevidence\tiri"
  for kind in reasoning do
    let mut n := 0
    let mut parsed := 0
    let mut resources := 0
    let mut proofs := 0
    let mut approved := 0
    for c in catalogue.cases do
      unless c.semantics.contains "RDF-BASED" && c.types.contains kind do continue
      if (c.iri,kind) ∈ seen then throw (IO.userError s!"Duplicate task {c.iri} {kind}")
      seen := (c.iri,kind) :: seen
      n := n + 1
      let pos := kind == "PositiveEntailmentTest"
      let neg := kind == "NegativeEntailmentTest"
      let input := read c (if neg then c.nonConclusion else c.conclusion) (pos || neg)
      let .ok (xs,goal) := input | do
        row c kind "unknown" (match input with | .error msg => msg | .ok _ => "input")
        continue
      parsed := parsed + 1
      unless SharedRestrictionCheck.resourceOnly xs &&
          goal.all SharedRestrictionCheck.resourceOnly do
        row c kind "unknown" "non-resource term"
        continue
      resources := resources + 1
      let some proof := check xs goal | do
        row c kind "unknown" "no evidence"
        continue
      unless check xs.reverse (goal.map List.reverse) == some proof &&
          check (xs ++ xs) (goal.map fun ys => ys ++ ys) == some proof do
        throw (IO.userError s!"Presentation changed evidence for {c.id}")
      let method := match proof with
        | .rules => "resource rules"
        | .shared => "shared restriction"
        | .enumeration => "universal enumeration"
        | .clash => "RL clash"
        | .implication => "implication"
        | .conflict => "impossible body"
      if neg || kind == "ConsistencyTest" then
        row c kind "disagreement" method
        bad := bad + 1
        continue
      row c kind "correct" method
      proofs := proofs + 1
      if statusOf c == "Approved" then approved := approved + 1
    total := total + n
    count := count + proofs
    IO.println s!"{kind} tasks={n} parsed={parsed} resources={resources} proved={proofs} approved={approved}"
  IO.println s!"RDF-Based tasks={total} proved={count} disagreements={bad}"
  unless total == 699 && bad == 0 && count ≥ 119 do
    throw (IO.userError "Review the RDF-Based catalogue and recorded evidence")

#eval replay
end OwlRdfRulesReview
