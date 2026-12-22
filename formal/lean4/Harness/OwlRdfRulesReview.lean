/-
Review the original RDF/XML with the clients of Rdf2004.Entails and
Rdf2004.Consistent. Each client receives only graphs. The harness
selects tasks and compares the resulting evidence with the label.
No negative answer is inferred from the absence of a derivation.
-/
import Harness.OwlCatalogue
import L4Factoidal.OWL.RdfBased.LegacyTransfer
import L4Factoidal.OWL.RdfBased.EnumerationCheck

namespace OwlRdfRulesReview
open L4Factoidal.OWL.RdfBased L4Factoidal.RDF OwlProbe

inductive Evidence
  | rules | shared | enumeration
  deriving Repr, DecidableEq

def consequence (xs ys : List Triple) : Option Evidence :=
  if !SharedRestrictionCheck.resourceOnly xs || !SharedRestrictionCheck.resourceOnly ys then none
  else if SharedRestrictionCheck.check xs ys then some .shared
  else if Legacy.check 2 xs ys then some .rules
  else none

def contradiction (xs : List Triple) : Option Evidence :=
  if EnumerationCheck.check xs then some .enumeration else none

open SharedRestrictionCheck (resourceOnly graph2004)

/-- The two available proof routes use the same interpretation
predicate for every supplied datatype map with tuple support. -/
theorem positive {A : Type} (D : Rdf2004.Specification A) {xs ys : List Triple}
    {proof : Evidence} (ok : consequence xs ys = some proof)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) :
    Rdf2004.Entails D true (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  unfold consequence at ok
  split at ok
  · contradiction
  split at ok
  · exact SharedRestrictionCheck.entails_resources D true (by assumption) hx hy
  split at ok
  · exact Legacy.entails D (fuel := 2) (by assumption) hx hy
  · contradiction

theorem inconsistent {A : Type} (D : Rdf2004.Specification A) (multiple : Bool)
    {xs : List Triple} {proof : Evidence} (ok : contradiction xs = some proof)
    (hx : resourceOnly xs = true) :
    ¬ Rdf2004.Consistent D multiple (· = graph2004 xs hx) := by
  unfold contradiction at ok
  split at ok
  · exact EnumerationCheck.inconsistent D multiple (by assumption) hx
  · contradiction

#print axioms positive
#print axioms inconsistent

def check (xs : List Triple) (goal : Option (List Triple)) : Option Evidence :=
  match goal with
  | none => contradiction xs
  | some ys => consequence xs ys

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
  unless total == 699 && bad == 0 && count ≥ 25 do
    throw (IO.userError "Review the RDF-Based catalogue and recorded evidence")

#eval replay
end OwlRdfRulesReview
