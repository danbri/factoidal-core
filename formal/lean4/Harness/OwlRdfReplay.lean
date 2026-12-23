/-
Common task selection and presentation controls for independent OWL 2
RDF-Based reviews. The example datatype map has its own result label.
-/
import Harness.OwlCatalogue
import L4Factoidal.OWL.RdfBased.FirstOmissionCheck
import L4Factoidal.OWL.RdfBased.SharedRestrictionTransfer

namespace OwlRdfReplay
open L4Factoidal.OWL.RdfBased L4Factoidal.RDF OwlProbe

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

inductive Scope
  | rules | exampleMap | jointMap
  deriving DecidableEq

def Scope.label : Scope → String
  | .rules => "correct"
  | .exampleMap => "example"
  | .jointMap => "joint"

/-- Keep the conclusion of a proof independent of its map and of
the catalogue answer. With no goal, a derivation proves inconsistency
and a witness proves consistency. With a goal they prove entailment
and non-entailment respectively. -/
inductive Evidence
  | derivation (method : String) (projected : Bool := false)
  | collection (method : String) (countermodel : Bool := false) (projected : Bool := false)
  | witness (method : String) (projected : Bool := false)
  deriving DecidableEq

def Evidence.method : Evidence → String
  | .derivation s _ | .witness s _ | .collection s _ _ => s

def Evidence.projected : Evidence → Bool
  | .derivation _ b | .witness _ b | .collection _ _ b => b

def Evidence.isWitness : Evidence → Bool
  | .witness .. | .collection .. => true
  | .derivation .. => false

def Evidence.accepts (e : Evidence) (kind : String) : Bool :=
  if e.isWitness then kind == "NegativeEntailmentTest" || kind == "ConsistencyTest"
  else kind == "PositiveEntailmentTest" || kind == "InconsistencyTest"

/-- The supplied method sees no identifiers, task types or status labels.
Each review is run independently over all the same inputs. -/
def replay (scope : Scope)
    (check : List Triple → Option (List Triple) → Option Evidence) : IO Unit := do
  let some catalogue ← readCatalog "../../third_party/testing/owl/all.rdf" |
    throw (IO.userError "Missing OWL catalogue")
  let mut total := 0
  let mut count := 0
  let mut bad := 0
  let mut seen : List (String × String) := []
  IO.println "ROW\tid\ttype\tstatus\toutcome\tevidence\tiri"
  let result := match scope with
    | .rules => "proved"
    | .exampleMap => "exampleMatches"
    | .jointMap => "jointMatches"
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
      -- A joint obligation on *two* tasks at the same map. This is
      -- independent of any evidence or answer on either task alone.
      -- The predicate survives every projection of the conclusion,
      -- so this test can also handle conclusions containing literals.
      if scope == .rules && pos && c.types.contains "ConsistencyTest" &&
          SharedRestrictionCheck.resourceOnly xs then
        if let some ys := goal then
          if FirstOmission.check xs ys then
            IO.println s!"PAIR\t{c.id}\t{statusOf c}\t{c.iri}"
      let resource := SharedRestrictionCheck.resourceOnly xs && goal.all SharedRestrictionCheck.resourceOnly
      unless resource || scope == .jointMap do
        row c kind "unknown" "non-resource term"
        continue
      if resource then resources := resources + 1
      let some evidence := check xs goal | do
        row c kind "unknown" (if resource then "no evidence" else "non-resource term")
        continue
      unless evidence.projected == !resource do
        throw (IO.userError s!"Wrong projection scope for {c.id}")
      if (scope == .rules && evidence.isWitness) ||
          (scope == .exampleMap && !evidence.isWitness) then
        throw (IO.userError s!"Wrong proof method for {c.id}")
      -- Only the collection interpretations witness premises with
      -- rdf:first. The other model paths still require its absence.
      match evidence with
      | .collection counterLabel countermodel _ =>
        let edge := xs.any fun t => t.p == L4Factoidal.RDFS.rdfFirst || t.p == L4Factoidal.RDFS.rdfRest
        unless scope == .jointMap && goal.isSome == countermodel && edge do
          throw (IO.userError s!"Wrong collection witness scope for {c.id} ({counterLabel})")
      | .witness .. =>
        unless xs.all FirstOmission.absent do
          throw (IO.userError s!"Model premise uses rdf:first for {c.id}")
      | .derivation .. => pure ()
      unless check xs.reverse (goal.map List.reverse) == some evidence &&
          check (xs ++ xs) (goal.map fun ys => ys ++ ys) == some evidence do
        throw (IO.userError s!"Presentation changed evidence for {c.id}")
      unless evidence.accepts kind do
        row c kind "disagreement" evidence.method
        bad := bad + 1
        continue
      row c kind scope.label evidence.method
      proofs := proofs + 1
      if statusOf c == "Approved" then approved := approved + 1
    total := total + n
    count := count + proofs
    IO.println s!"{kind} tasks={n} parsed={parsed} resources={resources} {result}={proofs} approved={approved}"
  let label := match scope with
    | .rules => "RDF-Based"
    | .exampleMap => "Diagnostic only, substitute datatype map"
    | .jointMap => "RDF-Based, parameterised joint datatype map"
  IO.println s!"{label} tasks={total} {result}={count} disagreements={bad}"
  -- Regression thresholds preserve all observed disagreements.
  -- The gate checks every row of all three tables independently.
  let expected := match scope with
    | .rules => bad == 0 && count ≥ 149
    | .exampleMap => bad == 4 && count == 76
    | .jointMap => bad == 24 && count == 263
  unless total == 699 && expected do
    throw (IO.userError "Review the RDF-Based catalogue and recorded evidence")

end OwlRdfReplay
