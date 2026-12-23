/-
Conditional readings of three OWL 2 cases. Called from OwlHeaderReview.

The chains use a supplied declaration environment. The OWL 1 list
example compares separate-graph cleanup with an explicit reading of
Table 5 on the original graph. Each result keeps its own assumptions.

For chains first try each normative RDF/XML document independently, as in
OwlMappingReview. Then try the same conclusion graph with just the
object property declarations for its predicates taken from the mapped
premise. This deliberately supplied scope is not an owl:imports edge.
It witnesses a conditional Mapping.Parses result only. Neither this
reading nor its entailment enters a standalone score.
-/
import Harness.OwlCatalogue
import L4Factoidal.OWL.MappingChecked
import L4Factoidal.OWL.ChainAssertionCheck
import L4Factoidal.OWL.ChainComparisonTests
import L4Factoidal.OWL.MappingAssignmentFailureCheck
import L4Factoidal.OWL.MappingListTypeFailureCheck
import L4Factoidal.OWL.MappingFirstDLCheck
import L4Factoidal.JSON.Serialize

namespace OwlScopedReview
open L4Factoidal.RDF L4Factoidal.OWL Struct L4Factoidal.JSON

private def scope (xs : List Axiom) (goal : List Triple) : List (EntityKind × WfIri) :=
  (xs.filterMap fun
    | .declaration _ .objectProperty p =>
      if goal.any (·.p == p) then some (EntityKind.objectProperty, p) else none
    | _ => none).eraseDups

/-- Keep the original graph and the extra declarations as distinct
arguments to the checked reader. No assertion or rule crosses over. -/
private def readScoped (g : List Triple) (extra : List (EntityKind × WfIri)) :
    Option { o : Ontology // Mapping.Parses (.ofList g) (Mapping.ofDeclarations extra)
      (o.denote Structural.axiomId Structural.annotationId) } :=
  if h : Mapping.NamedCheck.standalone g then
    match ok : Mapping.Checked.populate (.ofList g) extra with
    | some o => some ⟨o, Mapping.Checked.populate_sound (g := .ofList g)
        (Mapping.NamedCheck.standalone_input h) ok⟩
    | none => none
  else none

private def chain : Axiom → Bool
  | .subObjectPropertyOf _ (.chain _) _ => true
  | _ => false

open ChainComparison.Tests in
private def inspect (exampleId : ChainComparison.Tests.Example) (premise goal : List Triple) :
    Except String Json := do
  -- The catalogue ID selects the independent transcription for this check.
  -- The reader, DL and RDF-Based checks receive the graphs alone.
  let d := exampleId.data
  unless same premise d.premise && same goal (d.target "b0") do
    throw "catalogue graphs differ from the proved chain inputs"
  unless RdfBased.PropertyListCheck.check premise &&
      RdfBased.ChainCheck.check premise goal &&
      RdfBased.ChainCheck.check premise (d.target "fresh") do
    throw "missing RDF-Based model or consequence on a chain input"
  let some p := Mapping.Checked.read premise | throw "independent premise mapping unavailable"
  let independent := Mapping.Checked.read goal
  if independent.isSome || !Mapping.AssignmentFailureCheck.check goal then
    throw "expected no independent conclusion reading"
  let extra := scope p.axioms goal
  let [(.objectProperty, prop)] := extra | throw "expected one matching object property declaration"
  let some q := readScoped goal extra | throw "scoped conclusion mapping unavailable"
  let xs := p.axioms
  let ys := q.val.axioms
  let [.objectPropertyAssertion _ (.prop pred) (.named _) (.named _)] := ys
    | throw "expected one ground conclusion assertion"
  if prop != pred then throw "declaration did not type the conclusion predicate"
  let entailed := ChainAssertionCheck.check xs ys
  let without := ChainAssertionCheck.check (xs.filter fun a => !chain a) ys
  if !entailed || without then throw "expected entailment requiring the chain axiom"
  if !ChainAssertionCheck.check (xs.reverse ++ xs) (ys ++ ys) then
    throw "axiom presentation changed the result"
  return .object [
    ("independentPremiseMapped", .bool true),
    ("independentConclusionMapped", .bool independent.isSome),
    ("additionalObjectProperty", .string prop.val),
    ("scopedConclusionMapped", .bool true),
    ("scopedChainCheck", .bool entailed),
    ("scopedCheckWithoutChains", .bool without),
    ("standaloneScored", .bool false)]

private def listExample (premise goal : List Triple) : Except String Json := do
  let clean := RedundantListTypesCheck.clean premise
  if (Mapping.Checked.read premise).isSome || !Mapping.ListTypeFailureCheck.check premise then
    throw "expected no independent premise reading"
  let removed := (premise.filter fun t => !clean.contains t).eraseDups
  if removed.length != 7 then throw "expected seven distinct list type triples"
  let some p := Mapping.Checked.read clean | throw "cleaned premise mapping unavailable"
  let some q := Mapping.Checked.read goal | throw "conclusion mapping unavailable"
  if !NumericWitness.check p.axioms then throw "missing consistency witness"
  if !EnumerationOverlapCheck.check p.axioms q.axioms then throw "missing data consequence"
  return .object [
    ("independentPremiseMapped", .bool false),
    ("independentConclusionMapped", .bool true),
    ("removedListTypes", .number (toString removed.length)),
    ("cleanedPremiseMapped", .bool true),
    ("requiredMap", .string "DS.Numeric.Agrees"),
    ("cleanedConsistent", .bool true),
    ("cleanedEntails", .bool true),
    ("standaloneScored", .bool false)]

/-- Read both original graphs under the same Table 5 interpretation.
CP 6, scope and both semantic tests use the same sources and map. -/
private def listReading (premise goal : List Triple) : Except String Json := do
  if !Mapping.ListTypeFailureCheck.check premise then throw "missing narrow exclusion"
  if !Mapping.FirstCheck.numericPairDL .anyObject premise goal then
    throw "missing broad mapping, DL conditions, scope or reasoning witness"
  return .object [
    ("table5First", .string "anyObject"),
    ("excludedIriOrBlank", .bool true),
    ("jointMapScope", .bool true),
    ("dlSourceAndClosure", .bool true),
    ("consistency", .bool true),
    ("positiveEntailment", .bool true),
    ("standaloneScored", .bool false)]

private def observe (c : OwlProbe.Case)
    (test : List Triple → List Triple → Except String Json) : Except String Json := do
  if !(c.normSyntax.contains "RDFXML" && c.types.contains "PositiveEntailmentTest" &&
      c.semantics.contains "DIRECT" && c.species.contains "DL" && c.imports.isEmpty) then
    throw "unexpected test metadata"
  let some p := c.premise | throw "missing premise"
  let some q := c.conclusion | throw "missing conclusion"
  let xs ← OwlProbe.parseDoc "premise" c.iri p
  let ys ← OwlProbe.parseDoc "conclusion" c.iri q
  let row ← test xs ys
  let reversed ← test xs.reverse ys.reverse
  let repeated ← test (xs ++ xs) (ys ++ ys)
  if row != reversed || row != repeated then
    throw "triple presentation changed the result"
  return .object [("id", .string c.id), ("iri", .string c.iri),
    ("result", row), ("reversedAndRepeatedInputsAgree", .bool true)]

def review (catalogue : OwlProbe.Catalog) : IO Unit := do
  for (id,test,tag) in [("New-Feature-ObjectPropertyChain-001",inspect .aunt,"CHAIN-SCOPE"),
      ("New-Feature-ObjectPropertyChain-BJP-003",inspect .recursive,"CHAIN-SCOPE"),
      ("WebOnt-oneOf-004",listExample,"LIST-CLEANUP"),
      ("WebOnt-oneOf-004",listReading,"LIST-READING")] do
    let some c := catalogue.cases.find? (·.id == id)
      | throw (IO.userError s!"Missing case {id}")
    match observe c test with
    | .ok row => IO.println s!"{tag} {row.toString}"
    | .error why => throw (IO.userError s!"{id} {why}")

end OwlScopedReview
