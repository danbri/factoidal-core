/-
Supplemental OWL 2 RDF-Based comparison on the Functional Syntax
documents outside the normative RDF/XML replay. Prefix tolerance is
reported separately. No success is inferred from a missing model.
-/
import Harness.OwlRdfReplay
import L4Factoidal.OWL.RdfBased.ForwardListDocument
import L4Factoidal.OWL.MappingForwardListInputs
import L4Factoidal.OWL.MappingForwardFacetInputs

namespace OwlRdfForwardReview
open OwlProbe OwlRdfReplay L4Factoidal.OWL

inductive Evidence where
  | basic (reason : RdfBased.ForwardCheck.Reason)
  | list (reason : RdfBased.ForwardListCheck.Reason)
  | facets
  deriving DecidableEq

def label : Evidence → String
  | .basic .functional => "functional values"
  | .basic .range => "range conflict"
  | .basic .fillers => "incompatible fillers"
  | .basic .excluded => "excluded class"
  | .list .range => "enumeration outside range"
  | .list .negative => "enumeration with negative assertion"
  | .list .intersection => "excluded intersection"
  | .facets => "printed Table 5.7"

def find (doc : Struct.Ontology) : Option Evidence :=
  let base := [RdfBased.ForwardCheck.Reason.functional,.range,.excluded,.fillers]
  let lists := [RdfBased.ForwardListCheck.Reason.range,.negative,.intersection]
  ((base.find? (RdfBased.ForwardCheck.check doc)).map Evidence.basic).orElse fun _ =>
    ((lists.find? (RdfBased.ForwardListCheck.check doc)).map Evidence.list).orElse fun _ =>
      if RdfBased.ForwardFacetCheck.check doc then some .facets else none

def document (text : String) (mode : FS.Prefix.Mode) : Evidence → Bool
  | .basic reason => RdfBased.ForwardCheck.document text mode reason
  | .list reason => RdfBased.ForwardListCheck.document text mode reason
  | .facets => RdfBased.ForwardFacetCheck.document text mode

def sameRows : Evidence → Struct.Ontology → Struct.Ontology → Bool
  | .basic _ => Mapping.ForwardData.Check.sameRows
  | .list _ | .facets => Mapping.ForwardLists.Check.sameRows

open Mapping.ForwardData.Examples Mapping.ForwardLists.Examples Mapping.ForwardFacetInputs in
/-- Regression controls only. Selection of a proof uses find on the
parsed document above and never consults this fixture inventory. -/
private def transcriptions : List (String × Struct.Ontology) :=
  [("functionality-clash",ages),("inconsistent-integer-filler",exclusion ageClass),
   ("inconsistent_datatypes",restrictions dp),("Plus and Minus Zero are Distinct",
   zeros single "+0.0" "-0.0"),("string-integer-clash",wrongRange),
   ("Inconsistent Byte Filler",byteFiller),("Minus Infinity is not in owl:real",infinities),
   ("Different types in Datatype Restrictions and Complement",excluded true),
   ("Inconsistent Data Complement with the Restrictions",excluded false),
   ("consistent-dataproperty-disjointness",consistentDisjoint),
   ("Consistent-dateTime",consistentDate),
   ("Contradicting datatype Restrictions",contradictingLists),
   ("Contradicting-dateTime-restrictions",contradictingDate),
   ("datatype-restriction-min-max-inconsistency",minMax),
   ("Inconsistent Disjoint Dataproperties",inconsistentDisjoint),
   ("Inconsistent String Pattern with Disjoint Dataproperties",patternDisjoint)]

private def compare (id text : String) (doc : Struct.Ontology) (reason : Evidence) : IO Unit := do
  let some (_,ref) := transcriptions.find? (fun pair => pair.1 == id) |
    throw (IO.userError s!"Review new forward result for {id}")
  unless sameRows reason doc ref do
    throw (IO.userError s!"Transcription differs from parsed premise for {id}")
  let line := "Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n"
  let owl := "Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n"
  let control := (text.replace line "").replace owl ""
  let some strict := FS.parseOntology control | throw (IO.userError s!"Unparsed control for {id}")
  unless text != control && document control .strict reason &&
      sameRows reason doc strict do
    throw (IO.userError s!"Redundant-prefix control failed for {id}")

def review : IO Unit := do
  let some catalogue ← readCatalog "../../third_party/testing/owl/all.rdf" |
    throw (IO.userError "Missing OWL catalogue")
  let mut total := 0
  let mut proved := 0
  let mut strict := 0
  let mut disagreements := 0
  IO.println "ROW\tid\ttype\tstatus\toutcome\tevidence\tiri"
  for c in catalogue.cases do
    unless c.semantics.contains "RDF-BASED" && !(c.normSyntax.contains "RDFXML") &&
        reasoning.any c.types.contains do continue
    unless c.normSyntax == ["FUNCTIONAL"] && c.imports.isEmpty do
      throw (IO.userError s!"Review forward mapping eligibility for {c.id}")
    let some text := c.fsPremiseText | throw (IO.userError s!"Missing premise for {c.id}")
    let some doc := FS.parseOntology text | throw (IO.userError s!"Unparsed premise for {c.id}")
    unless FS.Prefix.diagnose text .tolerant == some true do
      throw (IO.userError s!"Unresolved prefix binding for {c.id}")
    let evidence := find doc
    unless evidence == find { doc with axioms := doc.axioms.reverse } &&
        evidence == find { doc with axioms := doc.axioms ++ doc.axioms } do
      throw (IO.userError s!"Presentation changed evidence for {c.id}")
    for kind in reasoning do
      unless c.types.contains kind do continue
      total := total + 1
      match evidence with
      | some reason =>
        unless kind == "InconsistencyTest" || kind == "ConsistencyTest" do
          throw (IO.userError s!"Review conflicting premise for {c.id} {kind}")
        unless document text .tolerant reason do
          throw (IO.userError s!"Missing document evidence for {c.id}")
        compare c.id text doc reason
        proved := proved + 1
        if kind == "ConsistencyTest" then disagreements := disagreements + 1
        if document text .strict reason then strict := strict + 1
        row c kind "inconsistent" (label reason)
      | none => row c kind "unknown" "no proof"
  IO.println s!"RDF-Based forward mapping tasks={total} inconsistent={proved} disagreements={disagreements} strictHeaders={strict}"
  unless total == 26 && proved == 16 && disagreements == 2 && strict == 0 do
    throw (IO.userError "Review the RDF-Based forward mapping results")

#eval review
end OwlRdfForwardReview
