/-
Supplemental OWL 2 RDF-Based comparison on the Functional Syntax
documents outside the normative RDF/XML replay. Prefix tolerance is
reported separately. No success is inferred from a missing model.
-/
import Harness.OwlRdfReplay
import L4Factoidal.OWL.RdfBased.ForwardListDocument
import L4Factoidal.OWL.MappingForwardListInputs

namespace OwlRdfForwardReview
open OwlProbe OwlRdfReplay L4Factoidal.OWL

abbrev Evidence := Sum RdfBased.ForwardCheck.Reason RdfBased.ForwardListCheck.Reason

def label : Evidence → String
  | .inl .functional => "functional values"
  | .inl .range => "range conflict"
  | .inl .fillers => "incompatible fillers"
  | .inl .excluded => "excluded class"
  | .inr .range => "enumeration outside range"
  | .inr .negative => "enumeration with negative assertion"
  | .inr .intersection => "excluded intersection"

def find (doc : Struct.Ontology) : Option Evidence :=
  let base := [RdfBased.ForwardCheck.Reason.functional,.range,.excluded,.fillers]
  let lists := [RdfBased.ForwardListCheck.Reason.range,.negative,.intersection]
  ((base.find? (RdfBased.ForwardCheck.check doc)).map Sum.inl).orElse fun _ =>
    (lists.find? (RdfBased.ForwardListCheck.check doc)).map Sum.inr

def document (text : String) (mode : FS.Prefix.Mode) : Evidence → Bool
  | .inl reason => RdfBased.ForwardCheck.document text mode reason
  | .inr reason => RdfBased.ForwardListCheck.document text mode reason

def sameRows : Evidence → Struct.Ontology → Struct.Ontology → Bool
  | .inl _ => Mapping.ForwardData.Check.sameRows
  | .inr _ => Mapping.ForwardLists.Check.sameRows

open Mapping.ForwardData.Examples Mapping.ForwardLists.Examples in
/-- Regression controls only. Selection of a proof uses find on the
parsed document above and never consults this fixture inventory. -/
private def transcriptions : List (String × Struct.Ontology) :=
  [("functionality-clash",ages),("inconsistent-integer-filler",exclusion ageClass),
   ("inconsistent_datatypes",restrictions dp),("Plus and Minus Zero are Distinct",
   zeros single "+0.0" "-0.0"),("string-integer-clash",wrongRange),
   ("Inconsistent Byte Filler",byteFiller),("Minus Infinity is not in owl:real",infinities),
   ("Different types in Datatype Restrictions and Complement",excluded true),
   ("Inconsistent Data Complement with the Restrictions",excluded false)]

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
        unless kind == "InconsistencyTest" do
          throw (IO.userError s!"Review conflicting premise for {c.id} {kind}")
        unless document text .tolerant reason do
          throw (IO.userError s!"Missing document evidence for {c.id}")
        compare c.id text doc reason
        proved := proved + 1
        if document text .strict reason then strict := strict + 1
        row c kind "inconsistent" (label reason)
      | none => row c kind "unknown" "no proof"
  IO.println s!"RDF-Based forward mapping tasks={total} inconsistent={proved} strictHeaders={strict}"
  unless total == 26 && proved == 9 && strict == 0 do
    throw (IO.userError "Review the RDF-Based forward mapping results")

#eval review
end OwlRdfForwardReview
