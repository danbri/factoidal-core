/-
Check the advertised switches against the actual public functions.
The catalogue itself needs no dependency on any parser or engine.
-/
import L4Factoidal.Standards.Core
import L4Factoidal.RDF.Edition
import L4Factoidal.Syntax.NQuads
import L4Factoidal.Syntax.TriG
import L4Factoidal.SPARQL.UpdateParser
import L4Factoidal.SHACL.Report

namespace L4Factoidal.Standards
open L4Factoidal.RDF L4Factoidal.Syntax L4Factoidal.SPARQL L4Factoidal.SHACL

def Version.syntaxMode : Version → Mode
  | .v11 => .rdf11
  | .v12 => .rdf12

def Version.edition : Version → RDF.Edition
  | .v11 => .v11
  | .v12 => .v12

def Version.parser : Version → SparqlVersion
  | .v11 => .v11
  | .v12 => .v12

def Version.ebv : Version → EbvVersion
  | .v11 => .v11
  | .v12 => .v12

/-- Adding an executable regime creates a new obligation here. -/
theorem advertised (v : Version) (r : Regime) :
    coreFeatures.any (fun f => f.feature == r.name && f.version == v.label &&
      f.support != .unsupported) = true := by
  cases v <;> cases r <;> decide

/-- The required names and the optional manifest vocabulary are separate. -/
theorem mandatory_agrees (v : Version) (r : Regime) :
    (v.edition.datatypes r []).map Subtype.val =
      (match r with
       | .simple | .d => []
       | .rdf | .rdfs | .rdfsPlus => mandatory v) := by
  cases v <;> cases r <;> rfl

theorem manifest_agrees (v : Version) :
    manifestDatatypes v =
      (modelledDatatypes ++ if v = .v12 then [rdfDirLangString] else []).map Subtype.val := by
  cases v <;> rfl

theorem rdf_defaults (s : String) (base : Option String) :
    parseNTriples s = parseNTriples s rdfParserDefault.syntaxMode ∧
    parseNQuads s = parseNQuads s rdfParserDefault.syntaxMode ∧
    parseTurtle s base = parseTurtle s base rdfParserDefault.syntaxMode ∧
    parseTriG s base = parseTriG s base rdfParserDefault.syntaxMode :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem sparql_defaults (s : String) (base : Option String) :
    parseSparql s base = parseSparql s base sparqlParserDefault.parser ∧
    parseSparqlUpdate s base = parseSparqlUpdate s base sparqlParserDefault.parser ∧
    emptyEnv.ebvVersion = ebvDefault.ebv :=
  ⟨rfl, rfl, rfl⟩

/-- Severity choices affect conformance independently of which report
fields are compared by a test runner. -/
theorem severity_agrees :
    (({} : ValidationConfig).toEnv.disallowed.map fun s => (severityToIri s).val) =
      severityDefault.map (fun s => "http://www.w3.org/ns/shacl#" ++ s) := rfl

private def dirText := "<urn:s> <urn:p> \"text\"@en--ltr ."
private def nestedText := "<urn:s> <urn:p> <<( <urn:a> <urn:b> <urn:c> )>> ."
private def parsedLiteral (v : Version) : Option WfLiteral := do
  let [t] ← (parseNTriples dirText v.syntaxMode).toOption | none
  let .literal l := t.o | none
  return l

private def queryText := "ASK { ?s ?p <<( ?x ?y ?z )>> }"
private def updateText := "INSERT DATA { <urn:s> <urn:p> <<( _:b <urn:q> 1 )>> }"
private def malformed : EvalResult :=
  .term (.literal ⟨⟨"maybe", xsdBoolean, none, none⟩, rfl⟩)

-- In 1.1 even the permissive reader must not infer a direction (#986).
#guard (parsedLiteral .v11).all (fun l => l.val.direction == none)
#guard !(langTagWritable .rdf11 "en--ltr")
#guard parsedLiteral .v12 == some (Literal.dirLangString "text" "en" .ltr)
#guard (parseNTriples nestedText).toOption.isNone
#guard (parseNTriples nestedText Version.v12.syntaxMode).toOption.isSome
#guard (parseSparql queryText).toOption.isNone
#guard (parseSparql queryText none Version.v12.parser).toOption.isSome
#guard (parseSparqlUpdate updateText).toOption.isNone
#guard (parseSparqlUpdate updateText none Version.v12.parser).toOption.isSome
#guard ebvFor Version.v11.ebv malformed == some false
#guard ebvFor Version.v12.ebv malformed == none
#guard !(decodeShapesGraph [⟨.bnode "s", shTarget, .bnode "target"⟩]).unsupported.isEmpty

#print axioms advertised
#print axioms mandatory_agrees
#print axioms manifest_agrees
#print axioms rdf_defaults
#print axioms sparql_defaults
#print axioms severity_agrees

end L4Factoidal.Standards
