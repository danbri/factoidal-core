/-
The scope of the non-OWL operations in the semantic review. Dates refer
to the documents used for comparison. Fixture revisions and measured
totals belong to each test run. CoreTests checks the edition selectors
against the implementation without pulling the engines into this module.
-/
import L4Factoidal.JSON.Value

namespace L4Factoidal.Standards
open L4Factoidal.JSON

/-- Paired edition selectors for the RDF and SPARQL families. -/
inductive Version where
  | v11 | v12
  deriving DecidableEq, Repr

def Version.label : Version → String
  | .v11 => "1.1"
  | .v12 => "1.2"

inductive Support where
  | unsupported | partialSupport | implemented
  deriving DecidableEq, Repr

def Support.label : Support → String
  | .unsupported => "unsupported"
  | .partialSupport => "partial"
  | .implemented => "implemented"

/-- Support describes the named feature alone. Keep required entries
separate from caller choices and defaults, including empty subsets. -/
inductive Setting where
  | choice (name : String) (values : List String) (initial : String)
  | many (name : String) (values initial : List String)
  | required (name : String) (values : List String)

structure Feature where
  standard : String
  version : String
  feature : String
  specification : String
  support : Support
  options : List Setting
  evidence : List String
  limits : String

private def strings (xs : List String) := Json.array (xs.map .string)

def Setting.json (s : Setting) : Json :=
  let field := fun (name kind : String) (values : List String) (d : Json) =>
    Json.object [("name", .string name), ("kind", .string kind),
      ("values", strings values), ("default", d)]
  match s with
  | .choice n vs d => field n "choice" vs (.string d)
  | .many n vs ds => field n "multiple" vs (strings ds)
  | .required n vs => field n "required" vs .null

def Feature.json (f : Feature) : Json :=
  .object [("standard", .string f.standard), ("version", .string f.version),
    ("feature", .string f.feature), ("specification", .string f.specification),
    ("support", .string f.support.label), ("options", .array (f.options.map Setting.json)),
    ("evidence", .array (f.evidence.map .string)), ("limits", .string f.limits)]

private def tr (path : String) := "https://www.w3.org/TR/" ++ path ++ "/"

private def rdfSemantics : Version → String
  | .v11 => tr "2014/REC-rdf11-mt-20140225"
  | .v12 => tr "2026/CRD-rdf12-semantics-20261210"

private def rdfsSchema : Version → String
  | .v11 => tr "2014/REC-rdf-schema-20140225"
  | .v12 => tr "2026/WD-rdf12-schema-20261112"

def rdfParserDefault := Version.v11
def sparqlParserDefault := Version.v11
def ebvDefault := Version.v12

/-- Exact IRI spellings so a client need not know any prefix bindings. -/
private def xsd (localName : String) := "http://www.w3.org/2001/XMLSchema#" ++ localName
private def rdf (localName : String) := "http://www.w3.org/1999/02/22-rdf-syntax-ns#" ++ localName

def mandatory : Version → List String
  | .v11 => [xsd "string", rdf "langString"]
  | .v12 => [xsd "string", rdf "langString", rdf "dirLangString"]

def manifestDatatypes (v : Version) : List String :=
  [xsd "string", rdf "langString", xsd "integer", xsd "int", xsd "decimal", xsd "boolean",
    rdf "XMLLiteral", xsd "double", xsd "float", rdf "JSON"] ++
  (if v = .v12 then [rdf "dirLangString"] else [])

private def rdfFeatures (v : Version) : List Feature :=
  let ver := v.label
  let spec := rdfSemantics v
  let evidence := if v = .v11 then ["RDF.Edition.rdfClosure11_sound"]
                  else ["RDF.Spec12.rdf_entails", "RDF.Spec12.rdf_inconsistent"]
  let names : Setting := .many "mf:recognizedDatatypes" (manifestDatatypes v) []
  let required : Setting := .required "mandatoryDatatypes" (mandatory v)
  let charSpec := if v = .v11 then "XML 1.0" else "XML 1.1"
  let limit := if v = .v11 then "Closure soundness on admitted graphs. No general completeness result."
    else "Positive answers proved for the mandatory map. No general completeness result."
  [⟨"RDF", ver, "syntax", if v = .v11 then tr "2014/REC-rdf11-concepts-20140225"
      else tr "2026/CRD-rdf12-concepts-20261115", .partialSupport,
    [.choice "Syntax.Mode" ["1.1", "1.2"] rdfParserDefault.label],
    ["Syntax.parseNTriples", "Syntax.parseNQuads", "Syntax.parseTurtle", "Syntax.parseTriG"],
    if v = .v11 then "Triple terms are excluded. The reader can accept en--ltr as a single tag but the writer rejects it."
    else "Supports triple terms and directional language strings. Legacy RDF-star syntax is excluded."⟩,
   ⟨"RDF", ver, "simple", spec, .implemented, [],
    [if v = .v11 then "RDF.Spec12.edition11_simple" else "RDF.Spec12.edition12_simple"],
    "Exact for finite graphs in the selected syntax. The API ignores the datatype list."⟩,
   ⟨"RDF", ver, "D", spec, .partialSupport, [names],
    [if v = .v11 then "RDF.Spec11.stringClash11_unsat" else "RDF.Spec12.stringOnly_iff"],
    "The xsd:string character test uses " ++ charSpec ++
    ". Lexical and value checks differ in coverage. The manifest selects D when simple recognises datatypes."⟩,
   ⟨"RDF", ver, "RDF", spec, .partialSupport, [required, names], evidence, limit⟩,
   ⟨"RDFS", ver, "RDFS", rdfsSchema v, .partialSupport, [required, names],
    [spec, if v = .v11 then "RDF.Edition.rdfsClosure11_sound" else "RDF.Spec12.rdfs_entails"], limit⟩,
   ⟨"RDFS", ver, "RDFS-Plus", spec, .partialSupport, [required, names],
    ["RDF.Edition.closure"], "Local extension with owl:sameAs. The link covers only the RDFS base."⟩]

private def sparqlFeatures (v : Version) : List Feature :=
  let parser : Setting := .choice "SparqlVersion" ["1.1", "1.2"] sparqlParserDefault.label
  let ebv : Setting := .choice "EvalEnv.ebvVersion" ["1.1", "1.2"] ebvDefault.label
  [⟨"SPARQL", v.label, "Query", if v = .v11 then tr "2013/REC-sparql11-query-20130321"
      else tr "2026/WD-sparql12-query-20261211", .partialSupport, [parser, ebv],
    ["SPARQL.parseSparql", "SPARQL.ebvFor_filter", "SPARQL.ParserTests"] ++
      (if v = .v11 then ["SPARQL.BagRefinement.join_spec", "SPARQL.BagRefinement.hashJoin_spec"] else []),
    "Parser and effective boolean value editions are independent. The query harness aligns them. Selected operator proofs."⟩,
   ⟨"SPARQL", v.label, "Update", if v = .v11 then tr "2013/REC-sparql11-update-20130321"
      else tr "2026/WD-sparql12-update-20261125", .partialSupport, [parser],
    ["SPARQL.parseSparqlUpdate"], "The parser switch selects syntax. The semantics gate runs the 1.1 Update manifest."⟩]

private def shacl2017 := tr "2017/REC-shacl-20170720"

def severityDefault := ["Violation", "Warning", "Info"]

inductive ShaclVersion where
  | rec2017 | v12
  deriving DecidableEq, Repr

private def shaclFeatures (v : ShaclVersion) : List Feature :=
  let ver := if v = .v12 then "1.2" else "2017"
  let policy : Setting := .many "ValidationConfig.disallowed"
    ["Violation", "Warning", "Info", "Trace", "Debug", "custom IRI"] severityDefault
  let limits := "Shared validator without a strict edition switch. Both suites use RDF 1.2 Turtle. Shape nesting is bounded."
  [⟨"SHACL", ver, "Core", if v = .v12 then tr "2026/WD-shacl12-core-20261204" else shacl2017,
    .partialSupport, [policy], ["SHACL.validate", "SHACL.evalPath_iff", "SHACL.evalPathIx_iff"],
    limits⟩,
   ⟨"SHACL", ver, "SPARQL", if v = .v12 then tr "2026/WD-shacl12-sparql-20261119" else shacl2017,
    .partialSupport, [policy], ["SHACL.validateWithSparql"], limits⟩]

private def noSwitch (standard version ref : String) : Feature :=
  ⟨standard, version, "edition selector", tr ref, .unsupported, [], [],
    "There is no dedicated selector for this edition. Later modes may accept individual documents."⟩

def coreFeatures : List Feature :=
  [noSwitch "RDF" "1.0" "2004/REC-rdf-mt-20040210",
   noSwitch "RDFS" "1.0" "2004/REC-rdf-schema-20040210",
   noSwitch "SPARQL" "1.0" "2008/REC-rdf-sparql-query-20080115"] ++
  rdfFeatures .v11 ++ rdfFeatures .v12 ++ sparqlFeatures .v11 ++ sparqlFeatures .v12 ++
  shaclFeatures .rec2017 ++ shaclFeatures .v12 ++
  [⟨"SPARQL", "1.1", "Entailment Regimes", tr "2013/REC-sparql11-entailment-20130321",
    .partialSupport, [.many "sd:entailmentRegime" ["D", "RDF", "RDFS", "OWL-Direct", "OWL-RDF-Based", "RIF"] []],
    ["Harness.runQueryEvaluation"],
    "Both OWL choices use RL closure and the OWL query path. A score here cannot certify the two OWL semantics separately."⟩,
   ⟨"SHACL", "1.2", "Node Expressions", tr "2026/WD-shacl12-node-expr-20261116",
    .partialSupport, [], ["SHACL.validateFull"], "Requires the node expression evaluator. Core alone uses constants."⟩,
   ⟨"SHACL-AF", "2017", "SPARQL-based targets", tr "2017/NOTE-shacl-af-20170608",
    .unsupported, [], ["SHACL.sparqlFeaturesUsed"], "ShapesGraph.unsupported records sh:target."⟩,
   ⟨"SPARQL", "1.2", "Rules", "https://w3c.github.io/data-shapes/sparql12-rl/",
    .partialSupport, [], ["SPARQLRL.inferText", "SPARQLRL.Checked.evalGraph_success"],
    "Editor’s draft at data-shapes fe4eed4, 27 October 2026. IMPORTS needs a loader."⟩]

def coreCapabilities : Json := .array (coreFeatures.map Feature.json)

/-- Each public key selects at most one record. -/
theorem unique_keys :
    (coreFeatures.map fun f => (f.standard, f.version, f.feature)).Nodup := by decide

def Setting.validDefault : Setting → Bool
  | .choice _ vs d => vs.contains d
  | .many _ vs ds => ds.all vs.contains
  | .required _ _ => true

theorem valid_defaults : coreFeatures.all (fun f => f.options.all Setting.validDefault) = true := by decide

#print axioms unique_keys
#print axioms valid_defaults

end L4Factoidal.Standards
