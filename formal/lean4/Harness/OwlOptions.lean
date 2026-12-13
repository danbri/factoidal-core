/-
A single catalogue of the probe's entry points and switches. The same
data is used by argument validation and the machine-readable report.
The 2009 test repository is evidence for work on the 2012 second edition,
not an independent selector for an earlier semantics.
-/
import L4Factoidal.OWL.Conformance
import L4Factoidal.Standards.Core

namespace Harness.OwlOptions
open L4Factoidal.OWL.Conformance L4Factoidal.JSON

inductive Operation where
  | reasoning | checked | species | profiles | rdfBased | functional | srl
  | timing | trace | census
  deriving DecidableEq, Repr

inductive Arg where
  | flag | positive | natural | text | edition
  deriving DecidableEq, Repr

structure Switch where
  name : String
  arg : Arg
  purpose : String
  selectOp : Option Operation := none
  applicable : List Operation := []
  initial : Option String := none

def switches : List Switch := [
  ⟨"--owl-version", .edition, "W3C edition year", none, [], some "2012"⟩,
  ⟨"--dir", .text, "OWL catalogue directory", none, [], some "../../third_party/testing/owl"⟩,
  ⟨"--case", .text, "Limit to this identifier, repeatable", none, [], none⟩,
  ⟨"-v", .flag, "Verbose diagnostics", none, [.reasoning,.species,.profiles,.rdfBased,.functional,.srl], none⟩,
  ⟨"--species", .flag, "Check OWL 2 DL document restrictions", some .species, [], none⟩,
  ⟨"--syntax", .flag, "Alias for --species", some .species, [], none⟩,
  ⟨"--profile-id", .flag, "Test EL, QL and RL membership independently", some .profiles, [], none⟩,
  ⟨"--checked-direct", .flag, "Replay the public Direct API for DIRECT and DL units",
    some .checked, [], none⟩,
  ⟨"--checked-fuel", .natural, "Public model search and certificate budget",
    none, [.checked], some "20000"⟩,
  ⟨"--dl", .flag, "Materialisation and bounded refutation in the experimental probe",
    none, [.reasoning,.functional,.trace], none⟩,
  ⟨"--rl-refute", .flag, "RL closure with bounded refutation", none, [.reasoning,.functional,.trace], none⟩,
  ⟨"--rdf-based", .flag, "RDF-Based rules and a separate balanced-pair diagnostic",
    some .rdfBased, [], none⟩,
  ⟨"--fs-input", .flag, "Compare functional-style and RDF/XML input", some .functional, [], none⟩,
  ⟨"--cap-ms", .positive, "Wall clock limit per closure in milliseconds", none,
    [.reasoning,.functional,.rdfBased,.trace,.census], some "30000"⟩,
  ⟨"--refute-ms", .positive, "Wall clock limit per refuter call in milliseconds",
    none, [.reasoning,.functional,.rdfBased], some "20000"⟩,
  ⟨"--refute-budget", .positive, "Tableau search budget", none,
    [.reasoning,.functional,.rdfBased,.trace,.census], some "64"⟩,
  ⟨"--slow-ms", .natural, "Report slow units, zero disables", none, [.reasoning,.functional], some "0"⟩,
  ⟨"--strict-match", .flag, "One assignment to the conclusion", none,
    [.reasoning,.functional,.rdfBased], some "true"⟩,
  ⟨"--wildcard-match", .flag, "Historical per-triple wildcard diagnostic, unsuitable for scoring",
    none, [.reasoning,.functional,.rdfBased], none⟩,
  ⟨"--srl-diff", .flag, "Compare SPARQL-RL with native closure", some .srl, [], none⟩,
  ⟨"--srl-max", .natural, "Maximum premise triples", none, [.srl], some "5000"⟩,
  ⟨"--profile", .flag, "Time closure rounds", some .timing, [], none⟩,
  ⟨"--rounds", .positive, "Round limit for diagnostics", none, [.timing,.trace], some "3"⟩,
  ⟨"--indexed-only", .flag, "Time the indexed engine alone", none, [.timing], none⟩,
  ⟨"--trace", .flag, "Trace selected tableau states", some .trace, [], none⟩,
  ⟨"--tbox-census", .flag, "Count tableau work", some .census, [], none⟩]

def supported (ed : Edition) : Bool := ed == .owl2012

theorem supported_iff (e : Edition) : supported e = true ↔ e = .owl2012 := by
  cases e <;> decide

private def checkValue (s : Switch) (v : String) : Except String Unit := do
  let ok := match s.arg with
    | .flag => true
    | .positive => (v.toNat?.getD 0) > 0
    | .natural => v.toNat?.isSome
    | .text => !v.isEmpty && !v.startsWith "-"
    | .edition => supportedEditions.contains v
  unless ok do throw s!"Invalid or unsupported value for {s.name} ({v})"
where
  supportedEditions := ([Edition.owl2004,.owl2009,.owl2012].filter supported).map Edition.year

structure Selection where
  seen : List Switch := []
  files : List String := []
  values : List (String × String) := []

def Selection.has (s : Selection) (name : String) : Bool := s.seen.any (·.name == name)
def Selection.arg? (s : Selection) (name : String) : Option String := s.values.lookup name

def Selection.operation (s : Selection) : Operation :=
  (s.seen.filterMap (·.selectOp)).headD .reasoning

private def scan : List String → Selection → Except String Selection
  | [], s => .ok s
  | a :: rest, s => do
    if a.startsWith "-" then
      let some flag := switches.find? (·.name == a) | throw s!"Unknown switch {a}"
      if a != "--case" && s.seen.any (·.name == a) then throw s!"Repeated switch {a}"
      if a == "--dir" && (s.arg? "--dir").isSome then throw "Multiple catalogue directories"
      let s' := {s with seen := flag :: s.seen}
      if flag.arg == .flag then scan rest s'
      else
        match rest with
        | [] => throw s!"Missing value for {a}"
        | v :: more => checkValue flag v *> scan more {s' with values := (a,v) :: s.values}
    else if a.endsWith ".rdf" then
      if s.files.contains a then throw s!"Repeated catalogue {a}"
      scan rest {s with files := a :: s.files}
    else
      if (s.arg? "--dir").isSome || a.isEmpty then throw s!"Unexpected argument {a}"
      scan rest {s with values := ("--dir",a) :: s.values}

/-- Reject incompatible modes before the existing dispatcher can silently
choose one. A checked run uses one catalogue to avoid double counting. -/
def parse (args : List String) : Except String Selection := do
  let s ← scan args {}
  let ops := s.seen.filterMap (·.selectOp)
  if ops.length > 1 then throw "Select one probe operation"
  let op := ops.headD .reasoning
  let has := fun n => s.seen.any (·.name == n)
  if has "--dl" && has "--rl-refute" then throw "Select one reasoning algorithm"
  if has "--strict-match" && has "--wildcard-match" then throw "Select one matching algorithm"
  if op == .checked && s.files.length > 1 then throw "Checked Direct runs use one catalogue"
  for sw in s.seen do
    unless sw.applicable.isEmpty || sw.applicable.contains op do
      throw s!"{sw.name} does not apply to the selected operation"
  if (op == .reasoning || op == .functional) && !(has "--dl" || has "--rl-refute") &&
      (has "--refute-budget" || has "--refute-ms") then
    throw "Refuter limits require a refuter"
  if (op == .timing || op == .trace) && !has "--case" then
    throw "Select a case for timing or tracing"
  return s

def validate (args : List String) : Except String Operation :=
  (parse args).map Selection.operation

#guard (validate ["--dl", "--refute-ms", "3000", "all.rdf"]).toOption == some .reasoning
#guard (validate ["--owl-version", "2012", "--checked-direct"]).toOption == some .checked
#guard (validate ["--owl-version", "2009"]).toOption == none
#guard (validate ["--species", "--dl"]).toOption == none
#guard (validate ["--checked-direct", "--wildcard-match"]).toOption == none
#guard (validate ["--profile-id", "--syntax"]).toOption == none
#guard (validate ["--checked-direct", "--checked-fuel", "x"]).toOption == none
#guard (validate ["--dl", "--refute-ms"]).toOption == none
#guard (validate ["--bogus"]).toOption == none
#guard (validate ["all.rdf","all.rdf"]).toOption == none
#guard (validate ["--case","A","--case","B"]).toOption == some .reasoning

def Operation.label : Operation → String
  | .reasoning => "reasoning" | .checked => "checkedDirect" | .species => "species"
  | .profiles => "profiles" | .rdfBased => "rdfBased" | .functional => "functional"
  | .srl => "differential" | .timing => "timing" | .trace => "trace" | .census => "census"

private def Arg.label : Arg → String
  | .flag => "flag" | .positive => "positive integer" | .natural => "natural number"
  | .text => "text" | .edition => "edition year"

private def strings (xs : List String) := Json.array (xs.map .string)

private def Switch.json (s : Switch) : Json := .object [
  ("name", .string s.name), ("argument", .string s.arg.label), ("purpose", .string s.purpose),
  ("selects", (s.selectOp.map fun o => Json.string o.label).getD .null),
  ("appliesTo", if s.applicable.isEmpty then .null else strings (s.applicable.map Operation.label)),
  ("default", (s.initial.map Json.string).getD .null), ("repeatable", .bool (s.name == "--case"))]

private def editionJson (e : Edition) : Json :=
  let doc := match e with
    | .owl2004 => "2004/REC-owl-test-20040210"
    | .owl2009 => "2009/REC-owl2-conformance-20091027"
    | .owl2012 => "2012/REC-owl2-conformance-20121211"
  .object [("year", .string e.year), ("languages", strings (e.languages.map Language.name)),
    ("reference", .string ("https://www.w3.org/TR/" ++ doc ++ "/")),
    ("selectable", .bool (supported e)), ("support", .string (if supported e then "partial" else "unsupported"))]

private def checkerJson (c : Checker) : Json :=
  let name : Language := match c with
    | .dl => .dl | .full => .full | .el => .el | .ql => .ql | .rl => .rl
  .object [("class", .string name.name), ("requiredInput", .string c.input.name),
    ("fullConformanceEstablished", .bool false)]

private def implementation (mode status limits : String) : Json :=
  .object [("mode", .string mode), ("support", .string status), ("limits", .string limits)]

/-- The switches and selectable editions come from the parser itself.
The checker rows describe normative input obligations, not product claims. -/
def capabilities (closureFuel rbRounds certMs : Nat) : Json := .object [
  ("core", L4Factoidal.Standards.coreCapabilities),
  ("owl", .object [
    ("editions", .array ([Edition.owl2004,.owl2009,.owl2012].map editionJson)),
    ("owl2Checkers", .array ([Checker.full,.dl,.el,.ql,.rl].map checkerJson)),
    ("conformance", .object [
      ("requiredSyntax", .string "RDF/XML"), ("complete", .bool false),
      ("mandatoryErrors", strings ["parse failure","unsupported datatype","lexical limit","computation failure"]),
      ("datatypeMap", .string "No complete OWL 2 datatype map or lexical limits established. The checked Direct fragment has no logical datatype axioms."),
      ("unknownPolicy", .string "Checked API null is inconclusive. It does not distinguish all W3C mandatory errors yet.")]),
    ("semantics", strings [Semantics.direct.tag, Semantics.rdfBased.tag]),
    ("tasks", strings (tasks.map Task.tag)),
    ("checkedAnswers", strings ["true", "false", "unknown", "error"]),
    ("implementations", .array [
      implementation "--species" "partial" "OWL 2 DL document restrictions from RDF graphs",
      implementation "--profile-id" "partial" "Independent EL, QL and RL syntax checks on loaded documents",
      implementation "--checked-direct" "partial" "Theorem-backed answers for admitted atomic graphs. Other cases can return unknown.",
      implementation "(default)" "partial" "OWL 2 RL rules. Absence of a clash or consequence supplies no model.",
      implementation "--rl-refute" "experimental" "RL plus bounded tableau fallback",
      implementation "--dl" "experimental" "Materialisation and bounded refutation. A score is not a Direct Semantics proof.",
      implementation "--rdf-based" "partial" "RDF-Based rule derivations. Balanced refutation is a separate diagnostic.",
      implementation "--fs-input" "diagnostic" "Cross-check functional syntax and RDF/XML",
      implementation "EL or QL specialised entailment" "unsupported" "Profile membership only"]),
    ("documents", .array [
      implementation "RDF/XML" "partial" "Required exchange syntax. Local premise imports only.",
      implementation "Functional-Style" "partial" "Conversion to RDF and structural profile checks",
      implementation "OWL/XML" "partial" "Fallback reader. No OWL/XML documents in the vendored cases."]),
    ("fixedLimits", .object [("closureFuel", .number (toString closureFuel)),
      ("rdfBasedRounds", .number (toString rbRounds)), ("certificateMs", .number (toString certMs))]),
    ("introspection", .string "--capabilities"),
    ("usage", .string "Use --capabilities alone. Otherwise choose one operation and optional .rdf catalogue names. Checked Direct accepts one catalogue. Null appliesTo means unrestricted."),
    ("switches", .array (switches.map Switch.json))])]

#guard (switches.map (·.name)).eraseDups.length == switches.length
#guard (validate ["--trace"]).toOption == none
#guard (validate ["--case","a","--trace"]).toOption == some .trace

end Harness.OwlOptions
