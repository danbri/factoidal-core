/-
Harness.OwlProbe — run the Lean OWL 2 RL/RDF closure against the real
W3C OWL 2 test corpus, and MEASURE it. Census first, then scores.

## What changed on 2026-08-22

The first version of this probe was a census only: it found that the
corpus is RDF/XML from top to bottom (catalogs AND the premise /
conclusion ontologies, which sit as escaped RDF/XML inside
`test:rdfXmlPremiseOntology` / `test:rdfXmlConclusionOntology` string
literals) and that the Lean tree had no RDF/XML-to-triples mapping. That
statement is now FALSE: `L4Factoidal/Syntax/RdfXml.lean` implements
RDF 1.1 XML Syntax §7 (`RdfXml.parseRdfXml : String → Option String →
Except ParseError Graph`). This file therefore feeds every case whose
ontologies are in RDF/XML to `OWL.RL.closure` / `OWL.RL.detectClash`
and judges it. The census is kept (it is what the runnable count is
measured against).

## The unit of scoring, and why it matches the F* runner

`bin/owl-runner/owl_runner.ml` does NOT score a `test:TestCase` once.
It runs every case once PER TEST TYPE it is typed with
(PositiveEntailmentTest, NegativeEntailmentTest, ConsistencyTest,
InconsistencyTest — a case is often typed with two or three of these)
and prints one score line per type. `ProfileIdentificationTest` is only
TALLIED by the F* runner: no profile checker is run, the RL / EL / QL
profile catalogs are simply fed to the same four judges. The F* figures
in `docs/test-results/latest.json` are the SUMS of those per-type runs
on a catalog (profile-QL: 20 PE + 3 NE + 58 Cons + 6 Inc = 87).

This probe scores the same unit — a (case, test type) pair — so its
denominators are comparable with the F* lines; it prints the per-type
lines as well as the per-catalog sum. Cases in the catalog that carry
none of the four types (ProfileIdentificationTest-only cases, and the
syntax-only `rdfXmlInputOntology` cases) contribute NO unit, exactly as
in the F* runner, and are counted in the diagnostics line instead.

## Three regimes, and why the score lines stay apart

`--dl` = RL closure + one class-expression materialisation pass +
the tableau refuter. Default = the RL closure alone. `--rl-refute`
(2026-09-04) = the RL closure with the refuter as a FALLBACK and no
materialisation pass.

The refutation fallback is NOT put inside the RL closure, and this is
a decision, not an accident. The OWL 2 RL profile's guarantee is that
its closure is a sound consequence operator, complete for the
RL-restricted fragment. A tableau refutation of
`premise union not-conclusion` is a different decision procedure with
a different completeness claim. A single number that mixes them makes
neither claim statable. So a run with the refuter on prints TWO score
lines — `[closure alone]` and `[closure or refutation]` — and prints
`DECIDED-BY-REFUTER` for every unit they disagree on, so the split is
readable per unit and not only in a document.
`docs/designissues/2026-09-04-owl-rl-resplit.md` records the judgement.

## The four judgements (reproduced from the F* runner, not invented)

Premise base IRI = the case IRI (`rdf:about` of the TestCase), as the
F* runner does (`let base = info.iri`).

* PositiveEntailmentTest — every conclusion triple must appear in the
  RL closure of the premise. The match is the F* runner's RELAXED rule
  (`triple_matches`): a blank node in the conclusion matches ANY term
  at that position (the existential reading the corpus uses for
  `<owl:Ontology/>`), the predicate must be equal, a non-blank subject
  / object must be term-equal (`Term.eqb`: strict on IRIs, XMLLiteral
  c14n on literals). `RDF/Isomorphism.lean` is NOT used here on
  purpose: entailment of a conclusion is subgraph containment modulo
  blank nodes, not graph equality, and the F* runner's rule is the one
  its scores were produced with. One F* refinement is NOT ported and
  is named as a gap when it bites: datatype VALUE equality on literals
  (`XSD_Facets.term_provably_equal`, so `"1"^^xsd:int` vs
  `"1"^^xsd:integer` differ here). The PE-via-refutation fallback
  through the DL tableau IS ported (2026-09-04): under `--dl` and
  under `--rl-refute` a conclusion the containment check misses is
  then tried against the conformance relation itself,
  `Ont(d1) union not-Ont(d2)` unsatisfiable, through
  `OWL.Refute.negationGoals` and `tableauConsistent` — see
  `refuteEntailsWhy` below and
  `docs/designissues/2026-09-04-owl-b1-class-expression-structure.md`.
  DIRECT-only cases (test:semantics DIRECT
  without RDF-BASED) drop conclusion triples whose predicate the
  conclusion graph itself declares an `owl:AnnotationProperty` /
  `owl:OntologyProperty` (port of `OWL_DirectMapping_Filter`).
The clash decision the three judges below consult is
`OWL.RL.detectClashPlusI` (2026-09-07): the seventeen OWL 2 RL table
rows OR the three sound extension rows (dt-range, bottom-property,
cls-svf-bot) that `OWL.Closure.fsti`'s `is_inconsistent` checks (10),
(11) and (12) already gave the F* RL regime.
`RLTheorems.detectClashPlus_sound` proves a `true` verdict is a real
`Clash` or a real `ExtClash`. See
`docs/designissues/2026-09-07-lean-owl-corpus-gap.md`.

* NegativeEntailmentTest — PASS iff at least one triple of the
  `rdfXmlNonConclusionOntology` is MISSING from the closure. An absence
  verdict on a closure that hit the budget is a FAIL here (F* #326:
  "unsupported / cap-escape"), never a PASS.
* ConsistencyTest — PASS iff `detectClash` is false on the closure;
  same budget rule as above.
* InconsistencyTest — PASS iff `detectClash` is true on the closure. A
  clash found on a truncated closure is still a real clash
  (`RLTheorems.detectClash_sound`), so it passes; no clash on a
  truncated closure is a FAIL. A case whose test:semantics is RDF-BASED
  only (no DIRECT) is a SKIP, as in the F* runner (Direct Semantics is
  what both engines implement).
* owl:imports — the catalog links each importing case to wrapper nodes
  (`test:importedOntology` → an `owl:Thing` carrying
  `test:importedOntologyIRI` + `test:rdfXmlInputOntology`). Port of
  `load_imports_into_premise`: an import is merged only once the
  premise graph so far asserts `_ owl:imports <that IRI>`, iterated to
  a fixpoint, candidates restricted to the case's own links.

Functional-syntax-only cases (`test:fsPremiseOntology` with
`test:normativeSyntax FUNCTIONAL`, no RDF/XML premise) go through the
Functional Syntax reader. Only unread inputs are unsupported. The census
describes the input syntax separately from the scored outcomes.

An RDF/XML premise or conclusion that does not parse is a FAIL with the
parser's message — that is a finding about the parser, not a skip.

## Budget and engine

The closure is the library's indexed SEMI-NAIVE engine `OWL.RL.stepSNI`
(`RLClosureIndexed.lean` Section 11; until 2026-10-13 the naive indexed
round `OWL.RL.stepI`), iterated here round by round in `IO` (same
stopping rule as `OWL.RL.closure`: stop when the size does not change)
so that a wall-clock deadline can be checked inside a round. The
semi-naive engine computes the same list as the specification-level
`OWL.RL.closure` at every fuel (`RLClosureIndexed.indexedClosureSN_eq`,
a proved list equality), so the scores below are scores of the
specification engine; the index and the delta terms only change the
wall clock. The F*
runner uses fuel 100 and a per-test SIGALRM cap; this probe uses fuel
100 and `--cap-ms` (default 30000) per closure. Every cap hit is
counted in the diagnostics line and scores as a FAIL for any
absence-shaped verdict.

`--profile --case <id>` runs the LIST engine row by row with timing
(the measurement that motivated the index), then the indexed round on
the same input, and checks the two rounds produced the same list.

## Output grammar

    <catalog> <TestType>: N pass, N fail, N skip, N unsupported (out of N)
    <catalog>: N pass, N fail, N skip, N unsupported (out of N)
    HARNESS-DIAG-OWL <catalog>: cases=N units=N triples_parsed=N
        closure_rounds=N clashes=N cap_hits=N parse_failures=N wall_ms=N
    TOTAL: ...

FAIL lines carry a cause tag (`parser:`, `closure-gap:`, `clash:`,
`cap:`, `harness:`) and are grouped by tag at the end of each catalog.

After the FAIL-GROUP lines of each catalog (and after the per-catalog
lines of `--rdf-based`), and once more for the TOTAL, the probe prints
BREAKDOWN lines (added 2026-10-10, reporting only; see
`breakdownLines`). `<tag>` is `rl-closure`, `dl`, `rl-refute` or
`rdf-based`; the counts use the grammar of the regime's own score line:

    BY-STATUS <catalog> [<tag>] Approved|Proposed|Extracredit|other: N pass, ...
    BY-SPECIES <catalog> [<tag>] DL|FULL-only: N pass, ...
    BY-PROFILE <catalog> [rl-closure] RL|not-RL: N pass, ...
    IN-SCOPE <catalog> [<tag>] <scope>: N pass, ...
    FAILING-UNITS <catalog> [<tag>]: N (out of T)
      FAILING-UNIT <catalog> [<tag>] <id> [<TestType>]: status S, species P, in scope yes|no
    SCOPE [<tag>]: <what IN-SCOPE counts>

The lines of one facet add up to the catalog line they split. No F*
number is printed: an F* comparison has to come from a measured F* run.

NOT part of the verified library: this file does file I/O, reads the
clock, and prints scores.
-/

import L4Factoidal.XML.Parser
import L4Factoidal.XML.Document
import L4Factoidal.OWL.RLClosure
import L4Factoidal.OWL.RLClosureIndexed
import L4Factoidal.OWL.Materialise
import L4Factoidal.OWL.Comprehension
import L4Factoidal.OWL.Refute
import L4Factoidal.OWL.NegationGoals
import L4Factoidal.OWL.RefuteCert
import L4Factoidal.OWL.CountingOracle
import L4Factoidal.OWL.FunctionalSyntax
import L4Factoidal.OWL.SyntaxDL
import L4Factoidal.OWL.OwlXml
import L4Factoidal.OWL.RdfBased.Clash
import L4Factoidal.OWL.ProfileRefinement
import L4Factoidal.OWL.PrefixRefinement
import L4Factoidal.OWL.StructureFromRdf
import L4Factoidal.OWL.RdfBased.Balanced
import L4Factoidal.RDF.Isomorphism
import L4Factoidal.Syntax.RdfXml
import L4Factoidal.JSON.Parser
import Harness.Common
import Harness.OwlChecked
import Harness.OwlOptions
import L4Factoidal.RDF.GraphSet
import Harness.Fixtures
import L4Factoidal.SPARQLRL.OwlRlDiff

open L4Factoidal.XML
open L4Factoidal.RDF
open L4Factoidal.OWL.RL

namespace OwlProbe

/-! ## Catalog reading -/

/-- Local name of a possibly-prefixed element name (`test:TestCase` →
`TestCase`). The catalogs bind `test:` to one namespace throughout, so
the local name identifies the element without a namespace pass. -/
def localName (s : String) : String :=
  match s.splitOn ":" with
  | [_, l] => l
  | _      => s

/-- The fragment of a `test:` / `rdf:` resource IRI
(`…testOntology#PositiveEntailmentTest` → `PositiveEntailmentTest`). -/
def fragmentOf (iri : String) : String := Harness.lastAfter iri "#"

/-- Every element of the tree, in document order. -/
partial def elementsOfAux : Node → List (String × List Attribute × List Node)
  | .element tag attrs kids =>
      (tag, attrs, kids) :: (kids.flatMap elementsOfAux)
  | _ => []

/-- Concatenated text content of a node's direct text children. -/
def directText (kids : List Node) : String :=
  String.join (kids.filterMap (fun n => match n with
    | .text t  => some t
    | .cdata t => some t
    | _        => none))

def attrValue (attrs : List Attribute) (name : String) : Option String :=
  (attrs.find? (fun a => a.name == name)).map (·.value)

/-- One `test:TestCase`, as read from the catalog. -/
structure Case where
  iri           : String := ""
  id            : String := ""
  /-- Fragments of the `rdf:type` resources. -/
  types         : List String := []
  /-- Fragments of `test:semantics` (DIRECT / RDF-BASED). -/
  semantics     : List String := []
  /-- Fragments of `test:normativeSyntax`. -/
  normSyntax    : List String := []
  premise       : Option String := none
  conclusion    : Option String := none
  nonConclusion : Option String := none
  fsPremise     : Bool := false
  /-- The FUNCTIONAL-SYNTAX premise / conclusion text, when the case
      carries one. Recording only the Boolean made every such case
      `unsupported` even where the subset parser can read it. -/
  fsPremiseText : Option String := none
  fsConclusionText : Option String := none
  fsNonConclusionText : Option String := none
  /-- `test:importedOntology` wrapper-node IRIs. -/
  imports       : List String := []
  /-- Fragments of `test:species` (`DL` / `FULL`). A case annotated with
      both is within OWL 2 DL: every DL ontology is also a Full one. -/
  species       : List String := []
  /-- Fragments of `test:status` (`Approved`, `Proposed`, `Extracredit`,
      `Rejected`; OWL 2 Conformance 3.2.8). Read for REPORTING only: no
      verdict depends on it. -/
  status        : List String := []
  /-- Fragments of `test:profile` (`EL`, `QL`, `RL`; OWL 2 Conformance
      3.2.6). Read for REPORTING only: no verdict depends on it. -/
  profiles      : List String := []
  exclusions    : List (String × String) := []
  /-- `test:rdfXmlInputOntology` on the case itself: the document of a
      case that has no premise (`WebOnt-imports-004` and its siblings),
      the way an import wrapper node carries the imported document. -/
  inputOntology : Option String := none
  /-- OWL 2 XML Serialization documents (`test:owlXmlPremiseOntology`,
      `test:owlXmlConclusionOntology`, `test:owlXmlNonConclusionOntology`).
      The vendored catalogs carry none; the readers are exercised by
      `L4Factoidal/OWL/OwlXmlTests.lean`. -/
  owlXmlPremise       : Option String := none
  owlXmlConclusion    : Option String := none
  owlXmlNonConclusion : Option String := none
deriving Inhabited

/-- An import wrapper node: the ontology IRI the premise's `owl:imports`
names, and its RDF/XML text. -/
structure ImportDoc where
  wrapper : String
  ontIri  : String
  text    : Option String
deriving Inhabited

def readCase (attrs : List Attribute) (kids : List Node) : Case := Id.run do
  let mut c : Case := { iri := (attrValue attrs "rdf:about").getD "" }
  for n in kids do
    match n with
    | .element tag a k =>
      let res := (attrValue a "rdf:resource").getD ""
      match localName tag with
      | "type"                        => c := { c with types := c.types ++ [fragmentOf res] }
      | "identifier"                  => c := { c with id := directText k }
      | "semantics"                   => c := { c with semantics := c.semantics ++ [fragmentOf res] }
      | "normativeSyntax"             => c := { c with normSyntax := c.normSyntax ++ [fragmentOf res] }
      | "rdfXmlPremiseOntology"       => c := { c with premise := some (directText k) }
      | "rdfXmlConclusionOntology"    => c := { c with conclusion := some (directText k) }
      | "rdfXmlNonConclusionOntology" => c := { c with nonConclusion := some (directText k) }
      | "fsPremiseOntology"           =>
          c := { c with fsPremise := true, fsPremiseText := some (directText k) }
      | "fsConclusionOntology"        =>
          c := { c with fsConclusionText := some (directText k) }
      | "fsNonConclusionOntology"     =>
          c := { c with fsNonConclusionText := some (directText k) }
      | "importedOntology"            => c := { c with imports := c.imports ++ [res] }
      | "species"                     => c := { c with species := c.species ++ [fragmentOf res] }
      | "status"                      => c := { c with status := c.status ++ [fragmentOf res] }
      | "profile"                     => c := { c with profiles := c.profiles ++ [fragmentOf res] }
      | "rdfXmlInputOntology"         => c := { c with inputOntology := some (directText k) }
      | "owlXmlPremiseOntology"       => c := { c with owlXmlPremise := some (directText k) }
      | "owlXmlConclusionOntology"    => c := { c with owlXmlConclusion := some (directText k) }
      | "owlXmlNonConclusionOntology" => c := { c with owlXmlNonConclusion := some (directText k) }
      | _ => pure ()
    | _ => pure ()
  return c

def readImportDoc (attrs : List Attribute) (kids : List Node) : Option ImportDoc := Id.run do
  let some w := attrValue attrs "rdf:about" | return none
  let mut ont : Option String := none
  let mut text : Option String := none
  for n in kids do
    match n with
    | .element tag a k =>
      match localName tag with
      | "importedOntologyIRI"  => ont := attrValue a "rdf:resource"
      | "rdfXmlInputOntology"  => text := some (directText k)
      | _ => pure ()
    | _ => pure ()
  match ont with
  | some o => return some { wrapper := w, ontIri := o, text := text }
  | none   => return none

/-- The vendored RDF/XML catalogues encode explicit exclusions as
sibling owl:NegativePropertyAssertion elements. Their order relative to
the test individual is immaterial. Only the test vocabulary is read. -/
private def exclusion (tag : String) (kids : List Node) : Option (String × String × String) := do
  guard (localName tag == "NegativePropertyAssertion")
  let resource := fun (name : String) => kids.findSome? fun
    | .element t a _ => if localName t == name then attrValue a "rdf:resource" else none
    | _ => none
  let src ← resource "sourceIndividual"
  let key ← resource "assertionProperty"
  let obj ← resource "targetIndividual"
  let ns := "http://www.w3.org/2007/OWL/testOntology#"
  guard (key.startsWith ns && obj.startsWith ns)
  return (src, fragmentOf key, fragmentOf obj)

def Case.facet (c : Case) (key value : String) : L4Factoidal.OWL.Conformance.Annotation :=
  let stated := match key with
    | "profile" => c.profiles
    | "species" => c.species
    | "semantics" => c.semantics
    | _ => []
  L4Factoidal.OWL.Conformance.annotation (stated.contains value) (c.exclusions.contains (key, value))

#guard (Case.facet {} "profile" "RL") == .missing
#guard (Case.facet {exclusions := [("profile", "RL")]} "profile" "RL") == .negative
#guard (Case.facet {profiles := ["EL", "QL"]} "profile" "QL") == .positive
#guard (Case.facet {profiles := ["EL"], exclusions := [("profile", "EL")]}
  "profile" "EL") == .conflict

structure Catalog where
  cases   : List Case
  imports : List ImportDoc

/-- Read one catalog file. Returns `none` if the Lean XML parser could
not read it — which is itself a measurement, so the caller reports it
rather than hiding it. -/
def readCatalog (path : System.FilePath) : IO (Option Catalog) := do
  let src ← IO.FS.readFile path
  match parseXML src with
  | .error e =>
      IO.println s!"  XML PARSE FAILED for {path}: {repr e}"
      return none
  | .ok doc =>
      let els := elementsOfAux doc.root
      let negatives := els.filterMap (fun (tag, _, kids) => exclusion tag kids)
      let cases := els.filterMap fun (tag, attrs, kids) => do
        guard (localName tag == "TestCase")
        let c := readCase attrs kids
        let exclusions := negatives.filterMap fun (src, fact) =>
          if src == c.iri then some fact else none
        return { c with
          exclusions := exclusions.eraseDups, types := c.types.eraseDups,
          species := c.species.eraseDups, semantics := c.semantics.eraseDups,
          status := c.status.eraseDups, profiles := c.profiles.eraseDups,
          normSyntax := c.normSyntax.eraseDups, imports := c.imports.eraseDups}
      if cases.isEmpty then
        IO.eprintln s!"Empty catalogue {path}"
        return none
      if cases.any (fun c => c.iri.isEmpty || c.id.isEmpty) ||
          (cases.map (·.iri)).eraseDups.length != cases.length ||
          (cases.map (·.id)).eraseDups.length != cases.length then
        IO.eprintln s!"Missing or duplicate test identity in {path}"
        return none
      let imports := els.filterMap (fun (tag, attrs, kids) =>
        if localName tag == "TestCase" then none else readImportDoc attrs kids)
      return some { cases := cases, imports := imports }

/-! ## Vocabulary the harness needs beyond `OWL/Vocabulary.lean` -/

def owlImports : WfIri := ⟨"http://www.w3.org/2002/07/owl#imports", by decide⟩
def owlAnnotationProperty : WfIri :=
  ⟨"http://www.w3.org/2002/07/owl#AnnotationProperty", by decide⟩
def owlOntologyProperty : WfIri :=
  ⟨"http://www.w3.org/2002/07/owl#OntologyProperty", by decide⟩

/-! ## Display -/

def showSubject : Subject → String
  | .iri i   => s!"<{i.val}>"
  | .bnode b => s!"_:{b}"

def showTerm : Term → String
  | .iri i      => s!"<{i.val}>"
  | .bnode b    => s!"_:{b}"
  | .literal l  =>
      match l.val.langTag with
      | some lt => s!"\"{l.val.lexicalForm}\"@{lt}"
      | none    => s!"\"{l.val.lexicalForm}\"^^<{l.val.datatype.val}>"
  | .tripleTerm s p o => s!"<<( {showSubject s} <{p.val}> {showTerm o} )>>"

def showTriple (t : Triple) : String :=
  s!"{showSubject t.s} <{t.p.val}> {showTerm t.o}"

/-! ## Conclusion matching — the F* runner's relaxed rule -/

/-- Port of `subject_matches`: a blank-node pattern matches anything. -/
def subjMatches (pat s : Subject) : Bool :=
  match pat with
  | .bnode _ => true
  | _        => pat == s

/-- Port of `object_matches`, minus datatype value equality (named in
the header as a gap): a blank-node pattern matches anything, otherwise
engine term equality. -/
def objMatches (pat o : Term) : Bool :=
  match pat with
  | .bnode _ => true
  | _        => pat.eqb o

/-- Port of `triple_matches`. -/
def tripleMatches (pat t : Triple) : Bool :=
  subjMatches pat.s t.s && pat.p == t.p && objMatches pat.o t.o

/-- Port of `conclusion_triple_in_closure`. -/
def inClosure (cl : Graph) (pat : Triple) : Bool := cl.any (tripleMatches pat)

/-! ## Conclusion matching — the single-mapping (interpolation) rule

`tripleMatches` above lets each conclusion triple choose its OWN
witness for a blank node. RDF 1.1 Semantics asks for one mapping that
serves the whole graph:

> "G simply entails a graph E if and only if a subgraph of G is an
> instance of E." — RDF 1.1 Semantics, interpolation lemma

> "An instance of a graph is obtained by replacing some or all blank
> nodes with IRIs, literals or blank nodes." — RDF 1.1 Semantics §1.5

So a conclusion blank node is a variable that must take ONE value in
every triple it occurs in. The check below searches for such a value
assignment. It is strictly STRONGER than `inClosure` on every triple:
any single mapping is one of the per-triple assignments the relaxed
rule already admits, so switching to it can only REMOVE passes.
Measured in
`docs/designissues/2026-09-04-owl-conclusion-matching.md`. -/

/-- A partial mapping from conclusion blank-node labels to closure
terms. A conclusion blank node is a variable here, never a constant,
so a label shared with the closure needs no renaming. -/
abbrev CBind := List (BNodeId × Term)

def cbindLookup (bs : CBind) (b : BNodeId) : Option Term :=
  (bs.find? (fun kv => kv.1 == b)).map Prod.snd

def matchSubjB (pat s : Subject) (bs : CBind) : Option CBind :=
  match pat with
  | .bnode b =>
      let v : Term := match s with | .iri i => .iri i | .bnode n => .bnode n
      match cbindLookup bs b with
      | some w => if w.eqb v then some bs else none
      | none   => some ((b, v) :: bs)
  | _ => if pat == s then some bs else none

def matchTermB : Term → Term → CBind → Option CBind
  | .bnode b, o, bs =>
      match cbindLookup bs b with
      | some w => if w.eqb o then some bs else none
      | none   => some ((b, o) :: bs)
  | .tripleTerm ps pp po, .tripleTerm ts tp to, bs =>
      if pp == tp then
        match matchSubjB ps ts bs with
        | some bs' => matchTermB po to bs'
        | none     => none
      else none
  | pat, o, bs => if pat.eqb o then some bs else none

def matchTripleB (pat t : Triple) (bs : CBind) : Option CBind :=
  if pat.p == t.p then
    match matchSubjB pat.s t.s bs with
    | some bs' => matchTermB pat.o t.o bs'
    | none     => none
  else none

/-- Blank-node labels of a term / a triple. -/
def termBnodeIds : Term → List BNodeId
  | .bnode b          => [b]
  | .tripleTerm s _ o => (match s with | .bnode b => [b] | _ => []) ++ termBnodeIds o
  | _                 => []

def tripleBnodeIds (t : Triple) : List BNodeId :=
  (match t.s with | .bnode b => [b] | _ => []) ++ termBnodeIds t.o

/-- Search-order rank of a candidate pattern given the blank nodes a
prefix of the order has already bound: fewest UNBOUND blank nodes
first, then most already-bound ones (a triple joined to the prefix
prunes harder than a disconnected one). Lower is better. -/
def patRank (seen : List BNodeId) (t : Triple) : Nat :=
  let bs := (tripleBnodeIds t).eraseDups
  let known := (bs.filter (fun b => seen.contains b)).length
  let unknown := bs.length - known
  unknown * 64 + (63 - min known 63)

def bestIdx (seen : List BNodeId) (rem : Graph) : Nat :=
  let step := fun (acc : Nat × Nat × Nat) (t : Triple) =>
    let (i, bi, br) := acc
    let r := patRank seen t
    if r < br then (i + 1, i, r) else (i + 1, bi, br)
  (rem.foldl step (0, 0, 1000000)).2.1

/-- Greedy connected ordering. Ordering does not change the answer,
only the work: ground triples first, then triples that join what is
already bound. -/
def orderPatsGo (seen : List BNodeId) : Graph → Nat → Graph
  | [],  _     => []
  | rem, 0     => rem
  | rem, f + 1 =>
      let i := bestIdx seen rem
      match rem[i]? with
      | none   => rem
      | some t => t :: orderPatsGo (seen ++ tripleBnodeIds t) (rem.eraseIdx i) f

def orderPats (g : Graph) : Graph := orderPatsGo [] g g.length

/-- Backtracking search for one mapping, under a step budget. The
budget is threaded, so `(false, 0)` means "no mapping found AND the
budget ran out" — an indeterminate answer that the caller reports as
its own outcome rather than silently scoring it. -/
def searchMapping (cl : Graph) : Graph → CBind → Nat → Bool × Nat
  | [],        _,  budget => (true, budget)
  | p :: rest, bs, budget =>
      cl.foldl (fun (acc : Bool × Nat) t =>
        if acc.1 || acc.2 == 0 then acc
        else match matchTripleB p t bs with
             | some bs' => searchMapping cl rest bs' (acc.2 - 1)
             | none     => acc) (false, budget)
termination_by pats _ _ => pats.length

def matchBudget : Nat := 100000

/-- The interpolation-lemma check: is some subgraph of `cl` an
instance of `gc`? `none` means the step budget ran out with no
mapping found.

Two short-circuits, neither of which changes the answer. The
single-mapping rule is STRICTLY STRONGER than the per-triple rule, so
a conclusion with a triple that has no witness at all has no mapping
either. And on a conclusion with no blank node the two rules coincide,
because there is nothing to map. -/
def graphInClosure? (cl : Graph) (gc : Graph) : Option Bool :=
  if !(gc.all (fun t => inClosure cl t)) then some false
  else if gc.all (fun t => (tripleBnodeIds t).isEmpty) then some true
  else
    let (ok, left) := searchMapping cl (orderPats gc) [] matchBudget
    if ok then some true else if left == 0 then none else some false

/-- The BUILT-IN annotation properties: OWL 2 Structural Specification
and Functional-Style Syntax (W3C Rec. 2012-12-11) § 5.5, "the following
IRIs are used as annotation properties". A document does not declare
them — they are annotation properties by the specification, and the
OWL 2 Mapping to RDF Graphs writes no `rdf:type owl:AnnotationProperty`
triple for them. So a filter that only reads declarations cannot see
them, which is what `WebOnt-I4.6-005-Direct` exposed. -/
def builtinAnnotationProperties : List WfIri :=
  [ rdfsLabel, rdfsComment, rdfsSeeAlso, rdfsIsDefinedBy,
    owlDeprecated, owlVersionInfo, owlPriorVersion,
    owlBackwardCompatibleWith, owlIncompatibleWith ]

/-- Port of `OWL_DirectMapping_Filter.exclude_annotation_triples`: drop
the triples whose predicate is an annotation property — declared as one
by the graph itself, or built in.

Under the Direct Semantics an annotation assertion is an
`AnnotationAssertion` axiom, and OWL 2 Direct Semantics § 2.1 gives the
axiom closure of an ontology WITHOUT its annotations: annotations have
no effect on the interpretation, so no annotation assertion is entailed
or refuted by anything. Dropping them from a DIRECT-only conclusion is
therefore the Direct Semantics' own reading of that conclusion, and it
is what `WebOnt-I4.6-005-Direct`'s `test:description` states in so many
words: "the direct semantics ignore annotations in the conclusion
ontology". The filter applies to DIRECT-only cases and nowhere else —
the RDF-Based sibling `WebOnt-I4.6-005` has the identical premise and
conclusion and is a NegativeEntailmentTest, because under the RDF-Based
Semantics `rdfs:comment` is an ordinary triple. -/
def excludeAnnotationTriples (g : Graph) : Graph :=
  let isAnn (p : WfIri) : Bool :=
    builtinAnnotationProperties.contains p ||
    g.any (fun t => t.s == Subject.iri p && t.p == rdfType &&
      (t.o == Term.iri owlAnnotationProperty || t.o == Term.iri owlOntologyProperty))
  g.filter (fun t => !isAnn t.p)

/-! ## Parsing + imports -/

def parseDoc (what : String) (base : String) (text : String) : Except String Graph :=
  match L4Factoidal.Syntax.RdfXml.parseRdfXml text (some base) with
  | .ok g    => .ok g
  | .error e => .error s!"parser: {what}: {e.msg} (at {e.pos})"

/-- Port of `load_imports_into_premise`: merge an import only once the
graph so far asserts `owl:imports` for it; iterate to a fixpoint. The
fuel is the number of candidate imports, which bounds the rounds.

Blank-node scoping: every document is parsed on its own, so the
parser's generated labels (`b0`, `b1`, …) collide across documents.
The merge is therefore an RDF MERGE (RDF 1.1 Semantics §4.1), not a
union: each imported graph's labels get a per-import ordinal prefix
(`Graph.prefixBnodes`), the F* runner's 2026-07-10 fix
(`owl_runner.ml` "Bnode renaming"). Before this, the wine+food pair
of WebOnt-miscellaneous-001/002/011 carried chimera restrictions (one
label holding wine's `owl:onProperty` and food's `owl:hasValue`), and
the OWL RL closure of that garbage grew past 68 000 triples and
clashed on a premise the corpus asserts consistent (measured
2026-08-22 with the indexed engine; the list engine never got past
round 1 so the defect was invisible). -/
def loadImports (lookup : List ImportDoc) (allowed : List String)
    (g : Graph) (seen : List String) : Nat → Except String Graph
  | 0       => .ok g
  | n + 1 =>
    let targets := g.filterMap (fun t =>
      if t.p == owlImports then
        match t.o with
        | .iri i => if allowed.contains i.val && !seen.contains i.val then some i.val else none
        | _ => none
      else none)
    let targets := targets.eraseDups
    match targets with
    | [] => .ok g
    | _ =>
      let seen' := seen ++ targets
      let merged : Except String Graph := targets.foldlM (fun acc i =>
        match lookup.find? (fun d => d.ontIri == i) with
        | some { text := some txt, .. } =>
            match parseDoc s!"import {i}" i txt with
            | .ok gi   =>
                -- ordinal = position of this import among all seen so far
                let ord := (seen'.findIdx? (· == i)).getD 0
                .ok (acc ++ gi.prefixBnodes s!"imp{ord}_")
            | .error e => .error e
        | _ => .ok acc) g
      match merged with
      | .ok g' => loadImports lookup allowed g' seen' n
      | .error e => .error e

/-! ## The closure, round by round, under a clock -/

structure ClosureResult where
  graph  : Graph
  index  : Index
  rounds : Nat
  capped : Bool

/-- One round, `OWL.RL.stepI i`, computed per driving triple so the
clock can be read INSIDE a round (a cap that only fires between rounds
is not a cap). When the deadline has not passed the result is exactly
`i.insertAll (stepConclusionsS (Store.ofIndex i))`, i.e. `stepI i`;
`none` means the deadline passed mid-round.

Since 2026-10-13 the rounds are the library's SEMI-NAIVE rounds
(`OWL.RL.stepSNI`, `RLClosureIndexed.lean` Section 11): a driving triple
that the previous round's input already held is evaluated through the delta
terms (`oldBlockFast`), the others through every row. `lo` is the length of
the previous round's input (0 in the first round, which is then the naive
round). The list this builds is `stepConclusionsSN`, and
`indexedClosureSN_eq` proves that the semi-naive loop returns the list of
`OWL.RL.closure` at every fuel (https://github.com/danbri/factoidal/issues/756
item 2). -/
def stepIO (i : Index) (lo : Nat) (deadlineMs : Nat) : IO (Option Index) := do
  let s := Store.ofIndex i
  let sD := Store.ofIndex (if lo = 0 then Index.empty else Index.ofGraph (i.toGraph.drop lo))
  let mut acc : Array Triple := #[]
  let mut n := 0
  for d in s.graph do
    let out := if n < lo then oldBlockFast s sD lo d else conclusionsFromS s d
    acc := acc ++ out.toArray
    n := n + 1
    if n % 32 == 0 then
      if (← IO.monoMsNow) > deadlineMs then return none
  return some (i.insertAll (axiomTriples ++ acc.toList))

/-- `OWL.RL.closureI` with the same stopping rule (stop when the size
did not change), one `stepIO` per loop iteration. Fuel exhausted
without saturation counts as a cap hit too. -/
def closureIO (g : Graph) (fuel : Nat) (deadlineMs : Nat) : IO ClosureResult := do
  let mut cur := Index.ofGraph g
  let mut lo := 0
  let mut rounds := 0
  for _ in [0:fuel] do
    match ← stepIO cur lo deadlineMs with
    | none =>
      return { graph := cur.toGraph, index := cur, rounds := rounds, capped := true }
    | some i' =>
      rounds := rounds + 1
      if i'.all.size = cur.all.size then
        return { graph := cur.toGraph, index := cur, rounds := rounds, capped := false }
      lo := cur.all.size
      cur := i'
  return { graph := cur.toGraph, index := cur, rounds := rounds, capped := true }

/-! ## Judging -/

def closureFuel : Nat := 100

/-- The refuter's DEFAULT budget per premise, overridable with
`--refute-budget N`. The budget is THREADED through the branch
search, so it bounds the whole search rather than each branch, and
the cost is close to linear in it. Running out answers `none` — not
refuted — so the cap withholds a verdict rather than inventing one.

📊 Measured on `type-inconsistency.rdf`, 2026-08-23, out of 127
decided:

| Budget | Score | Wall |
| --- | --- | --- |
| 16 | 88 pass, 39 fail | 1.9 s |
| 24 | 90 pass, 37 fail | 2.2 s |
| 40 | 90 pass, 37 fail | 2.8 s |
| 64 | 92 pass, 35 fail | 3.5 s |
| 200 | 92 pass, 35 fail | 6.6 s |
| 400 | 92 pass, 35 fail | 9.6 s |

64 is the default: it is where the curve flattens, and four seconds
on the catalog the refuter exists for is not a cost worth trading a
case against. Above it nothing more closes — the remaining 35 need
rules, not budget. -/
def defaultRefuteBudget : Nat := 64

/-! ## Regimes

Three regimes ship from this one binary, and they are kept SEPARATE on
purpose. The OWL 2 RL profile's guarantee is a statement about a
CLOSURE: `RLClosure` is a sound consequence operator, and complete for
the RL-restricted fragment. A tableau refutation of
`premise union not-conclusion` is a DIFFERENT decision procedure with a
different completeness claim. A single number that mixes the two makes
neither claim statable, so every run that lets the refuter decide a
unit reports TWO score lines: what the closure derived on its own, and
what closure-or-refutation together decided. -/

/-- Which decision procedures a run may use. -/
structure Regime where
  /-- One class-expression materialisation pass between two closures
  (`--dl`). -/
  materialise : Bool := false
  /-- The tableau refuter may decide a unit the closure did not
  (`--dl` and `--rl-refute`). -/
  refuter : Bool := false
  deriving DecidableEq, Repr

/-- The RL closure alone: the default, and the number the OWL 2 RL
profile's completeness claim is about. -/
def Regime.rl : Regime := {}

/-- `--dl`: materialisation pass plus refuter. -/
def Regime.dl : Regime := { materialise := true, refuter := true }

/-- `--rl-refute`: the RL closure, with refutation as a fallback where
containment or the clash rows did not decide the unit. No
materialisation pass, so the closure half of the run is BYTE-FOR-BYTE
the default regime's, and its score line must reproduce the default
regime's exactly. -/
def Regime.rlRefute : Regime := { materialise := false, refuter := true }

def Regime.describe (r : Regime) : String :=
  if r.materialise && r.refuter then
    "RL closure + class-expression materialisation + tableau refuter (--dl)"
  else if r.refuter then
    "RL closure + tableau refutation fallback (--rl-refute)"
  else if r.materialise then
    "RL closure + class-expression materialisation (no refuter)"
  else "RL closure only"

/-- Per-catalog measurement counters. -/
structure Measure where
  triplesParsed  : Nat := 0
  closureRounds  : Nat := 0
  clashes        : Nat := 0
  capHits        : Nat := 0
  parseFailures  : Nat := 0
  /-- Positive-entailment units the containment check missed and for
  which `negationGoals` produced NO goal at all: the refuter could not
  state the question, let alone answer it. This is a limit of the
  refuter's negation coverage and it is counted here so that it is
  visible in the diagnostics instead of hidden inside a fail count. -/
  peNoGoals      : Nat := 0
  /-- Containment missed, goals stated, a goal exhausted the tableau
  budget: indeterminate. -/
  peBudget       : Nat := 0
  /-- Containment missed, goals stated, a goal has a countermodel:
  the refuter says the entailment does not hold. -/
  peCountermodel : Nat := 0
  /-- NegativeEntailmentTest units whose non-conclusion the refuter was
  asked about (`judgeNegative`, refuter regimes, DIRECT and DL cases).
  A cross-check that is never asked is no evidence, so its reach is
  printed. -/
  neChecked      : Nat := 0
deriving Repr

def Measure.add (a b : Measure) : Measure :=
  { triplesParsed := a.triplesParsed + b.triplesParsed,
    closureRounds := a.closureRounds + b.closureRounds,
    clashes := a.clashes + b.clashes, capHits := a.capHits + b.capHits,
    parseFailures := a.parseFailures + b.parseFailures,
    peNoGoals := a.peNoGoals + b.peNoGoals,
    peBudget := a.peBudget + b.peBudget,
    peCountermodel := a.peCountermodel + b.peCountermodel,
    neChecked := a.neChecked + b.neChecked }

/-- What a judge returns: the verdict UNDER THE REGIME, the verdict the
CLOSURE ALONE reached, and the measurement delta. The two verdicts are
equal in every regime the refuter is off in; where they differ, the
difference is exactly what the refuter decided, and `runCatalog` scores
both so a reader can tell the two claims apart. -/
structure Verdict where
  regime  : Harness.Outcome
  closure : Harness.Outcome
  measure : Measure
  /-- For a unit the refuter decided: whether its refutation is
  certificate-checked (`OWL/RefuteCert.lean`), and how the refuter
  refuted (the clash sources and branch counts). Reporting only; the
  verdict above never reads it. -/
  cert    : Option L4Factoidal.OWL.Refute.CertOutcome := none
  profile : Option String := none

/-- The closure decided it; the regime agrees. -/
def Verdict.same (o : Harness.Outcome) (m : Measure) : Verdict :=
  { regime := o, closure := o, measure := m }

def isFunctionalOnly (c : Case) : Bool :=
  c.premise.isNone && c.fsPremise && c.normSyntax.contains "FUNCTIONAL"

def isDirectOnly (c : Case) : Bool :=
  c.semantics.contains "DIRECT" && !c.semantics.contains "RDF-BASED"

def isRdfBasedOnly (c : Case) : Bool :=
  c.semantics.contains "RDF-BASED" && !c.semantics.contains "DIRECT"

/-- A functional-syntax document the subset parser CAN read, as
    triples. `none` when the case has none or when the parser declines
    — the two are the same to the caller, which then reports the case
    as `unsupported functional-syntax` rather than as an empty
    ontology. -/
def fsGraph (txt? : Option String) : Option Graph :=
  txt?.bind L4Factoidal.OWL.FS.parseFunctionalSyntax

/-- The functional-style graph of a document, else the OWL/XML graph. -/
def altGraph (fs owl : Option String) : Option Graph :=
  match fsGraph fs with
  | some g => some g
  | none => owl.bind L4Factoidal.OWL.OwlXml.parseOwlXmlGraph

/-- Is the case functional-syntax-only AND outside the subset the
    parser reads? Only then is it `unsupported`. -/
def isFunctionalUnread (c : Case) : Bool :=
  isFunctionalOnly c && (fsGraph c.fsPremiseText).isNone

/-- The functional-syntax premise, when the case names the functional
syntax as normative (`test:normativeSyntax FUNCTIONAL`) and the reader
accepts the document. -/
def normativeFsPremise? (c : Case) : Option Graph :=
  if c.normSyntax.contains "FUNCTIONAL" then fsGraph c.fsPremiseText else none

/-- The RDF/XML premise does not parse, and a normative functional-syntax
premise exists: the parse error, which is a defect of the RDF/XML fixture.
The case is then judged from the functional-syntax premise
(`premiseGraph`, `speciesDocs`), and the run prints a `FIXTURE-DEFECT`
line with this text.

This is a COORDINATOR DEFAULT, recorded in
https://github.com/danbri/factoidal/issues/721 (2026-10-10), not an owner
ruling. The case it was written for is `FS2RDF-literals-ar`: its RDF/XML
premise puts element content inside a property element that carries
`rdf:datatype`, and RDF 1.1 XML Syntax §7.2.16 allows only text there, so
the parser rejects it correctly. -/
def rdfXmlPremiseDefect? (c : Case) : Option String :=
  match c.premise with
  | none => none
  | some ptxt =>
    match parseDoc "premise" c.iri ptxt with
    | .ok _ => none
    | .error e => if (normativeFsPremise? c).isSome then some e else none

/-- The log line for `rdfXmlPremiseDefect?`. -/
def fixtureDefectLine (c : Case) (e : String) : String :=
  s!"FIXTURE-DEFECT {c.id}: the RDF/XML premise does not parse ({e}); \
judged from the normative functional-syntax premise \
(coordinator default, https://github.com/danbri/factoidal/issues/721)"

/-- Parse the premise and merge its imports: the graph the closure
runs on. -/
def premiseGraph (cat : Catalog) (c : Case) : Except Harness.Outcome Graph :=
  match c.premise with
  | none =>
      -- No RDF/XML premise: fall back to the functional-syntax one,
      -- which the OWL 2 Mapping to RDF Graphs tables turn into the
      -- same triples an RDF/XML premise would have carried.
      (match fsGraph c.fsPremiseText with
       | some g => .ok g
       | none   =>
         -- OWL 2 XML Serialization, the third syntax.
         match c.owlXmlPremise.bind L4Factoidal.OWL.OwlXml.parseOwlXmlGraph with
         | some g => .ok g
         | none   => .error (.fail "harness: no RDF/XML premise"))
  | some ptxt =>
    let allowed := c.imports.filterMap (fun w =>
      (cat.imports.find? (fun d => d.wrapper == w)).map (·.ontIri))
    let withImports := fun (gp0 : Graph) =>
      match loadImports cat.imports allowed gp0 [] (allowed.length + 1) with
      | .error e => Except.error (Harness.Outcome.fail e)
      | .ok gp => .ok gp
    match parseDoc "premise" c.iri ptxt with
    | .error e =>
        -- `rdfXmlPremiseDefect?`: the coordinator default of issue 721.
        match normativeFsPremise? c with
        | some g => withImports g
        | none => .error (.fail e)
    | .ok gp0 => withImports gp0

/-- Parse the premise, merge imports, run the closure. Shared by the
four judges. Returns the closure result or a fail outcome, plus the
measurement delta. -/
def premiseClosure (cat : Catalog) (c : Case) (capMs : Nat) (rg : Regime)
    : IO (Except Harness.Outcome ClosureResult × Measure) := do
  match premiseGraph cat c with
  | .error o => return (.error o, { parseFailures := 1 })
  | .ok gp =>
    let t0 ← IO.monoMsNow
    let r ← closureIO gp closureFuel (t0 + capMs)
    if !rg.materialise then
      let m : Measure := { triplesParsed := gp.length, closureRounds := r.rounds,
                           capHits := if r.capped then 1 else 0 }
      return (.ok r, m)
    else
      -- `--dl`: one class-expression materialisation pass over the
      -- closed graph, then the closure again so the new `rdf:type`
      -- triples propagate through `rdfs:subClassOf`. The pass writes
      -- only memberships `L4Factoidal.OWL.Mat.cePositiveSound`
      -- admits, so every triple it adds is entailed. ONE pass, not a
      -- fixpoint: iterating materialisation against the closure is a
      -- separate decision with its own cost, and a bounded pass
      -- cannot be mistaken for a complete DL procedure.
      let (gm, budgetHit) := L4Factoidal.OWL.Mat.materialiseWithBudget r.graph
                               L4Factoidal.OWL.Mat.defaultBudget
      if budgetHit || gm.length == r.graph.length then
        -- A budget hit is a CAP HIT: the memberships this premise
        -- would have gained were not computed, so an absence verdict
        -- on it is not evidence of anything.
        let m : Measure := { triplesParsed := gp.length, closureRounds := r.rounds,
                             capHits := if r.capped || budgetHit then 1 else 0 }
        return (.ok r, m)
      else
        let t1 ← IO.monoMsNow
        let r2 ← closureIO gm closureFuel (t1 + capMs)
        let m : Measure := { triplesParsed := gp.length,
                             closureRounds := r.rounds + r2.rounds,
                             capHits := (if r.capped then 1 else 0) +
                                        (if r2.capped then 1 else 0) }
        return (.ok r2, m)

/-! ## Profiling — where does a round spend its time?

`--profile --case <id> [--rounds N]` runs the LIST engine round by
round on the named cases and prints, per round, the wall time and the
emitted (pre-dedup) triple count of every row function, then the time
the exact dedup (`addAll`) takes. This is the measurement the
`measuring-inference` skill asks for BEFORE any engine change: which
phase the time is in, per rule family, on the real corpus cases. -/

/-- Every row function of `RLClosure.conclusionsList`, named, in that
list's order. -/
def namedRows : List (String × (Graph → Triple → List Triple)) :=
  [ ("eq-ref-s", eqRefSFor), ("eq-ref-p", eqRefPFor), ("eq-ref-o", eqRefOFor),
    ("eq-sym", eqSymFor), ("eq-trans", eqTransFor),
    ("eq-rep-s", eqRepSFor), ("eq-rep-p", eqRepPFor), ("eq-rep-o", eqRepOFor),
    ("prp-dom", prpDomFor), ("prp-rng", prpRngFor), ("prp-fp", prpFpFor),
    ("prp-ifp", prpIfpFor), ("prp-symp", prpSympFor), ("prp-trp", prpTrpFor),
    ("prp-spo1", prpSpo1For), ("prp-spo2", prpSpo2For),
    ("prp-eqp1", prpEqp1For), ("prp-eqp2", prpEqp2For),
    ("prp-inv1", prpInv1For), ("prp-inv2", prpInv2For), ("prp-key", prpKeyFor),
    ("cls-int1", clsInt1For), ("cls-int2", clsInt2For), ("cls-uni", clsUniFor),
    ("cls-svf1", clsSvf1For), ("cls-svf2", clsSvf2For), ("cls-avf", clsAvfFor),
    ("cls-hv1", clsHv1For), ("cls-hv2", clsHv2For), ("cls-maxc2", clsMaxc2For),
    ("cls-maxqc3", clsMaxqc3For), ("cls-maxqc4", clsMaxqc4For),
    ("cls-oo", clsOoFor),
    ("cax-sco", caxScoFor), ("cax-eqc1", caxEqc1For), ("cax-eqc2", caxEqc2For),
    ("scm-cls", scmClsFor), ("scm-sco", scmScoFor), ("scm-eqc1", scmEqc1For),
    ("scm-eqc2", scmEqc2For), ("scm-spo", scmSpoFor), ("scm-eqp1", scmEqp1For),
    ("scm-eqp2", scmEqp2For), ("scm-dom1", scmDom1For), ("scm-dom2", scmDom2For),
    ("scm-rng1", scmRng1For), ("scm-rng2", scmRng2For),
    ("scm-int", scmIntFor), ("scm-uni", scmUniFor) ]

/-- Predicate histogram of a graph: the shape the joins run over. -/
def predicateHistogram (g : Graph) : List (String × Nat) := Id.run do
  let mut acc : List (String × Nat) := []
  for t in g do
    let k := t.p.val
    match acc.find? (fun p => p.1 == k) with
    | some _ => acc := acc.map (fun p => if p.1 == k then (p.1, p.2 + 1) else p)
    | none   => acc := acc ++ [(k, 1)]
  return acc.mergeSort (fun a b => a.2 ≥ b.2)

/-- Print and flush, so a run killed by an outer timeout keeps the
lines it already measured. -/
def say (line : String) : IO Unit := do
  IO.println line
  (← IO.getStdout).flush

def profileCase (name : String) (cat : Catalog) (c : Case) (rounds : Nat) : IO Unit := do
  say s!"PROFILE {name} {c.id}"
  match premiseGraph cat c with
  | .error o => IO.println (o.line c.id)
  | .ok gp =>
    IO.println s!"  premise triples={gp.length}"
    for (p, n) in (predicateHistogram gp).take 12 do
      IO.println s!"    {n}  {p}"
    -- The results are written to an `IO.Ref` between the two clock
    -- reads: a pure `let` whose value is only used later is moved past
    -- the second `IO.monoMsNow` by the compiler (measured 2026-08-22:
    -- every row read 0 ms while the round read seconds). The ref write
    -- is an IO action that consumes the value, so it is forced there.
    let outRef ← IO.mkRef (#[] : Array Triple)
    let gRef ← IO.mkRef (#[] : Array Triple)
    let idxRef ← IO.mkRef Index.empty
    let mut g := gp
    for r in [0:rounds] do
      say s!"  round {r + 1}: input triples={g.length}"
      let tr0 ← IO.monoMsNow
      let mut all : Array Triple := #[]
      for (nm, f) in namedRows do
        let t0 ← IO.monoMsNow
        outRef.set (g.flatMap (f g)).toArray
        let t1 ← IO.monoMsNow
        let out ← outRef.get
        if t1 - t0 > 0 || out.size > 0 then
          say s!"      {nm}: emitted={out.size} ms={t1 - t0}"
        all := all ++ out
      let t2 ← IO.monoMsNow
      gRef.set (addAll g (axiomTriples ++ all.toList)).toArray
      let t3 ← IO.monoMsNow
      let g' := (← gRef.get).toList
      say s!"    list rows total: emitted={all.size} ms={t2 - tr0}"
      say s!"    list dedup addAll: new={g'.length - g.length} ms={t3 - t2}"
      -- The indexed engine on the same input: build, one round, and the
      -- identity check against the list round (RLClosureIndexed's
      -- Index.Wf.step, evaluated on corpus data). The per-row loop above
      -- groups conclusions BY ROW, so `g'` holds the same SET as
      -- `step g` in a different insertion order; the set check is what
      -- applies to it. The LIST check is against `step g` itself, which
      -- costs another list round, so it runs only on inputs small enough
      -- for that to be affordable.
      let t4 ← IO.monoMsNow
      idxRef.set (Index.ofGraph g)
      let t5 ← IO.monoMsNow
      let idx ← idxRef.get
      idxRef.set (stepI idx)
      let t6 ← IO.monoMsNow
      let idx' ← idxRef.get
      let sameSet := idx'.all.size == g'.length && g'.all (fun t => idx'.memB t)
      let sameList := if g.length ≤ 1500 then toString (decide (idx'.toGraph = step g))
                      else "not checked (input > 1500 triples)"
      say s!"    indexed build: ms={t5 - t4}  indexed round: new={idx'.all.size - idx.all.size} \
ms={t6 - t5}  same set as the list round: {sameSet}  same list as step g: {sameList}"
      if g'.length = g.length then
        say s!"    saturated after {r + 1} rounds"
        break
      g := g'

/-! ## Positive entailment by refutation (`--dl` only)

The W3C definition of a positive entailment test is model-theoretic
over ONTOLOGIES: "a premise ontology document d1 and a conclusion
ontology document d2 where Ont(d1) entails Ont(d2) with respect to the
specified semantics" (OWL 2 Conformance, test types). Under the Direct
Semantics `Ont(d1) ⊨ Ont(d2)` iff `Ont(d1) ∪ ¬Ont(d2)` is
unsatisfiable, and an unsatisfiability verdict is what the tableau
refuter already returns for the InconsistencyTest line. Triple
containment in the RL closure is a SOUND BUT INCOMPLETE approximation
of that relation: it cannot see a conclusion whose class expression is
structure inside an axiom rather than a triple the closure must hold
(sub-bucket B1 of `docs/designissues/2026-09-03-owl-failure-split.md`).

So the refutation check runs as a FALLBACK after containment fails,
never instead of it, and only under `--dl`. It is strictly additive:
no case that passes on containment can fail because of it.

Decision and the specification citations:
`docs/designissues/2026-09-04-owl-b1-class-expression-structure.md`. -/

/-- Every document is parsed on its own, so a conclusion blank node
`_:b0` and a closure blank node `_:b0` are unrelated but EQUAL as
labels. Combining them without renaming would conflate two distinct
resources and could yield a clash for the wrong reason — a false pass.
The conclusion's blank nodes are moved under a reserved prefix that no
parser produces and that `NegationGoals`'s own `__factoidal_pe_*`
labels do not collide with. -/
def peConclusionBNodePrefix : String := "__factoidal_pe_concl_"

def renameSubjectBNode (s : Subject) : Subject :=
  match s with
  | .bnode b => .bnode (peConclusionBNodePrefix ++ b)
  | other    => other

def renameTermBNode : Term → Term
  | .bnode b            => .bnode (peConclusionBNodePrefix ++ b)
  | .tripleTerm s p o   => .tripleTerm (renameSubjectBNode s) p (renameTermBNode o)
  | other               => other

def renameConclusionBNodes (g : Graph) : Graph :=
  g.map (fun t => { t with s := renameSubjectBNode t.s, o := renameTermBNode t.o })

/-- Why the refutation check answered as it did.

`entailed` is the only verdict that can turn a containment failure
into a pass. The other three are the refuter's LIMITS and each is
counted separately: `noGoals` means `negationGoals` does not negate
this conclusion shape, so the refuter never got to ask the question;
`budget` means a tableau ran out of steps; `countermodel` means the
refuter found a model of the premise closure plus the negated
conclusion and so says the entailment does not hold.

The goals are ANDed because a conclusion graph is the conjunction of
its content assertions, and each is negated SEPARATELY
(`NegationGoals`'s soundness contract: assuming an unproven conjunct
while proving another is the unsound direction). -/
inductive RefuteWhy where
  | entailed
  | countermodel
  | budget
  | noGoals
  deriving DecidableEq, Repr

/-! ## A wall-clock bound on the refuter

`--refute-budget` bounds the tableau's BRANCH expansions, and it is
threaded, so it bounds the shape of the search. It does not bound the
COST of one expansion: `existsDistinctSubset`, `allDiffPairViolation`
and the datatype-constraint folds are each superlinear in the closure,
so a single expansion on a large premise can run for minutes. That is
why `type-consistency.rdf --dl` at the default budget did not finish in
40 minutes on 2026-09-07 while `--cap-ms` sat there bounding only the
closure.

The bound here is on the HARNESS, not inside the tableau: the call runs
in its own task and the judge stops waiting after `refuteMs`. The
abandoned task keeps running until the process exits — Lean cannot
interrupt a pure computation, and `IO.cancel` is a request a
`partial def` loop never observes — so this buys a bounded WALL CLOCK
per case, not bounded total work. It is stated that way because a
reader who assumed otherwise would mis-read a long run's CPU time.

A timed-out call returns the same verdict a budget-out returns: no
verdict. The refuter then decides nothing, and the closure's verdict
stands, which is the withholding rule the module header states. So the
bound can only LOSE refutations; it can never manufacture one. Every
timeout prints a `REFUTER-WALLCLOCK` line, so a score computed under it
says which cases it withheld on. -/

/-- Default wall clock for one refuter call, overridable with
`--refute-ms N`. -/
def defaultRefuteMs : Nat := 20000

/-- Poll a task to completion or to `steps` five-millisecond waits. -/
def pollTask {α : Type} (t : Task (Except IO.Error α)) (steps : Nat)
    : IO (Option α) := do
  let mut got : Option α := none
  let mut done := false
  for _ in [0:steps] do
    if !done then
      if ← IO.hasFinished t then
        done := true
        match t.get with
        | .ok v => got := some v
        | .error _ => got := none
      else
        IO.sleep 5
  pure got

/-- `Refute.refute` under the wall clock. The `match` inside the task
is what FORCES the result: `pure (refute …)` would hand back an
unevaluated thunk and the work would happen in the polling thread. -/
def refuteBounded (ms : Nat) (label : String) (g : Graph) (rb : Nat)
    : IO (Option Bool) := do
  let t ← IO.asTask (do
    match L4Factoidal.OWL.Refute.refute g rb with
    | some true  => pure (some true)
    | some false => pure (some false)
    | none       => pure none)
  match ← pollTask t (ms / 5 + 1) with
  | some v => pure v
  | none =>
    IO.cancel t
    IO.println s!"REFUTER-WALLCLOCK {label}: abandoned after {ms} ms \
({g.length} triples, budget {rb}); no verdict"
    pure none

def refuteEntailsWhy (closure : Graph) (gc : Graph) (rb : Nat) : RefuteWhy :=
  match L4Factoidal.OWL.Refute.negationGoals (renameConclusionBNodes gc) with
  | none       => .noGoals
  | some goals =>
    let step (acc : RefuteWhy) (goal : Graph) : RefuteWhy :=
      match acc with
      | .entailed =>
        match L4Factoidal.OWL.Refute.tableauConsistent (closure ++ goal) rb with
        | some false => .entailed      -- this conjunct is entailed
        | some true  => .countermodel  -- countermodel: not entailed
        | none       => .budget        -- budget out: indeterminate
      | other => other
    goals.foldl step .entailed

/-- `refuteEntailsWhy` under the same wall clock; a timeout is
`.budget`, the verdict that withholds. -/
def refuteEntailsWhyBounded (ms : Nat) (label : String) (closure : Graph)
    (gc : Graph) (rb : Nat) : IO RefuteWhy := do
  let t ← IO.asTask (do
    match refuteEntailsWhy closure gc rb with
    | .entailed     => pure RefuteWhy.entailed
    | .countermodel => pure RefuteWhy.countermodel
    | .budget       => pure RefuteWhy.budget
    | .noGoals      => pure RefuteWhy.noGoals)
  match ← pollTask t (ms / 5 + 1) with
  | some v => pure v
  | none =>
    IO.cancel t
    IO.println s!"REFUTER-WALLCLOCK {label}: abandoned after {ms} ms \
({closure.length} triples, budget {rb}); no verdict"
    pure RefuteWhy.budget

/-! ## Certificates for refutations (`--dl`)

Design record `docs/designissues/2026-10-10-owl-dl-refutation-certificates.md`.
For every unit the refuter decided, the probe asks `Refute.certify` for a
checked certificate and prints `PROVED-BY-CERTIFICATE` or
`DECIDED-BY-REFUTER (unchecked)`. The certificate run repeats the
refuter's search on the same graph; it never changes the unit's
verdict. A run that exceeds the wall clock is `unchecked`. -/

/-- Default wall clock for one certificate run (search plus check),
not a flag: a timeout is reported as `unchecked` with the time. -/
def defaultCertMs : Nat := 20000

def certOutcomeOf : L4Factoidal.OWL.Refute.CertOutcome → L4Factoidal.OWL.Refute.CertOutcome
  | .proved => .proved
  | .unchecked r => .unchecked r
  | .notRefuted => .notRefuted

/-- `Refute.certify` under the wall clock. -/
def certifyBounded (ms : Nat) (g : Graph) (rb : Nat)
    : IO L4Factoidal.OWL.Refute.CertOutcome := do
  let t ← IO.asTask (pure (certOutcomeOf (L4Factoidal.OWL.Refute.certify g rb)))
  match ← pollTask t (ms / 5 + 1) with
  | some v => pure v
  | none =>
    IO.cancel t
    pure (.unchecked s!"certificate run abandoned after {ms} ms")

/-- How the refuter refuted `g`, under the wall clock. -/
def profileBounded (ms : Nat) (g : Graph) (rb : Nat) : IO String := do
  let t ← IO.asTask (pure ((L4Factoidal.OWL.Refute.refutationProfileLine g rb).getD "not refuted"))
  match ← pollTask t (ms / 5 + 1) with
  | some v => pure v
  | none => IO.cancel t; pure s!"profile run abandoned after {ms} ms"

/-- An entailment decided by refutation is certified when EVERY negation
goal's refutation is (`refuteEntailsWhy` asks the same goals). Soundness
of the reduction to the goals is obligation O3 of the design record. -/
def certifyEntailsBounded (ms : Nat) (closure gc : Graph) (rb : Nat)
    : IO (L4Factoidal.OWL.Refute.CertOutcome × String) := do
  match L4Factoidal.OWL.Refute.negationGoals (renameConclusionBNodes gc) with
  | none => pure (.unchecked "no negation goals", "no negation goals")
  | some goals =>
    let mut k := 0
    let mut profs : List String := []
    let mut out : L4Factoidal.OWL.Refute.CertOutcome := .proved
    for goal in goals do
      k := k + 1
      let gg := closure ++ goal
      profs := profs ++ [s!"goal {k}: " ++ (← profileBounded ms gg rb)]
      match out with
      | .proved =>
          match ← certifyBounded ms gg rb with
          | .proved => pure ()
          | .unchecked r =>
              out := .unchecked s!"goal {k} of {goals.length}: {r}"
              if (← IO.getEnv "OWL_CERT_DEBUG").isSome then
                IO.println s!"CERT-DEBUG goal {k}: {L4Factoidal.OWL.Refute.certifyDebug gg rb}"
          | .notRefuted => out := .unchecked s!"goal {k} of {goals.length}: not refuted on the certificate run"
      | _ => pure ()
    pure (out, String.intercalate "; " profs)

/-- The comprehension / existential-witness layer, applied ONCE over a
stable closure, then one plain re-closure. Shared by the positive judge
and, under a refuter regime, by the negative judge's cross-check, so
both ask the refuter about the same graph. -/
def withComprehension (r0 : ClosureResult) (capMs : Nat) : IO ClosureResult := do
  let gw := L4Factoidal.OWL.Comp.comprehensionLayer r0.graph
  if gw.length == r0.graph.length then pure r0 else
    let t2 ← IO.monoMsNow
    let r2 ← closureIO gw closureFuel (t2 + capMs)
    pure { r2 with rounds := r0.rounds + r2.rounds,
                   capped := r0.capped || r2.capped }

def judgePositive (cat : Catalog) (c : Case) (capMs : Nat) (rg : Regime) (rb : Nat)
    (rms : Nat) (strict : Bool)
    : IO Verdict := do
  if isFunctionalUnread c then return Verdict.same (.unsupported "functional-syntax") {}
  match (match c.conclusion with
         | some ctxt => parseDoc "conclusion" c.iri ctxt
         | none => match altGraph c.fsConclusionText c.owlXmlConclusion with
             | some g => .ok g
             | none   => .error "harness: no RDF/XML conclusion") with
    | .error e => return Verdict.same (.fail e) { parseFailures := 1 }
    | .ok gc0 =>
      if gc0.isEmpty then
        return Verdict.same (.fail "parser: conclusion parsed to zero triples")
                 { parseFailures := 1 }
      let (res, m) ← premiseClosure cat c capMs rg
      match res with
      | .error o => return Verdict.same o m
      | .ok r0 =>
        -- The comprehension / existential-witness layer, applied ONCE
        -- over the stable closure and to PositiveEntailmentTest only
        -- (`L4Factoidal/OWL/Comprehension.lean` header: folding it into
        -- the fixpoint costs the refuter its budget, measured in F* at
        -- 124 pass, 3 fail -> 63 pass, 64 fail on DL
        -- `type-inconsistency.rdf`). One plain re-closure afterwards
        -- lets ordinary rows see the witnesses' shape triples; it does
        -- NOT re-run the layer, so this cannot iterate.
        let r ← withComprehension r0 capMs
        let gc := if isDirectOnly c then excludeAnnotationTriples gc0 else gc0
        let m := { m with triplesParsed := m.triplesParsed + gc0.length }
        -- `strict`: one mapping for the whole conclusion graph
        -- (RDF 1.1 Semantics interpolation lemma). Otherwise the
        -- per-triple wildcard. The strict rule is stronger, so the
        -- witness triple reported on failure is still the first
        -- triple with NO witness at all, when one exists; when every
        -- triple has one but no single mapping serves them all, the
        -- reason names that.
        let contained :=
          if strict then graphInClosure? r.graph gc == some true
          else gc.all (fun t => inClosure r.graph t)
        if contained then return Verdict.same .pass m else
        let why :=
          match gc.find? (fun t => !inClosure r.graph t) with
          | some t => s!"missing {showTriple t}"
          | none   =>
            if graphInClosure? r.graph gc == none then
              "match-budget: the single-mapping search ran out of steps"
            else "no single blank-node mapping serves every conclusion triple"
        -- The verdict the CLOSURE alone reaches. It is what the score
        -- line for the RL profile reports, whatever the refuter then
        -- says.
        let closureOutcome : Harness.Outcome :=
          if r.capped then
            .fail s!"cap: closure budget hit after {r.rounds} rounds ({r.graph.length} triples); {why}"
          else
            .fail s!"closure-gap: {why} (closure {r.graph.length} triples, {r.rounds} rounds)"
        if !rg.refuter then return Verdict.same closureOutcome m
        -- Containment did not hold and the regime allows the
        -- conformance relation itself to be tried: entailment by
        -- refutation. Only `entailed` overrides; anything else leaves
        -- the containment verdict in place.
        let w ← refuteEntailsWhyBounded rms c.id r.graph gc rb
        let m := { m with peNoGoals := m.peNoGoals + (if w == .noGoals then 1 else 0),
                          peBudget := m.peBudget + (if w == .budget then 1 else 0),
                          peCountermodel :=
                            m.peCountermodel + (if w == .countermodel then 1 else 0) }
        if w == .entailed then
          -- Evidence line, one per fallback pass. `premise_alone` is
          -- falsification test 2 of the decision document: a premise
          -- closure that is ITSELF refuted entails everything, so a
          -- pass on such a case proves nothing about the conclusion.
          -- `premise_alone=false` is the reading that keeps the pass
          -- meaningful.
          let alone := (← refuteBounded rms c.id r.graph rb) == some false
          IO.println s!"PE-BY-REFUTATION {c.id}: premise_alone_refuted={alone} \
(closure {r.graph.length} triples)"
          let (cert, prof) ← certifyEntailsBounded defaultCertMs r.graph gc rb
          return { regime := .pass, closure := closureOutcome,
                   measure := { m with clashes := m.clashes + 1 },
                   cert := some cert, profile := some prof }
        else
          -- Named, not silent: a fail the refuter could not even ask
          -- about reads differently from one it asked and lost.
          IO.println s!"PE-REFUTER-WITHHELD {c.id}: {repr w}"
          return { regime := closureOutcome, closure := closureOutcome, measure := m }

def judgeNegative (cat : Catalog) (c : Case) (capMs : Nat) (rg : Regime) (rb : Nat)
    (rms : Nat) (strict : Bool)
    : IO Verdict := do
  if isFunctionalUnread c then return Verdict.same (.unsupported "functional-syntax") {}
  match (match c.nonConclusion with
         | some ctxt => parseDoc "non-conclusion" c.iri ctxt
         | none => match altGraph c.fsNonConclusionText c.owlXmlNonConclusion with
             | some g => .ok g
             | none   => .error "harness: no RDF/XML non-conclusion") with
    | .error e => return Verdict.same (.fail e) { parseFailures := 1 }
    | .ok gc =>
      if gc.isEmpty then
        return Verdict.same (.fail "parser: non-conclusion parsed to zero triples")
                 { parseFailures := 1 }
      let (res, m) ← premiseClosure cat c capMs rg
      match res with
      | .error o => return Verdict.same o m
      | .ok r =>
        let m := { m with triplesParsed := m.triplesParsed + gc.length }
        let contained :=
          if strict then graphInClosure? r.graph gc == some true
          else gc.all (fun t => inClosure r.graph t)
        if !contained then
          if r.capped then
            return Verdict.same (.fail s!"cap: absence verdict on a closure that hit the budget after {r.rounds} rounds") m
          else if !rg.refuter || isRdfBasedOnly c || !c.species.contains "DL" then
            return Verdict.same .pass m
          else
            -- Under a refuter regime the engine answers "entailed" on
            -- containment OR on refutation of the negated conclusion
            -- (`judgePositive`). A NegativeEntailmentTest is the case
            -- where that answer MUST NOT be True (OWL 2 Conformance
            -- §3.1.2.2), so the same refutation is asked here. A refuter
            -- scored only on PositiveEntailmentTests cannot be caught
            -- claiming an entailment that does not hold.
            --
            -- The refuter decides the Direct Semantics, so the check is
            -- made only where the catalog says that semantics applies
            -- (`test:semantics DIRECT`) to OWL 2 DL inputs
            -- (`test:species DL`; Conformance §2.2.1 defines Direct
            -- Semantics entailment over ontology structures that satisfy
            -- the OWL 2 Syntax §3 restrictions). `WebOnt-Class-005` and
            -- `WebOnt-Restriction-005` are RDF-BASED only, and their
            -- `-direct` alternatives are PositiveEntailmentTests;
            -- `WebOnt-Ontology-003` is FULL only, and its non-conclusion
            -- differs from the premise's consequences only by an
            -- `owl:Ontology` triple, which is no axiom.
            let rc ← withComprehension r capMs
            let w ← refuteEntailsWhyBounded rms c.id rc.graph gc rb
            let m := { m with neChecked := m.neChecked + 1 }
            if w == .entailed then
              IO.println s!"NEGATIVE-REFUTER-ENTAILED {c.id}: the tableau refuted every negation goal of a non-conclusion"
              return { regime := .fail s!"refuter: the tableau claims an entailment the catalog denies ({rc.graph.length} triples)",
                       closure := .pass, measure := m }
            else return Verdict.same .pass m
        else
          return Verdict.same (.fail s!"closure-gap: every non-conclusion triple was derived (unexpected entailment)") m

def judgeConsistency (cat : Catalog) (c : Case) (capMs : Nat) (rg : Regime) (rb : Nat)
    (rms : Nat) : IO Verdict := do
  if isFunctionalUnread c then return Verdict.same (.unsupported "functional-syntax") {}
  let (res, m) ← premiseClosure cat c capMs rg
  match res with
  | .error o => return Verdict.same o m
  | .ok r =>
    let clash := detectClashPlusI r.index
    -- Where the refuter is on it is consulted here too. A refutation
    -- of a premise the catalog asserts CONSISTENT is a defect in the
    -- refuter, and it has to be visible as a failure — a refuter
    -- scored only on the cases it is meant to close cannot be caught
    -- fabricating a contradiction.
    let refuted ←
      if rg.refuter then
        pure ((← refuteBounded rms c.id r.graph rb) == some false)
      else pure false
    let m := { m with clashes := m.clashes + (if clash then 1 else 0) }
    let closureOutcome : Harness.Outcome :=
      if clash then
        .fail s!"clash: detectClash fired on a premise asserted consistent ({r.graph.length} triples)"
      else if r.capped then
        .fail s!"cap: absence verdict on a closure that hit the budget after {r.rounds} rounds"
      else .pass
    if clash then return Verdict.same closureOutcome m
    else if refuted then
      IO.println s!"CONSISTENCY-REFUTER-CLASH {c.id}: the tableau refuted a premise asserted consistent"
      return { regime := .fail s!"clash: the tableau refuted a premise asserted consistent ({r.graph.length} triples)",
               closure := closureOutcome, measure := m }
    else return Verdict.same closureOutcome m

/-- The DL path of an InconsistencyTest: the premise closure of the
regime, its clash rows, then the refuter and the certificate run. It
reads no `test:semantics` annotation; `judgeInconsistency` adds the
`--dl` skip of RDF-BASED-only cases, and the balanced line of
`--rdf-based` (issue 732) calls this directly. -/
def judgeInconsistencyDl (cat : Catalog) (c : Case) (capMs : Nat) (rg : Regime) (rb : Nat)
    (rms : Nat) : IO Verdict := do
  if isFunctionalUnread c then return Verdict.same (.unsupported "functional-syntax") {}
  let (res, m) ← premiseClosure cat c capMs rg
  match res with
  | .error o => return Verdict.same o m
  | .ok r =>
    let clash := detectClashPlusI r.index
    let refuted ←
      if rg.refuter then
        pure ((← refuteBounded rms c.id r.graph rb) == some false)
      else pure false
    let m := { m with clashes := m.clashes + (if clash || refuted then 1 else 0) }
    let closureOutcome : Harness.Outcome :=
      if clash then .pass
      else if r.capped then
        .fail s!"cap: no clash on a closure that hit the budget after {r.rounds} rounds"
      else
        .fail s!"closure-gap: no clash row fired on a premise asserted inconsistent ({r.graph.length} triples, {r.rounds} rounds)"
    if clash then return Verdict.same .pass m
    else if refuted then
      IO.println s!"INCONSISTENCY-BY-REFUTATION {c.id}: no RL clash row fired; \
the tableau refuted the premise closure ({r.graph.length} triples)"
      let cert ← certifyBounded defaultCertMs r.graph rb
      let prof ← profileBounded defaultCertMs r.graph rb
      if (← IO.getEnv "OWL_CERT_DEBUG").isSome && !cert.isProved then
        IO.println s!"CERT-DEBUG {c.id}: {L4Factoidal.OWL.Refute.certifyDebug r.graph rb}"
      return { regime := .pass, closure := closureOutcome, measure := m,
               cert := some cert, profile := some prof }
    else return Verdict.same closureOutcome m

def judgeInconsistency (cat : Catalog) (c : Case) (capMs : Nat) (rg : Regime) (rb : Nat)
    (rms : Nat) : IO Verdict := do
  if isFunctionalUnread c then return Verdict.same (.unsupported "functional-syntax") {}
  if isRdfBasedOnly c then return Verdict.same (.skip "semantics-rdf-based-only") {}
  judgeInconsistencyDl cat c capMs rg rb rms

def testTypes : List String :=
  ["PositiveEntailmentTest", "NegativeEntailmentTest", "ConsistencyTest", "InconsistencyTest"]

def judge (cat : Catalog) (c : Case) (capMs : Nat) (rg : Regime) (rb : Nat)
    (rms : Nat) (strict : Bool)
    : String → IO Verdict
  | "PositiveEntailmentTest" => judgePositive cat c capMs rg rb rms strict
  | "NegativeEntailmentTest" => judgeNegative cat c capMs rg rb rms strict
  | "ConsistencyTest"        => judgeConsistency cat c capMs rg rb rms
  | "InconsistencyTest"      => judgeInconsistency cat c capMs rg rb rms
  | ty                       => pure (Verdict.same (.unsupported s!"test type {ty}") {})

/-- The cause tag of a FAIL reason: the text before the first `:`. -/
def causeOf (reason : String) : String :=
  match reason.splitOn ":" with
  | c :: _ :: _ => c
  | _           => "other"

/-! ## Breakdown reporting (added 2026-10-10; REPORTING ONLY)

No verdict, no count and no existing summary line depends on this
section. It prints extra lines that SPLIT the units of a regime and a
catalog by what the catalog says about each case, so that one score is
readable per facet. Every line uses the score-line grammar of the line
it splits ("N pass, M fail, ... (out of T)"), and the lines of one
facet add up to the catalog line.

* `BY-STATUS`: `test:status` of the case (OWL 2 Conformance 3.2.8 and
  section 4). Approved cases are the official test repository. A
  Proposed case is a case the Working Group did not decide. An
  Extracredit case is approved, and "there is no expectation that any
  implementation will successfully run" it (section 4).
* `BY-SPECIES`: DL when `test:species` names DL; FULL-only when it names
  FULL and not DL (OWL 2 Conformance 3.2.5).
* `BY-PROFILE` (RL closure regime only): the case is annotated
  `test:profile RL`, or not (OWL 2 Conformance 3.2.6).
* `IN-SCOPE`: the units inside the conformance claim of the regime
  (`Scope`, below). A unit outside the claim stays counted in the
  existing lines; the new line only adds a view (issue 721: the FULL-only
  units are counted where they were).
* `FAILING-UNITS` and `FAILING-UNIT`: every failing unit, with its
  status and species, so that no failure is hidden by a split.

The facts are read from the catalog by `readCase`, in the same pass as
every other field of `Case`. -/

/-- The facts about one unit's case that the breakdown reads. -/
structure UnitFacts where
  caseId    : String
  ty        : String
  /-- Approved, Proposed, Extracredit, or other (Rejected or absent). -/
  status    : String
  /-- DL, FULL-only, or none (no `test:species`). -/
  species   : String
  /-- `test:profile` names RL. -/
  rlProfile : Bool
  /-- `test:semantics` names DIRECT. -/
  direct    : Bool
deriving Repr

/-- The status buckets, in print order. -/
def statusBuckets : List String := ["Approved", "Proposed", "Extracredit", "other"]

def statusOf (c : Case) : String :=
  match ["Approved", "Proposed", "Extracredit"].find? (fun b => c.status.contains b) with
  | some b => b
  | none   => "other"

def speciesOf (c : Case) : String :=
  if c.species.contains "DL" then "DL"
  else if c.species.contains "FULL" then "FULL-only"
  else "none"

def UnitFacts.ofCase (c : Case) (ty : String) : UnitFacts :=
  { caseId := c.id, ty := ty, status := statusOf c, species := speciesOf c,
    rlProfile := c.profiles.contains "RL", direct := c.semantics.contains "DIRECT" }

/-- The conformance claim a regime makes, as a predicate on a unit. -/
inductive Scope where
  /-- RL closure alone. The OWL 2 RL entailment checker is complete for
  OWL 2 RL ontologies (OWL 2 Conformance 2.2.1); the cases annotated
  `test:profile RL` are those (3.2.6). -/
  | rlProfile
  /-- A regime with the refuter: the OWL 2 DL entailment checker under
  the Direct Semantics. It takes OWL 2 DL documents (2.2.1, 3.2.5), and
  a test applies to it when it names DIRECT (3.2.4). -/
  | directDl
  /-- The RDF-Based Semantics regime (issue 721): it judges OWL 2 Full
  documents, which is every case, so only the status selects. -/
  | rdfBased
deriving DecidableEq

def Scope.inScope : Scope → UnitFacts → Bool
  | .rlProfile, f => f.status == "Approved" && f.rlProfile
  | .directDl,  f => f.status == "Approved" && f.species == "DL" && f.direct
  | .rdfBased,  f => f.status == "Approved"

def Scope.describe : Scope → String
  | .rlProfile => "status Approved, case annotated test:profile RL"
  | .directDl  => "status Approved, species DL, semantics DIRECT"
  | .rdfBased  => "status Approved"

/-- The claim of a `runCatalog` regime: the refuter makes it the DL
claim; the closure alone makes it the RL claim. -/
def scopeOfRegime (r : Regime) : Scope := if r.refuter then .directDl else .rlProfile

/-- The tag in square brackets on the new lines. -/
def regimeTag (r : Regime) : String :=
  if r.refuter && r.materialise then "dl"
  else if r.refuter then "rl-refute"
  else "rl-closure"

/-- The breakdown lines of one catalog under one regime. `units` pairs
the facts of every unit with its outcome `ω`; `bump` adds one outcome to
a tally `σ`; `line` prints a tally in the grammar of the regime's own
score line. -/
def breakdownLines {ω σ : Type} (name tag : String) (scope : Scope)
    (units : List (UnitFacts × ω)) (empty : σ) (bump : σ → ω → σ)
    (line : String → σ → String) : List String :=
  let tally (keep : UnitFacts → Bool) : σ :=
    units.foldl (fun s p => if keep p.1 then bump s p.2 else s) empty
  let byStatus := statusBuckets.map fun b =>
    line s!"BY-STATUS {name} [{tag}] {b}" (tally (fun f => f.status == b))
  let speciesKeys := ["DL", "FULL-only"] ++
    (if units.any (fun p => p.1.species == "none") then ["none"] else [])
  let bySpecies := speciesKeys.map fun k =>
    line s!"BY-SPECIES {name} [{tag}] {k}" (tally (fun f => f.species == k))
  let byProfile :=
    if scope == .rlProfile then
      [line s!"BY-PROFILE {name} [{tag}] RL" (tally (fun f => f.rlProfile)),
       line s!"BY-PROFILE {name} [{tag}] not-RL" (tally (fun f => !f.rlProfile))]
    else []
  let inScope :=
    [line s!"IN-SCOPE {name} [{tag}] {scope.describe}" (tally scope.inScope)]
  byStatus ++ bySpecies ++ byProfile ++ inScope

/-- The block that names every failing unit. `failing` pairs the facts of
a failing unit with a note (empty, or the local override that counts it
apart). The header is printed when there is no failing unit too, so an
absence is visible. -/
def failingLines (name tag : String) (scope : Scope) (total : Nat)
    (failing : List (UnitFacts × String)) : List String :=
  s!"FAILING-UNITS {name} [{tag}]: {failing.length} (out of {total})" ::
  failing.map fun (f, note) =>
    s!"  FAILING-UNIT {name} [{tag}] {f.caseId} [{f.ty}]: status {f.status}, \
species {f.species}, in scope {if scope.inScope f then "yes" else "no"}{note}"

/-- The sentences that say what the `IN-SCOPE` lines of a regime count.
Printed once per run, after the totals. -/
def scopeLines (tag : String) : Scope → List String
  | .rlProfile =>
      [s!"SCOPE [{tag}]: IN-SCOPE selects Approved units labelled RL. This is a fixture subset.",
       s!"SCOPE [{tag}]: an OWL 2 RL checker takes Full inputs (§2.2.1). No completeness claim follows.",
       s!"SCOPE [{tag}]: TOTAL adds overlapping catalogues. Use all.rdf for unique units."]
  | .directDl =>
      [s!"SCOPE [{tag}]: an IN-SCOPE line counts the units of cases with status Approved, species DL \
and semantics DIRECT. The OWL 2 DL entailment checker takes OWL 2 DL documents \
(OWL 2 Conformance 2.2.1, 3.2.4, 3.2.5).",
       s!"SCOPE [{tag}]: a unit of a FULL-only case is judged in the RDF-Based regime \
(https://github.com/danbri/factoidal/issues/721). It stays counted in the other lines of this run. \
A Proposed or Extracredit unit is not inside the claim (OWL 2 Conformance 3.2.8, section 4).",
       s!"SCOPE [{tag}]: a TOTAL line adds catalogs that overlap."]
  | .rdfBased =>
      [s!"SCOPE [{tag}]: an IN-SCOPE line counts the units with status Approved. Every case is an \
OWL 2 Full document. A pass is a proved entailment or a proved inconsistency; a not-refuted unit \
is never a pass."]

/-! ### Guards for the reporting functions

Positive and negative: a `Scope.inScope` that answers yes for every
unit, a status or species bucket that is mis-assigned, or a split that
drops or repeats a unit, fails the build. The six cases cover every
branch: an Approved DL case that is RL, a Proposed FULL-only case, an
Extracredit DL case, a case without status, an Approved FULL-only case,
and an Approved DL case that is not DIRECT. -/

private def gCase (id : String) (st sp sem pr : List String) : Case :=
  { id := id, status := st, species := sp, semantics := sem, profiles := pr }

private def gA : Case := gCase "a" ["Approved"] ["FULL", "DL"] ["DIRECT", "RDF-BASED"] ["RL"]
private def gB : Case := gCase "b" ["Proposed"] ["FULL"] ["DIRECT", "RDF-BASED"] []
private def gC : Case := gCase "c" ["Extracredit"] ["FULL", "DL"] ["DIRECT"] []
private def gD : Case := gCase "d" [] ["FULL"] [] []
private def gE : Case := gCase "e" ["Approved"] ["FULL"] ["DIRECT", "RDF-BASED"] []
private def gF : Case := gCase "f" ["Approved"] ["FULL", "DL"] ["RDF-BASED"] []

private def gUnits : List (UnitFacts × Harness.Outcome) :=
  [(UnitFacts.ofCase gA "ConsistencyTest", .pass),
   (UnitFacts.ofCase gB "PositiveEntailmentTest", .fail "x"),
   (UnitFacts.ofCase gC "InconsistencyTest", .fail "y"),
   (UnitFacts.ofCase gD "ConsistencyTest", .pass),
   (UnitFacts.ofCase gE "ConsistencyTest", .pass),
   (UnitFacts.ofCase gF "ConsistencyTest", .fail "z")]

private def gLines (sc : Scope) (tag : String) : List String :=
  breakdownLines "g.rdf" tag sc gUnits ({} : Harness.Score) (fun s o => s.bump o)
    Harness.Score.line

#guard [gA, gB, gC, gD].map statusOf == ["Approved", "Proposed", "Extracredit", "other"]
#guard [gA, gB, gD].map speciesOf == ["DL", "FULL-only", "FULL-only"]
#guard speciesOf (gCase "z" [] [] [] []) == "none"
-- Direct Semantics claim: Approved, DL and DIRECT. Each of the five other
-- cases fails one condition.
#guard [gA, gB, gC, gD, gE, gF].map (fun c => Scope.directDl.inScope (UnitFacts.ofCase c "ConsistencyTest"))
  == [true, false, false, false, false, false]
-- RL claim: Approved and annotated profile RL.
#guard [gA, gB, gC, gD, gE, gF].map (fun c => Scope.rlProfile.inScope (UnitFacts.ofCase c "ConsistencyTest"))
  == [true, false, false, false, false, false]
-- RDF-Based claim: status Approved only.
#guard [gA, gB, gC, gD, gE, gF].map (fun c => Scope.rdfBased.inScope (UnitFacts.ofCase c "ConsistencyTest"))
  == [true, false, false, false, true, true]
#guard gLines .directDl "dl" ==
  ["BY-STATUS g.rdf [dl] Approved: 2 pass, 1 fail, 0 skip, 0 unsupported (out of 3)",
   "BY-STATUS g.rdf [dl] Proposed: 0 pass, 1 fail, 0 skip, 0 unsupported (out of 1)",
   "BY-STATUS g.rdf [dl] Extracredit: 0 pass, 1 fail, 0 skip, 0 unsupported (out of 1)",
   "BY-STATUS g.rdf [dl] other: 1 pass, 0 fail, 0 skip, 0 unsupported (out of 1)",
   "BY-SPECIES g.rdf [dl] DL: 1 pass, 2 fail, 0 skip, 0 unsupported (out of 3)",
   "BY-SPECIES g.rdf [dl] FULL-only: 2 pass, 1 fail, 0 skip, 0 unsupported (out of 3)",
   "IN-SCOPE g.rdf [dl] status Approved, species DL, semantics DIRECT: 1 pass, 0 fail, 0 skip, 0 unsupported (out of 1)"]
#guard gLines .rlProfile "rl-closure" ==
  ["BY-STATUS g.rdf [rl-closure] Approved: 2 pass, 1 fail, 0 skip, 0 unsupported (out of 3)",
   "BY-STATUS g.rdf [rl-closure] Proposed: 0 pass, 1 fail, 0 skip, 0 unsupported (out of 1)",
   "BY-STATUS g.rdf [rl-closure] Extracredit: 0 pass, 1 fail, 0 skip, 0 unsupported (out of 1)",
   "BY-STATUS g.rdf [rl-closure] other: 1 pass, 0 fail, 0 skip, 0 unsupported (out of 1)",
   "BY-SPECIES g.rdf [rl-closure] DL: 1 pass, 2 fail, 0 skip, 0 unsupported (out of 3)",
   "BY-SPECIES g.rdf [rl-closure] FULL-only: 2 pass, 1 fail, 0 skip, 0 unsupported (out of 3)",
   "BY-PROFILE g.rdf [rl-closure] RL: 1 pass, 0 fail, 0 skip, 0 unsupported (out of 1)",
   "BY-PROFILE g.rdf [rl-closure] not-RL: 2 pass, 3 fail, 0 skip, 0 unsupported (out of 5)",
   "IN-SCOPE g.rdf [rl-closure] status Approved, case annotated test:profile RL: 1 pass, 0 fail, 0 skip, 0 unsupported (out of 1)"]
-- The lines of one facet add up to the catalog: 6 units in each split.
#guard (["Approved", "Proposed", "Extracredit", "other"].map fun b =>
    (gUnits.filter (fun p => p.1.status == b)).length).foldl (· + ·) 0 == gUnits.length
#guard (["DL", "FULL-only", "none"].map fun k =>
    (gUnits.filter (fun p => p.1.species == k)).length).foldl (· + ·) 0 == gUnits.length
-- The failing block names each failing unit with its status, species and scope.
#guard failingLines "g.rdf" "dl" .directDl 6
    ((gUnits.filter (fun p => p.2.isFail)).map (fun p => (p.1, ""))) ==
  ["FAILING-UNITS g.rdf [dl]: 3 (out of 6)",
   "  FAILING-UNIT g.rdf [dl] b [PositiveEntailmentTest]: status Proposed, species FULL-only, in scope no",
   "  FAILING-UNIT g.rdf [dl] c [InconsistencyTest]: status Extracredit, species DL, in scope no",
   "  FAILING-UNIT g.rdf [dl] f [ConsistencyTest]: status Approved, species DL, in scope no"]
#guard failingLines "g.rdf" "dl" .directDl 1 [(UnitFacts.ofCase gA "ConsistencyTest", "")] ==
  ["FAILING-UNITS g.rdf [dl]: 1 (out of 1)",
   "  FAILING-UNIT g.rdf [dl] a [ConsistencyTest]: status Approved, species DL, in scope yes"]
-- No failing unit: the header is printed, with 0.
#guard failingLines "g.rdf" "dl" .directDl 6 [] == ["FAILING-UNITS g.rdf [dl]: 0 (out of 6)"]

/-! ## Per-catalog run -/

structure CatalogResult where
  /-- The regime's score: what closure-or-refutation decided. -/
  score    : Harness.Score := {}
  /-- The score the CLOSURE alone reached on the same units. Equal to
  `score` whenever the refuter is off. This is the number the OWL 2 RL
  profile's completeness claim is about, and it is kept separate so
  that claim stays statable. -/
  closureScore : Harness.Score := {}
  perType  : List (String × Harness.Score) := []
  perTypeClosure : List (String × Harness.Score) := []
  measure  : Measure := {}
  fails    : List (String × String × String) := []  -- (cause, id, reason)
  /-- Units the refuter turned from a closure FAIL into a PASS. -/
  refuterPasses : Nat := 0
  /-- Units the refuter turned from a closure PASS into a FAIL. Only
  the ConsistencyTest line can do this, and only when the refuter
  fabricates a contradiction, so a non-zero count here is a defect
  report, not a score. -/
  refuterFlips  : Nat := 0
  /-- Of `refuterPasses`: certificate-checked, and not, with the
  reasons of the second. -/
  certProved    : Nat := 0
  certUnchecked : Nat := 0
  certReasons   : List (String × Nat) := []
  /-- The clash sources and branch kinds of the refuter-decided units,
  counted (`Refute.refutationProfileLine`). -/
  profiles      : List (String × Nat) := []
  units    : Nat := 0
  wallMs   : Nat := 0
  /-- The facts and the regime's outcome of every unit, for the
  breakdown lines (`breakdownLines`). Reporting only. -/
  unitFacts : List (UnitFacts × Harness.Outcome) := []

def bumpCount (l : List (String × Nat)) (k : String) : List (String × Nat) :=
  match l.find? (fun p => p.1 == k) with
  | some _ => l.map (fun p => if p.1 == k then (p.1, p.2 + 1) else p)
  | none   => l ++ [(k, 1)]

/-- The countable parts of a profile line: the graph-level check, or
each leaf clash source and each kind of branch point that occurred. -/
def profileKeys (pr : String) : List String :=
  if pr.startsWith "graph-level" || pr.startsWith "counting" then [pr]
  else
    let words := (pr.splitOn " ").filter (· ≠ "")
    let leafPart := match pr.splitOn "leaves=[" with
      | _ :: rest :: _ => (rest.splitOn "]").headD ""
      | _ => ""
    let leaves := ((leafPart.splitOn ", ").filter (· ≠ "")).map (fun k => "leaf " ++ k)
    let branches := words.filterMap (fun w =>
      match w.splitOn "=" with
      | [k, v] => if (k == "unions" || k == "merges" || k == "nominal_choices" ||
                      k == "forced_identifications") && v != "0" then some ("uses " ++ k) else none
      | _ => none)
    (leaves ++ branches).eraseDups

def bumpType (l : List (String × Harness.Score)) (ty : String) (o : Harness.Outcome)
    : List (String × Harness.Score) :=
  match l.find? (fun p => p.1 == ty) with
  | some _ => l.map (fun p => if p.1 == ty then (p.1, p.2.bump o) else p)
  | none   => l ++ [(ty, Harness.Score.bump {} o)]

def runCatalog (name : String) (cat : Catalog) (capMs : Nat) (rg : Regime) (rb : Nat)
    (rms : Nat) (strict : Bool) (verbose : Bool) (slowMs : Nat := 0)
    : IO CatalogResult := do
  let t0 ← IO.monoMsNow
  let mut r : CatalogResult := {}
  for c in cat.cases do
    if c.types.any testTypes.contains then
      if let some e := rdfXmlPremiseDefect? c then IO.println (fixtureDefectLine c e)
    for ty in testTypes do
      if c.types.contains ty then
        let tu0 ← IO.monoMsNow
        let v ← judge cat c capMs rg rb rms strict ty
        let tu1 ← IO.monoMsNow
        -- `--slow-ms N`: name every unit that took N ms or more.
        if slowMs > 0 && tu1 - tu0 ≥ slowMs then
          IO.println s!"SLOW {c.id} [{ty}]: {tu1 - tu0} ms"
        let o := v.regime
        let m := v.measure
        let label := s!"{c.id} [{ty}]"
        -- A cap hit is named even when the unit still scored (a
        -- conclusion found before the budget, a clash on a truncated
        -- closure): the diagnostics count alone does not say WHICH case.
        if m.capHits > 0 then
          IO.println s!"CAP {label}: budget hit after {m.closureRounds} rounds \
(premise {m.triplesParsed} triples)"
        match o with
        | .pass => if verbose then IO.println (o.line label)
        | .fail reason =>
            IO.println (o.line label)
            r := { r with fails := r.fails ++ [(causeOf reason, c.id, reason)] }
        | _ => IO.println (o.line label)
        -- The unit's provenance, printed for every unit the two
        -- verdicts disagree on. A reader must be able to tell from
        -- the OUTPUT which units the closure derived and which the
        -- refuter decided; a document saying so is not enough.
        if v.regime != v.closure then
          match v.regime, v.closure with
          | .pass, .fail cr =>
              IO.println s!"DECIDED-BY-REFUTER {label}: the closure did not ({cr})"
              r := { r with refuterPasses := r.refuterPasses + 1 }
              -- The certificate verdict for the same unit, on its own
              -- line (design record 2026-10-10-owl-dl-refutation-certificates).
              match v.cert with
              | some .proved =>
                  IO.println s!"PROVED-BY-CERTIFICATE {label}"
                  r := { r with certProved := r.certProved + 1 }
              | some (.unchecked why) =>
                  IO.println s!"DECIDED-BY-REFUTER (unchecked) {label}: {why}"
                  r := { r with certUnchecked := r.certUnchecked + 1,
                                certReasons := bumpCount r.certReasons why }
              | some .notRefuted =>
                  IO.println s!"DECIDED-BY-REFUTER (unchecked) {label}: not refuted on the certificate run"
                  r := { r with certUnchecked := r.certUnchecked + 1,
                                certReasons := bumpCount r.certReasons "not refuted on the certificate run" }
              | none =>
                  IO.println s!"DECIDED-BY-REFUTER (unchecked) {label}: no certificate run"
                  r := { r with certUnchecked := r.certUnchecked + 1,
                                certReasons := bumpCount r.certReasons "no certificate run" }
              match v.profile with
              | some pr =>
                  IO.println s!"REFUTATION-PROFILE {label}: {pr}"
                  for part in profileKeys pr do
                    r := { r with profiles := bumpCount r.profiles part }
              | none => pure ()
          | .fail _, .pass =>
              IO.println s!"REFUTER-FLIPPED-TO-FAIL {label}: the closure passed it"
              r := { r with refuterFlips := r.refuterFlips + 1 }
          | _, _ => pure ()
        r := { r with score := r.score.bump o, perType := bumpType r.perType ty o,
                      closureScore := r.closureScore.bump v.closure,
                      perTypeClosure := bumpType r.perTypeClosure ty v.closure,
                      measure := r.measure.add m, units := r.units + 1,
                      unitFacts := r.unitFacts ++ [(UnitFacts.ofCase c ty, o)] }
  let t1 ← IO.monoMsNow
  r := { r with wallMs := t1 - t0 }
  -- Score lines. With the refuter off the two are the same run and
  -- only one line is printed. With it on BOTH are printed, always in
  -- this order and always labelled by the claim each supports.
  for ty in testTypes do
    match r.perType.find? (fun p => p.1 == ty) with
    | some (_, s) => IO.println (Harness.Score.line s!"{name} {ty}" s)
    | none => pure ()
  if rg.refuter then
    for ty in testTypes do
      match r.perTypeClosure.find? (fun p => p.1 == ty) with
      | some (_, s) =>
          IO.println (Harness.Score.line s!"{name} {ty} [closure alone]" s)
      | none => pure ()
    IO.println (Harness.Score.line s!"{name} [closure alone]" r.closureScore)
    IO.println (Harness.Score.line s!"{name} [closure or refutation]" r.score)
  else
    IO.println (Harness.Score.line name r.score)
  IO.println s!"HARNESS-DIAG-OWL {name}: cases={cat.cases.length} units={r.units} \
triples_parsed={r.measure.triplesParsed} closure_rounds={r.measure.closureRounds} \
clashes={r.measure.clashes} cap_hits={r.measure.capHits} \
parse_failures={r.measure.parseFailures} \
refuter_passes={r.refuterPasses} refuter_flips_to_fail={r.refuterFlips} \
pe_no_negation_goal={r.measure.peNoGoals} pe_refuter_budget={r.measure.peBudget} \
pe_countermodel={r.measure.peCountermodel} \
ne_refuter_checked={r.measure.neChecked} wall_ms={r.wallMs}"
  if rg.refuter then
    IO.println s!"CERTIFICATE {name}: {r.certProved} certificate-checked, \
{r.certUnchecked} unchecked (out of {r.refuterPasses} decided by refutation)"
    for (why, n) in r.certReasons do
      IO.println s!"  CERTIFICATE-UNCHECKED {name} ({n}): {why}"
    for (k, n) in r.profiles do
      IO.println s!"  REFUTATION-USES {name} ({n}): {k}"
  -- FAILs grouped by cause.
  let causes := (r.fails.map (·.1)).eraseDups
  for cause in causes do
    let these := r.fails.filter (fun f => f.1 == cause)
    IO.println s!"  FAIL-GROUP {name} {cause}: {these.length} — {String.intercalate ", " (these.map (·.2.1))}"
  -- Breakdown by status and species, then every failing unit with its
  -- status and species (reporting only; see `breakdownLines`).
  let tag := regimeTag rg
  let scope := scopeOfRegime rg
  for l in breakdownLines name tag scope r.unitFacts ({} : Harness.Score)
      (fun s o => s.bump o) Harness.Score.line do
    IO.println l
  for l in failingLines name tag scope r.units
      ((r.unitFacts.filter (fun p => p.2.isFail)).map (fun p => (p.1, ""))) do
    IO.println l
  return r

/-! ## Species (`--species`)

OWL 2 Conformance §2.2 (syntactic conformance) and the `test:species`
annotation of each test case: a case annotated `test:DL` is within OWL 2
DL; a case annotated only `test:FULL` is OWL 2 Full and not DL. The
verdict is `L4Factoidal.OWL.SyntaxDL.speciesIsDl`, a syntax-directed
check of the OWL 2 Mapping to RDF Graphs §3 (reverse mapping) and the
Structural Specification §11 (global restrictions) over the RDF graphs
of ALL the case's documents. The harness only reads documents and
compares the verdict with the annotation.

Which documents: the premise, and the conclusion or non-conclusion.
Two cases with the same premise differ in species when only their
conclusions differ (`WebOnt-I5.5-005` against `WebOnt-I5.5-006`), so the
conclusion document is part of the input, as it is for the F* runner
(`owl_runner.ml`, "Species mode").

The premise comes from `test:rdfXmlPremiseOntology`; when a case has
none, from `test:rdfXmlInputOntology` on the case itself (the import
test cases); when it has neither, from the functional-syntax premise,
read by `L4Factoidal.OWL.FS` and checked with the body checks only,
because a successful parse of `Ontology(...)` is the header evidence.
`owl:imports` is resolved against the import wrapper nodes the case
links with `test:importedOntology`. -/

/-- The input of one species verdict. -/
structure SpeciesDocs where
  functional    : Bool
  /-- The IRIs of the documents the catalog provides for this case:
  the `test:importedOntologyIRI` of each linked import wrapper. -/
  available     : List String := []
  pDoc          : Graph
  pMerged       : Graph
  hasConclusion : Bool
  cDoc          : Graph
  uMerged       : Graph

/-- The conclusion document of a case: the RDF/XML conclusion, else the
RDF/XML non-conclusion, else the functional-syntax ones. `none` when the
case has no conclusion document. `Except` carries a parse failure. -/
def conclusionDoc (c : Case) : Except String (Option Graph) :=
  match c.conclusion <|> c.nonConclusion with
  | some t =>
      match parseDoc "conclusion" c.iri t with
      | .ok g => .ok (some g)
      | .error e => .error e
  | none =>
      let fs := c.fsConclusionText <|> c.fsNonConclusionText
      let ox := c.owlXmlConclusion <|> c.owlXmlNonConclusion
      match fs, ox with
      | none, none => .ok none
      | _, _ =>
          match altGraph fs ox with
          | some g => .ok (some g)
          | none => .error "unsupported: functional-syntax or OWL/XML conclusion outside the grammar the reader accepts"

/-- The species documents of a case read from a functional-syntax
premise `pDoc` (and the functional-syntax or OWL/XML conclusion). -/
def speciesDocsFunctional (c : Case) (pDoc : Graph) : Except String SpeciesDocs :=
  match conclusionDoc c with
  | .error e => .error e
  | .ok none =>
      .ok { functional := true, pDoc := pDoc, pMerged := pDoc,
            hasConclusion := false, cDoc := [], uMerged := pDoc }
  | .ok (some g0) =>
      let cDoc := g0.prefixBnodes "c_"
      .ok { functional := true, pDoc := pDoc, pMerged := pDoc,
            hasConclusion := true, cDoc := cDoc, uMerged := pDoc ++ cDoc }

/-- Gather the documents of a case for the species verdict. -/
def speciesDocs (cat : Catalog) (c : Case) : Except String SpeciesDocs :=
  let allowed := c.imports.filterMap (fun w =>
    (cat.imports.find? (fun d => d.wrapper == w)).map (·.ontIri))
  match c.premise <|> c.inputOntology with
  | some ptxt =>
    match parseDoc "premise" c.iri ptxt with
    | .error e =>
        -- `rdfXmlPremiseDefect?`: the coordinator default of issue 721.
        -- The functional-syntax premise is read with the body checks,
        -- as for a case that has no RDF/XML premise.
        match normativeFsPremise? c with
        | some g => speciesDocsFunctional c g
        | none => .error e
    | .ok pDoc =>
      match loadImports cat.imports allowed pDoc [] (allowed.length + 1) with
      | .error e => .error e
      | .ok pMerged =>
        match conclusionDoc c with
        | .error e => .error e
        | .ok none =>
            .ok { functional := false, available := allowed, pDoc := pDoc, pMerged := pMerged,
                  hasConclusion := false, cDoc := [], uMerged := pMerged }
        | .ok (some g0) =>
            let cDoc := g0.prefixBnodes "c_"
            match loadImports cat.imports allowed (pDoc ++ cDoc) [] (allowed.length + 1) with
            | .error e => .error e
            | .ok uMerged =>
                .ok { functional := false, available := allowed, pDoc := pDoc,
                      pMerged := pMerged, hasConclusion := true, cDoc := cDoc,
                      uMerged := uMerged }
  | none =>
    let alt : Option (Option Graph) :=
      match c.fsPremiseText with
      | some ftxt => some (L4Factoidal.OWL.FS.parseFunctionalSyntax ftxt)
      | none => c.owlXmlPremise.map L4Factoidal.OWL.OwlXml.parseOwlXmlGraph
    match alt with
    | none => .error "harness: the case has no premise document in any syntax"
    | some none => .error "unsupported: functional-syntax or OWL/XML premise outside the grammar the reader accepts"
    | some (some pDoc) => speciesDocsFunctional c pDoc

/-! ## The OWL 2 RDF-Based Semantics regime (`--rdf-based`)

Owner, 2026-10-10, verbatim: "721 Add an OWL 2 RDF-Based Semantics"
(https://github.com/danbri/factoidal/issues/721). Design record:
`docs/designissues/2026-10-10-owl2-rdf-based-semantics.md`.

Which units: every (case, test type) of a case annotated
`test:semantics RDF-BASED`, and every PositiveEntailmentTest annotated
DIRECT whose species is not DL (the 12 cases of issue 721; in the
vendored catalogs they carry RDF-BASED as well).

Engine: the OWL 2 RL/RDF closure of the premise, then up to
`rbRounds` rounds of (`RdfBased.rbConclusions`, the RL closure again).
Clash check: the OWL 2 RL/RDF clash rows (`detectClashPlusI`) and the
RDF-Based clash rows (`RdfBased.rbClashAny`, `RdfBased/Clash.lean`).
No comprehension layer, no class-expression materialisation, no
tableau refuter: none of them is proved sound for this semantics.
Triples that mention a comprehension witness of the RL closure are
removed before any judgement (`RdfBased.withoutCompWitness`).

Entailment under the RDF-Based Semantics is undecidable. The regime
PROVES entailments and inconsistencies and never proves their absence.
So the buckets are:

* PositiveEntailmentTest — `pass` = entailment proved (one blank-node
  mapping of the conclusion into the closure); `fail` = not proved.
* InconsistencyTest — `pass` = a clash row fired; `fail` = not proved.
* NegativeEntailmentTest, ConsistencyTest — never `pass`. `not-refuted`
  = the engine derived neither the non-conclusion nor a clash; `fail` =
  it derived one, which contradicts the catalog. A `not-refuted` unit
  is NOT counted as proved. -/

/-- Rounds of (rules, RL closure) after the first closure. -/
def rbRounds : Nat := 3

/-- Is the unit judged by the RDF-Based regime? -/
def inRdfBasedRegime (c : Case) (ty : String) : Bool :=
  c.semantics.contains "RDF-BASED" ||
  (ty == "PositiveEntailmentTest" && c.semantics.contains "DIRECT" &&
   !c.species.contains "DL")

structure RbClosure where
  /-- The graph judgements read: closure minus comprehension witnesses. -/
  graph : Graph
  /-- The same, after the FIRST closure only (no RDF-Based rule). -/
  firstGraph : Graph
  rounds : Nat
  capped : Bool
  /-- Triples the RDF-Based rules added (not already in the closure). -/
  ruleTriples : Nat
  /-- Did the RL closure mint a comprehension witness? -/
  witnesses : Bool

/-- The regime's closure of `g`, with the rules directed by `goal`. One
wall-clock deadline for the whole unit. -/
def rbClosureIO (g goal : Graph) (capMs : Nat) : IO RbClosure := do
  let t0 ← IO.monoMsNow
  let deadline := t0 + capMs
  let r0 ← closureIO g closureFuel deadline
  let mut r := r0
  let mut added := 0
  for _ in [0:rbRounds] do
    if r.capped then break
    let cand := L4Factoidal.OWL.RdfBased.rbConclusions r.graph goal ++
      L4Factoidal.OWL.RdfBased.svfWitTriples r.graph goal
    let new := (cand.filter (fun t => !r.index.memB t)).eraseDups
    if new.isEmpty then break
    added := added + new.length
    let r' ← closureIO (r.graph ++ new) closureFuel deadline
    r := { r' with rounds := r.rounds + r'.rounds, capped := r.capped || r'.capped }
  return { graph := L4Factoidal.OWL.RdfBased.withoutCompWitness r.graph,
           firstGraph := L4Factoidal.OWL.RdfBased.withoutCompWitness r0.graph,
           rounds := r.rounds, capped := r.capped, ruleTriples := added,
           witnesses := r.graph.any L4Factoidal.OWL.RdfBased.tripleMentionsCompWitness }

/-- One verdict of the regime. -/
inductive RbOutcome where
  | proved
  | notProved (reason : String)
  | notRefuted
  | refuted (reason : String)
  | unsupported (reason : String)
  deriving Repr, BEq

structure RbScore where
  pass : Nat := 0
  fail : Nat := 0
  notRefuted : Nat := 0
  unsupported : Nat := 0
  /-- Units named by a local override (`tests/local-overrides`, suite
  `owl-rdf-based`) whose verdict fails: counted here, never as a pass or a
  fail. -/
  overridden : Nat := 0

def RbScore.total (s : RbScore) : Nat :=
  s.pass + s.fail + s.notRefuted + s.unsupported + s.overridden

def RbScore.bump (s : RbScore) : RbOutcome → RbScore
  | .proved => { s with pass := s.pass + 1 }
  | .notProved _ | .refuted _ => { s with fail := s.fail + 1 }
  | .notRefuted => { s with notRefuted := s.notRefuted + 1 }
  | .unsupported _ => { s with unsupported := s.unsupported + 1 }

def RbScore.add (a b : RbScore) : RbScore :=
  { pass := a.pass + b.pass, fail := a.fail + b.fail,
    notRefuted := a.notRefuted + b.notRefuted, unsupported := a.unsupported + b.unsupported,
    overridden := a.overridden + b.overridden }

def RbScore.line (label : String) (s : RbScore) : String :=
  s!"{label}: {s.pass} pass, {s.fail} fail, {s.notRefuted} not-refuted, \
{s.unsupported} unsupported, {s.overridden} local-override (out of {s.total})"

structure RbMeasure where
  capHits : Nat := 0
  parseFailures : Nat := 0
  ruleTriples : Nat := 0
  witnessClosures : Nat := 0
  /-- Positive units proved only after the RDF-Based rules ran. -/
  provedByRules : Nat := 0

def RbMeasure.add (a b : RbMeasure) : RbMeasure :=
  { capHits := a.capHits + b.capHits, parseFailures := a.parseFailures + b.parseFailures,
    ruleTriples := a.ruleTriples + b.ruleTriples,
    witnessClosures := a.witnessClosures + b.witnessClosures,
    provedByRules := a.provedByRules + b.provedByRules }

def rbMeasureOf (r : RbClosure) : RbMeasure :=
  { capHits := if r.capped then 1 else 0, ruleTriples := r.ruleTriples,
    witnessClosures := if r.witnesses then 1 else 0 }

/-- The conclusion document (`nonConclusion = true`: the
non-conclusion). -/
def rbGoalDoc (c : Case) (nonConclusion : Bool) : Except String Graph :=
  if nonConclusion then
    match c.nonConclusion with
    | some t => parseDoc "non-conclusion" c.iri t
    | none => match altGraph c.fsNonConclusionText c.owlXmlNonConclusion with
        | some g => .ok g
        | none => .error "harness: no non-conclusion document"
  else
    match c.conclusion with
    | some t => parseDoc "conclusion" c.iri t
    | none => match altGraph c.fsConclusionText c.owlXmlConclusion with
        | some g => .ok g
        | none => .error "harness: no conclusion document"

/-- PositiveEntailmentTest (`neg = false`) and NegativeEntailmentTest
(`neg = true`). -/
def rbJudgeEntailment (cat : Catalog) (c : Case) (capMs : Nat) (neg : Bool)
    : IO (RbOutcome × RbMeasure) := do
  if isFunctionalUnread c then return (.unsupported "functional-syntax", {})
  match rbGoalDoc c neg with
  | .error e => return (.notProved s!"parser: {e}", { parseFailures := 1 })
  | .ok gc =>
    if gc.isEmpty then
      return (.notProved "parser: the conclusion parsed to zero triples", { parseFailures := 1 })
    match premiseGraph cat c with
    | .error o =>
        let why := match o with | .fail r => r | _ => "harness: no premise"
        return (.notProved why, { parseFailures := 1 })
    | .ok gp =>
      let r ← rbClosureIO gp gc capMs
      let m := rbMeasureOf r
      let found := graphInClosure? r.graph gc
      if found == some true then
        if neg then
          return (.refuted s!"entailed: every non-conclusion triple was derived \
({r.graph.length} triples, {r.rounds} rounds)", m)
        else
          let byRules := graphInClosure? r.firstGraph gc != some true
          if byRules then IO.println s!"PROVED-BY-RDF-BASED-RULES {c.id} [PositiveEntailmentTest]"
          return (.proved, { m with provedByRules := if byRules then 1 else 0 })
      else if neg then return (.notRefuted, m)
      else
        let why :=
          match gc.find? (fun t => !inClosure r.graph t) with
          | some t => s!"missing {showTriple t}"
          | none => if found == none then "match-budget: the single-mapping search ran out of steps"
                    else "no single blank-node mapping serves every conclusion triple"
        let capNote := if r.capped then "cap: " else "not-proved: "
        return (.notProved s!"{capNote}{why} (closure {r.graph.length} triples, {r.rounds} rounds)", m)

/-- ConsistencyTest (`inc = false`) and InconsistencyTest (`inc = true`). -/
def rbJudgeConsistency (cat : Catalog) (c : Case) (capMs : Nat) (inc : Bool)
    : IO (RbOutcome × RbMeasure) := do
  if isFunctionalUnread c then return (.unsupported "functional-syntax", {})
  match premiseGraph cat c with
  | .error o =>
      let why := match o with | .fail r => r | _ => "harness: no premise"
      return (.notProved why, { parseFailures := 1 })
  | .ok gp =>
    let r ← rbClosureIO gp [] capMs
    let m := rbMeasureOf r
    let rlClash := detectClashPlusI (Index.ofGraph r.graph)
    -- The clash rows of `RdfBased/Clash.lean`, each proved against
    -- `RdfBasedConditions` (`rbClashAny_unsat`). Read only when no RL
    -- row fired, so the line below names the units they decide.
    let rbClash := !rlClash && L4Factoidal.OWL.RdfBased.rbClashAny r.graph
    if rbClash then
      IO.println s!"CLASH-BY-RDF-BASED-ROWS {c.id} [{if inc then "InconsistencyTest" else "ConsistencyTest"}]"
    let clash := rlClash || rbClash
    if inc then
      if clash then return (.proved, m)
      else
        let capNote := if r.capped then "cap: " else "not-proved: "
        return (.notProved s!"{capNote}no clash row fired ({r.graph.length} triples, {r.rounds} rounds)", m)
    else
      if clash then
        return (.refuted s!"clash: a clash row fired on a premise asserted consistent ({r.graph.length} triples)", m)
      else return (.notRefuted, m)

def rbJudge (cat : Catalog) (c : Case) (capMs : Nat) : String → IO (RbOutcome × RbMeasure)
  | "PositiveEntailmentTest" => rbJudgeEntailment cat c capMs false
  | "NegativeEntailmentTest" => rbJudgeEntailment cat c capMs true
  | "ConsistencyTest"        => rbJudgeConsistency cat c capMs false
  | "InconsistencyTest"      => rbJudgeConsistency cat c capMs true
  | ty                       => pure (.unsupported s!"test type {ty}", {})

def RbOutcome.line (label : String) : RbOutcome → String
  | .proved => s!"PASS {label}"
  | .notProved r => s!"FAIL {label}: {r}"
  | .refuted r => s!"FAIL {label}: {r}"
  | .notRefuted => s!"NOT-REFUTED {label}"
  | .unsupported r => s!"UNSUPPORTED {label}: {r}"

/-! ### The balanced line, `[rdf-based or balanced refutation]` (issue 732)

https://github.com/danbri/factoidal/issues/732; design record
`docs/designissues/2026-10-10-owl2-rdf-based-semantics.md` § 6.2.

OWL 2 RDF-Based Semantics § 7.3 proves relationship 4 of Theorem 7.1 for
a BALANCED pair: if F(G1) Direct-entails F(G2), then G1 RDF-Based-entails
G2. For a PositiveEntailmentTest or an InconsistencyTest that the
RDF-Based rules did not prove, the probe checks that its pair is balanced
(`RdfBased.Balanced.balancedDefects`; for an InconsistencyTest the
conclusion is `Balanced.inconsistencyGoal`), and if it is, runs the DL
path of `--dl` (`judgePositive` or `judgeInconsistencyDl` under
`Regime.dl`) and prints the answer with its certificate status.

The answers are printed on their own lines and counted on the separate
line `[rdf-based or balanced refutation]`. They never change a verdict of
the `[rdf-based]` line, its counts or the exit code. They are not proved:
they rest on Theorem 7.1 (a proof sketch), on obligations O1 and O2 of
the certificate record (https://github.com/danbri/factoidal/issues/761,
https://github.com/danbri/factoidal/issues/762), and for an entailment
on O3 (https://github.com/danbri/factoidal/issues/763); an answer of the
DL closure has no certificate at all. -/

/-- The tag of the separate line. -/
def balancedTag : String := "rdf-based or balanced refutation"

inductive BalOutcome where
  /-- Balanced, and the DL path decided it. `certified`: the refutation
  printed `PROVED-BY-CERTIFICATE` under `--dl`. -/
  | passed (how : String) (byRefutation : Bool) (certified : Bool)
  | notBalanced (defects : List String)
  /-- Balanced, and the DL path did not decide it. -/
  | undecided (why : String)

/-- The pair `(G1, G2)` of a unit and the species violations of the
pair (condition 1). G1 is the premise with its imports merged, read as
`--species` reads it (`speciesDocs`); G2 is the conclusion document
(blank nodes prefixed `c_`), or `Balanced.inconsistencyGoal` for an
InconsistencyTest. -/
def balancedPair (cat : Catalog) (c : Case) (ty : String)
    : Except String (Graph × Graph × List String) :=
  match speciesDocs cat c with
  | .error e => .error e
  | .ok d =>
    if ty == "InconsistencyTest" then
      let g2 := L4Factoidal.OWL.RdfBased.Balanced.inconsistencyGoal
      let dl :=
        if d.functional then
          L4Factoidal.OWL.SyntaxDL.speciesViolationsFunctional d.pDoc true (d.pDoc ++ g2)
        else
          L4Factoidal.OWL.SyntaxDL.speciesViolations d.pDoc d.pMerged true g2
            (d.pMerged ++ g2) (some d.available)
      .ok (d.pMerged, g2, dl)
    else if !d.hasConclusion then .error "the case has no conclusion document"
    else
      let dl :=
        if d.functional then
          L4Factoidal.OWL.SyntaxDL.speciesViolationsFunctional d.pDoc true d.uMerged
        else
          L4Factoidal.OWL.SyntaxDL.speciesViolations d.pDoc d.pMerged true d.cDoc d.uMerged
            (some d.available)
      .ok (d.pMerged, d.cDoc, dl)

def outcomeReason : Harness.Outcome → String
  | .pass => "pass"
  | .fail r => r
  | .skip r => s!"skip: {r}"
  | .unsupported r => s!"unsupported: {r}"

/-- Check the pair; when it is balanced, run the DL path. -/
def balancedJudge (cat : Catalog) (c : Case) (ty : String) (capMs rb rms : Nat)
    (strict : Bool) : IO BalOutcome := do
  match balancedPair cat c ty with
  | .error e => return .notBalanced [s!"the documents of the pair were not read: {e}"]
  | .ok (g1, g2, dl) =>
    let defects := L4Factoidal.OWL.RdfBased.Balanced.balancedDefects dl g1 g2
    if !defects.isEmpty then return .notBalanced (defects.map (·.text))
    let v ← if ty == "InconsistencyTest" then judgeInconsistencyDl cat c capMs Regime.dl rb rms
            else judgePositive cat c capMs Regime.dl rb rms strict
    match v.regime with
    | .pass =>
      if v.closure == .pass then
        return .passed "decided by the DL closure; no certificate" false false
      else match v.cert with
        | some .proved => return .passed "PROVED-BY-CERTIFICATE" true true
        | some (.unchecked w) =>
            return .passed s!"decided by refutation; certificate unchecked: {w}" true false
        | some .notRefuted =>
            return .passed "decided by refutation; certificate unchecked: not refuted on the \
certificate run" true false
        | none => return .passed "decided by refutation; no certificate run" true false
    | o => return .undecided (outcomeReason o)

/-- At most `n` defects in the line, then how many more. -/
def defectsText (ds : List String) (n : Nat := 4) : String :=
  String.intercalate "; " (ds.take n) ++
    (if ds.length > n then s!"; and {ds.length - n} more" else "")

/-- The condition numbers of a unit's defects, once each. -/
def defectConds (ds : List String) : List String :=
  (ds.map fun d =>
    match (d.splitOn ": ").head? with
    | some h => h
    | none => d).eraseDups

/-- The condition numbers of a unit's defects, comma-separated. -/
def condNumbers (ds : List String) : String :=
  String.intercalate ", " ((defectConds ds).map fun k =>
    if k.startsWith "condition " then (k.drop "condition ".length).toString else k)

/-- What the balanced pass of one catalog gathers. Reporting only. -/
structure BalResult where
  /-- Every unit with its outcome on the separate line, for its score
  lines (the `[rdf-based]` outcome, or `proved` for a balanced pass). -/
  units : List (UnitFacts × (RbOutcome × Option String)) := []
  /-- Units the RDF-Based rules did not prove, of type
  PositiveEntailmentTest or InconsistencyTest, with the outcome here. -/
  checked : List (UnitFacts × BalOutcome) := []

def BalOutcome.isPassed : BalOutcome → Bool
  | .passed _ _ _ => true
  | _ => false

def BalOutcome.isNotBalanced : BalOutcome → Bool
  | .notBalanced _ => true
  | _ => false

def BalOutcome.isUndecided : BalOutcome → Bool
  | .undecided _ => true
  | _ => false

/-- The unit facts of key result 3.2 of
https://github.com/danbri/factoidal/issues/768: status Approved, species DL. -/
def inApprovedDl (f : UnitFacts) : Bool := f.status == "Approved" && f.species == "DL"

/-- The lines that name the units of one group, for one scope. -/
def balancedGroupLines (name what : String) (xs : List (UnitFacts × BalOutcome)) : List String :=
  let idsOf := fun (ys : List (UnitFacts × BalOutcome)) =>
    String.intercalate ", " (ys.map fun p => s!"{p.1.caseId} [{p.1.ty}]")
  let kr := xs.filter (fun p => inApprovedDl p.1)
  let rest := xs.filter (fun p => !inApprovedDl p.1)
  [s!"  {what} {name} [status Approved, species DL] ({kr.length}): {idsOf kr}",
   s!"  {what} {name} [other units] ({rest.length}): {idsOf rest}"]

/-- The summary lines of the balanced line for one catalog. They follow
every line `runRdfBased` printed before this line existed. -/
def balancedSummaryLines (name : String) (b : BalResult) : List String :=
  let bumpU := fun (s : RbScore) (p : RbOutcome × Option String) =>
    match p.2 with
    | some _ => { s with overridden := s.overridden + 1 }
    | none => s.bump p.1
  let tallyOf := fun (us : List (UnitFacts × (RbOutcome × Option String))) =>
    us.foldl (fun s u => bumpU s u.2) ({} : RbScore)
  let perType := testTypes.filterMap fun ty =>
    let us := b.units.filter (fun u => u.1.ty == ty)
    if us.isEmpty then none
    else some (RbScore.line s!"{name} {ty} [{balancedTag}]" (tallyOf us))
  let total := RbScore.line s!"{name} [{balancedTag}]" (tallyOf b.units)
  let breakdown := breakdownLines name balancedTag Scope.rdfBased b.units ({} : RbScore)
    bumpU RbScore.line
  let passed := b.checked.filter (fun p => p.2.isPassed)
  let byRef := passed.filter (fun p => match p.2 with | .passed _ r _ => r | _ => false)
  let cert := passed.filter (fun p => match p.2 with | .passed _ _ c => c | _ => false)
  let notBal := b.checked.filter (fun p => p.2.isNotBalanced)
  let undec := b.checked.filter (fun p => p.2.isUndecided)
  let kr := b.checked.filter (fun p => inApprovedDl p.1)
  let krPass := kr.filter (fun p => p.2.isPassed)
  let krRef := krPass.filter (fun p => match p.2 with | .passed _ r _ => r | _ => false)
  let krCert := krPass.filter (fun p => match p.2 with | .passed _ _ c => c | _ => false)
  let conds := (notBal.flatMap fun p => match p.2 with
    | .notBalanced ds => defectConds ds
    | _ => []).eraseDups
  let condLines := conds.map fun k =>
    let n := (notBal.filter fun p => match p.2 with
      | .notBalanced ds => (defectConds ds).contains k
      | _ => false).length
    s!"  NOT-BALANCED-BY-CONDITION {name} ({n}): {k}"
  perType ++ [total] ++ breakdown ++
  [s!"BALANCED {name}: {passed.length} passed on the balanced line ({byRef.length} by \
refutation, of which {cert.length} certificate-checked; {passed.length - byRef.length} by \
the DL closure), {notBal.length} not balanced, {undec.length} balanced and not decided by \
the DL path (out of {b.checked.length} units of type PositiveEntailmentTest or \
InconsistencyTest that the RDF-Based rules did not prove)",
   s!"BALANCED {name} [status Approved, species DL]: {krPass.length} pass, \
{(kr.filter (fun p => p.2.isNotBalanced)).length} not-balanced, \
{(kr.filter (fun p => p.2.isUndecided)).length} undecided (out of {kr.length})",
   s!"BALANCED-CERTIFICATE {name} [status Approved, species DL]: {krCert.length} \
certificate-checked (PROVED-BY-CERTIFICATE), {krRef.length - krCert.length} decided by \
refutation without a checked certificate, {krPass.length - krRef.length} decided by the \
DL closure (out of {krPass.length} passed on the balanced line)"] ++
  balancedGroupLines name "BALANCED-PASSED-UNITS" passed ++
  balancedGroupLines name "NOT-BALANCED-UNITS" notBal ++
  balancedGroupLines name "BALANCED-UNDECIDED-UNITS" undec ++
  condLines ++
  [s!"BALANCED-NOTE [{balancedTag}]: not counted as proved. A pass here rests on \
OWL 2 RDF-Based Semantics Theorem 7.1 for a balanced pair (section 7.3, a proof sketch), \
on obligations O1 and O2 (https://github.com/danbri/factoidal/issues/761, \
https://github.com/danbri/factoidal/issues/762) and, for an entailment, O3 \
(https://github.com/danbri/factoidal/issues/763)."]

structure RbCatalogResult where
  score : RbScore := {}
  perType : List (String × RbScore) := []
  measure : RbMeasure := {}
  fails : List String := []
  units : Nat := 0
  wallMs : Nat := 0
  /-- Override ids that took effect (a unit of the case failed). -/
  applied : List String := []
  /-- Override ids with a unit that now passes: each fails the run. -/
  stale : List String := []
  /-- The facts of every unit with its outcome, and the issue of the
  local override that counts it apart (a failing unit only), for the
  breakdown lines (`breakdownLines`). Reporting only. -/
  unitFacts : List (UnitFacts × (RbOutcome × Option String)) := []
  /-- The balanced line (issue 732), when it was run. Reporting only. -/
  bal : BalResult := {}

/-- `overrides`: `(test_id, issue)` of the local overrides of suite
`owl-rdf-based` (`loadLocalOverrides`, below). A FAILING unit of a named
case is counted in the `local-override` bucket and printed as `OVERRIDE`;
a PASSING one is printed `STALE` and fails the run. Other outcomes
(not-refuted, unsupported) are counted as usual. The verdict itself is
never changed. First entries: `WebOnt-I5.5-001` and `-002`,
https://github.com/danbri/factoidal/issues/734. -/
def runRdfBased (name : String) (cat : Catalog) (capMs : Nat) (verbose : Bool)
    (overrides : List (String × String) := [])
    (balanced : Option (Nat × Nat × Bool) := none) : IO RbCatalogResult := do
  let t0 ← IO.monoMsNow
  let mut r : RbCatalogResult := {}
  for c in cat.cases do
    if testTypes.any (fun ty => c.types.contains ty && inRdfBasedRegime c ty) then
      if let some e := rdfXmlPremiseDefect? c then IO.println (fixtureDefectLine c e)
    for ty in testTypes do
      if c.types.contains ty && inRdfBasedRegime c ty then
        let (o, m) ← rbJudge cat c capMs ty
        let label := s!"{c.id} [{ty}]"
        let ov := overrides.find? (fun kv => kv.1 == c.id)
        let isFail := match o with | .notProved _ | .refuted _ => true | _ => false
        let isPass := match o with | .proved => true | _ => false
        match ov with
        | some (_, issue) =>
            if isFail then
              let why := match o with | .notProved w | .refuted w => w | _ => ""
              IO.println s!"OVERRIDE {label}: {why} (local override, {issue})"
              r := { r with applied := r.applied ++ [c.id] }
            else if isPass then
              IO.println s!"STALE {label}: the unit passes; delete its file in \
tests/local-overrides/ and close {issue}"
              r := { r with stale := r.stale ++ [c.id] }
            else if verbose then IO.println (o.line label)
        | none =>
          match o with
          | .proved | .notRefuted => if verbose then IO.println (o.line label)
          | .notProved _ | .refuted _ =>
              IO.println (o.line label)
              r := { r with fails := r.fails ++ [label] }
          | .unsupported _ => IO.println (o.line label)
        if m.capHits > 0 then IO.println s!"CAP {label}: the closure budget ran out"
        let bumpU := fun (s : RbScore) =>
          if ov.isSome && isFail then { s with overridden := s.overridden + 1 } else s.bump o
        let pt := match r.perType.find? (fun p => p.1 == ty) with
          | some _ => r.perType.map (fun p => if p.1 == ty then (p.1, bumpU p.2) else p)
          | none => r.perType ++ [(ty, bumpU {})]
        let ovIssue : Option String := if isFail then ov.map (·.2) else none
        r := { r with score := bumpU r.score, perType := pt, measure := r.measure.add m,
                      units := r.units + 1,
                      unitFacts := r.unitFacts ++ [(UnitFacts.ofCase c ty, (o, ovIssue))] }
        -- The balanced line (issue 732). Printed after the unit's own
        -- lines; it never changes `o` or the counts above.
        if let some (rb, rms, strict) := balanced then
          let notProved := match o with | .notProved _ => true | _ => false
          let facts := UnitFacts.ofCase c ty
          if notProved && (ty == "PositiveEntailmentTest" || ty == "InconsistencyTest") then
            let b ← balancedJudge cat c ty capMs rb rms strict
            match b with
            | .passed how _ _ => IO.println s!"BALANCED-PASS {label}: {how}"
            | .notBalanced ds =>
                IO.println s!"NOT-BALANCED {label}: conditions {condNumbers ds}; {defectsText ds}"
            | .undecided why => IO.println s!"BALANCED-UNDECIDED {label}: {why}"
            let o2 : RbOutcome := match b with | .passed _ _ _ => .proved | _ => o
            let ov2 : Option String := match b with | .passed _ _ _ => none | _ => ovIssue
            r := { r with bal := { r.bal with
                     units := r.bal.units ++ [(facts, (o2, ov2))],
                     checked := r.bal.checked ++ [(facts, b)] } }
          else
            r := { r with bal := { r.bal with units := r.bal.units ++ [(facts, (o, ovIssue))] } }
  let t1 ← IO.monoMsNow
  r := { r with wallMs := t1 - t0 }
  for ty in testTypes do
    match r.perType.find? (fun p => p.1 == ty) with
    | some (_, s) => IO.println (RbScore.line s!"{name} {ty} [rdf-based]" s)
    | none => pure ()
  IO.println (RbScore.line s!"{name} [rdf-based]" r.score)
  IO.println s!"HARNESS-DIAG-OWL-RDF-BASED {name}: units={r.units} \
cap_hits={r.measure.capHits} parse_failures={r.measure.parseFailures} \
rule_triples={r.measure.ruleTriples} proved_by_rules={r.measure.provedByRules} \
closures_with_comprehension_witness={r.measure.witnessClosures} wall_ms={r.wallMs}"
  -- Breakdown by status and species, then every failing unit with its
  -- status and species (reporting only; see `breakdownLines`).
  for l in breakdownLines name "rdf-based" Scope.rdfBased r.unitFacts ({} : RbScore)
      (fun s p => match p.2 with
        | some _ => { s with overridden := s.overridden + 1 }
        | none   => s.bump p.1)
      RbScore.line do
    IO.println l
  let rbFailing := r.unitFacts.filterMap fun (f, o, ov) =>
    match o with
    | .notProved _ | .refuted _ =>
        some (f, match ov with | some i => s!" (local override, {i})" | none => "")
    | _ => none
  for l in failingLines name "rdf-based" Scope.rdfBased r.units rbFailing do
    IO.println l
  if balanced.isSome then
    for l in balancedSummaryLines name r.bal do IO.println l
  return r

/-- The species verdict of a case against its annotation. -/
def judgeSpecies (cat : Catalog) (c : Case) : Harness.Outcome × List String := Id.run do
  let some expectDl := (c.facet "species" "DL").expected?
    | return (.unsupported "missing or contradictory DL annotation", [])
  match speciesDocs cat c with
  | .error e =>
      if e.startsWith "unsupported:" then (.unsupported (e.drop 13).toString, [])
      else (.fail e, [])
  | .ok d =>
      let viols :=
        if d.functional then
          L4Factoidal.OWL.SyntaxDL.speciesViolationsFunctional d.pDoc d.hasConclusion d.uMerged
        else
          L4Factoidal.OWL.SyntaxDL.speciesViolations d.pDoc d.pMerged d.hasConclusion d.cDoc
            d.uMerged (some d.available)
      let isDl := viols.isEmpty
      let label := fun (b : Bool) => if b then "DL" else "FULL"
      if isDl == expectDl then (.pass, [])
      else (.fail s!"species: verdict {label isDl}, annotation {label expectDl}", viols.take 5)

/-- The species verdict from the functional-syntax documents ALONE, for
a case that has them: the body checks over the mapped graph of the
premise (and of the conclusion, when there is one). `none` when the case
has no functional-syntax premise. This is a second, independent input to
`SyntaxDL` for every case that has two syntaxes. -/
def judgeSpeciesFs (c : Case) : Option (Harness.Outcome × List String) :=
  if (c.facet "species" "DL").expected?.isNone then none else
  match c.fsPremiseText with
  | none => none
  | some ftxt =>
    let expectDl := c.species.contains "DL"
    match L4Factoidal.OWL.FS.parseFunctionalSyntax ftxt with
    | none => some (.unsupported "functional-syntax premise outside the grammar", [])
    | some pDoc =>
      let cTxt := c.fsConclusionText <|> c.fsNonConclusionText
      let cParsed : Option (Option Graph) := cTxt.map L4Factoidal.OWL.FS.parseFunctionalSyntax
      match cParsed with
      | some none => some (.unsupported "functional-syntax conclusion outside the grammar", [])
      | _ =>
        let cDoc : Option Graph :=
          match cParsed with
          | some (some g) => some (Graph.prefixBnodes "c_" g)
          | _ => none
        let u := pDoc ++ cDoc.getD []
        let viols := L4Factoidal.OWL.SyntaxDL.speciesViolationsFunctional pDoc cDoc.isSome u
        let isDl := viols.isEmpty
        let label := fun (b : Bool) => if b then "DL" else "FULL"
        if isDl == expectDl then some (.pass, [])
        else some (.fail s!"species[fs]: verdict {label isDl}, annotation {label expectDl}",
                   viols.take 5)

/-! ### Local overrides of the species verdict

`tests/local-overrides/*.json` whose `suite` is `owl-species` name a case
by `test_id` and the open issue that records the dispute (`issue`), the
same files and keys `Harness/XmlConfRun.lean` and
`Harness/JsonLdFrameRun.lean` read (`tests/local-overrides/README.md`,
"Runner contract"). A case named by an override whose verdict FAILS is
counted in a `local-override` bucket, apart from pass and fail. One whose
verdict PASSES is a STALE override: it is counted as a pass, the run
prints a `FAILURE` line naming the file to delete, and the process exits
1. An override that names no scored case also fails the run. The
override never changes the verdict the run computes.

First entry: `WebOnt-I5.5-005`, https://github.com/danbri/factoidal/issues/711
(owner, 2026-10-10, verbatim: "711 accept your recommendation"). -/

/-- `(test_id, issue)` of every override file whose `suite` is `suite`.
The directory is resolved from the repository root or from
`formal/lean4`; an absent directory means no overrides. -/
def loadLocalOverrides (suite : String) : IO (List (String × String)) := do
  let dir : System.FilePath := ← Harness.resolveFixtureOr "tests/local-overrides"
  let entries ← try dir.readDir catch _ => pure #[]
  let mut out : List (String × String) := []
  for f in entries do
    if !f.fileName.endsWith ".json" then continue
    let txt ← try IO.FS.readFile (dir / f.fileName) catch _ => pure ""
    match L4Factoidal.JSON.parseJson txt with
    | .error _ => pure ()
    | .ok j =>
      if (j.getString? "suite").getD "" == suite then
        match j.getString? "test_id" with
        | some i => out := out ++ [(i, (j.getString? "issue").getD "(no issue named)")]
        | none   => pure ()
  pure out

/-- A score with the `local-override` bucket. The overridden units are
in the denominator and in no other bucket. -/
structure OvScore where
  score      : Harness.Score := {}
  overridden : Nat := 0

def OvScore.line (label : String) (s : OvScore) : String :=
  s!"{label}: {s.score.pass} pass, {s.score.fail} fail, {s.score.skip} skip, \
{s.score.unsupported} unsupported, {s.overridden} local-override \
(out of {s.score.total + s.overridden})"

structure SpeciesResult where
  score     : OvScore := {}
  expectDl  : OvScore := {}
  expectFull : OvScore := {}
  /-- The same verdict computed from the functional-syntax documents
  alone, over the cases that have them. -/
  fsScore   : Harness.Score := {}
  fails     : List String := []
  units     : Nat := 0
  /-- Override ids that took effect (the verdict failed). -/
  applied   : List String := []
  /-- Override ids whose case now passes: each fails the run. -/
  stale     : List String := []

/-- Count one verdict, through an override when `ov` is set. -/
def bumpOv (s : OvScore) (o : Harness.Outcome) (ov : Bool) : OvScore :=
  if ov && o.isFail then { s with overridden := s.overridden + 1 }
  else { s with score := s.score.bump o }

def runSpecies (name : String) (cat : Catalog) (verbose : Bool)
    (overrides : List (String × String) := []) : IO SpeciesResult := do
  let mut r : SpeciesResult := {}
  for c in cat.cases do
    if !c.species.isEmpty then
      if let some e := rdfXmlPremiseDefect? c then IO.println (fixtureDefectLine c e)
      let (o, viols) := judgeSpecies cat c
      let label := s!"{c.id} [species]"
      let ov := overrides.find? (fun kv => kv.1 == c.id)
      match ov, o with
      | some (_, issue), .fail reason =>
          IO.println s!"OVERRIDE {label}: {reason} (local override, {issue})"
          r := { r with applied := r.applied ++ [c.id] }
      | some (_, issue), .pass =>
          IO.println s!"STALE {label}: the case passes; delete its file in \
tests/local-overrides/ and close {issue}"
          r := { r with stale := r.stale ++ [c.id] }
      | _, .pass => if verbose then IO.println (o.line label)
      | _, _ => IO.println (o.line label)
      for v in viols do IO.println s!"      violation: {v}"
      if o.isFail && ov.isNone then r := { r with fails := r.fails ++ [c.id] }
      let dl := c.species.contains "DL"
      let isOv := ov.isSome
      r := { r with score := bumpOv r.score o isOv,
                    expectDl := if dl then bumpOv r.expectDl o isOv else r.expectDl,
                    expectFull := if dl then r.expectFull else bumpOv r.expectFull o isOv,
                    units := r.units + 1 }
      match judgeSpeciesFs c with
      | none => pure ()
      | some (fo, fviols) =>
          if fo != .pass then
            IO.println (fo.line s!"{c.id} [species, functional-syntax documents]")
            for v in fviols do IO.println s!"      violation: {v}"
          r := { r with fsScore := r.fsScore.bump fo }
  IO.println (OvScore.line s!"{name} species [expected DL]" r.expectDl)
  IO.println (OvScore.line s!"{name} species [expected FULL]" r.expectFull)
  IO.println (Harness.Score.line s!"{name} species [functional-syntax documents]" r.fsScore)
  IO.println (OvScore.line s!"{name} species" r.score)
  if !r.fails.isEmpty then
    IO.println s!"  FAIL-GROUP {name} species: {r.fails.length} - {String.intercalate ", " r.fails}"
  return r

/-! ## Profile identification (`--profile-id`)

Conformance §3.2.6 concerns every input. Check the profile restrictions
separately on each axiom closure. In particular, a conclusion must not
supply an omitted EL range to a premise, or conversely.

The catalogue score keeps the species probe's convention of allowing
premise vocabulary in the conclusion. Each PROFILE-UNIT also reports the
result with independent typing contexts. Both are diagnostics. SyntaxDL
is an incomplete DL filter and the reverse mapping drops annotations.
A real FS reading checks its annotations. Report prefix declarations
separately from profile restrictions on the resulting structural objects.
Only compare readings when both syntaxes were supplied and actually read. -/

section ProfileInputs
open L4Factoidal.OWL L4Factoidal.OWL.Profiles L4Factoidal.JSON

def profileNames : List String := ["EL", "QL", "RL"]

abbrev ProfileVerdicts := List (Bool × List String)

def profileVerdictsOf (o : Struct.Ontology) : ProfileVerdicts :=
  let verdict (p : Profile) (why : List String) :=
    (p.check o [o], why ++ if p.checkAnnotations o then [] else ["annotation"])
  [verdict .el (rejectedAxioms elAxiom o ++
      (if elRangeRestrictionOk o.axioms then [] else ["range restriction with a property chain (2.2.6)"])),
   verdict .ql (rejectedAxioms qlAxiom o),
   verdict .rl (rejectedAxioms rlAxiom o)]

/-- Combine decisions, never axiom lists. -/
def profilePair (p : Struct.Ontology) (q : Option Struct.Ontology) : ProfileVerdicts :=
  let a := profileVerdictsOf p
  match q with
  | none => a
  | some o => List.zipWith (fun x y =>
      (x.1 && y.1, x.2 ++ y.2.map ("conclusion: " ++ ·))) a (profileVerdictsOf o)

private def needsConclusion (c : Case) : Bool :=
  c.conclusion.isSome || c.nonConclusion.isSome || c.fsConclusionText.isSome ||
  c.fsNonConclusionText.isSome || c.owlXmlConclusion.isSome || c.owlXmlNonConclusion.isSome ||
  c.types.contains "PositiveEntailmentTest" || c.types.contains "NegativeEntailmentTest"

/-- Only complete normative FS inputs. This reader does not resolve FS imports. -/
def judgeProfilesFs (c : Case) : Option ProfileVerdicts := do
  guard (c.normSyntax.contains "FUNCTIONAL")
  let p ← c.fsPremiseText.bind FS.parseOntology
  guard p.imports.isEmpty
  if !needsConclusion c then return profilePair p none
  let q ← (c.fsConclusionText <|> c.fsNonConclusionText).bind FS.parseOntology
  guard q.imports.isEmpty
  return profilePair p (some q)

private def profileHeaders (c : Case) : List String :=
  if !c.normSyntax.contains "FUNCTIONAL" then [] else
  [c.fsPremiseText, c.fsConclusionText, c.fsNonConclusionText].filterMap id |>.map fun t =>
    match FS.Prefix.extract t with
    | none => "unread"
    | some ds => if FS.Prefix.check .strict ds then "strict"
                 else if FS.Prefix.check .tolerant ds then "tolerant" else "invalid"

/-- In catalogue mode only, supply named entity types to the reader.
Do not even index blank nodes from the premise in a conclusion. -/
private def profileConclusion (premise goal : Graph) : Except String Struct.Ontology := do
  let types := premise.filter fun t =>
    match t.s, t.o with
    | .iri _, .iri _ => t.p.val == Struct.FromRdf.rdfTypeS
    | _, _ => false
  let ctx := Struct.FromRdf.Ctx.ofGraph (types ++ goal)
  let axs ← Struct.FromRdf.axiomsLoop ctx (ctx.units goal) goal #[]
  return { axioms := axs.toList }

private def rdfProfileInputs (d : SpeciesDocs) (goal : Graph)
    (independent : Bool) : Except String ProfileVerdicts := do
  let p ← Struct.FromRdf.ontologyOfGraph d.pMerged
  if !d.hasConclusion then return profilePair p none
  let q ← if independent then Struct.FromRdf.ontologyOfGraph goal
          else profileConclusion d.pMerged goal
  return profilePair p (some q)

inductive ProfileRoute where
  | rdf | functional | fallback | dl | conflict | undecided
  deriving BEq

def ProfileRoute.label : ProfileRoute → String
  | .rdf => "rdf"
  | .functional => "functional"
  | .fallback => "fallback"
  | .dl => "dl"
  | .conflict => "conflict"
  | .undecided => "undecided"

structure ProfileReading where
  route : ProfileRoute
  result : Except String ProfileVerdicts
  detail : String

private def readProfile (d : SpeciesDocs) (goal : Graph) (fs : Option ProfileVerdicts)
    (independent : Bool) : ProfileReading :=
  let reject (r : ProfileRoute) (why : String) : ProfileReading :=
    ⟨r, .ok (profileNames.map fun _ => (false, [why])), why⟩
  let issues :=
    if d.functional then
      SyntaxDL.speciesViolationsFunctional d.pDoc d.hasConclusion
        (if independent then goal else d.uMerged)
    else if independent && d.hasConclusion then
      SyntaxDL.speciesViolations d.pDoc d.pMerged false [] [] (some d.available) ++
      (SyntaxDL.speciesViolations d.cDoc goal false [] [] (some d.available)).map
        (fun msg => "conclusion: " ++ (msg.drop "premise: ".length).toString)
    else
      SyntaxDL.speciesViolations d.pDoc d.pMerged d.hasConclusion d.cDoc d.uMerged (some d.available)
  if let h :: _ := issues then reject .dl ("DL filter: " ++ h)
  else if d.functional then
    match fs with
    | some vs => ⟨.functional, .ok vs, ""⟩
    | none => ⟨.undecided, .error "no complete functional-style reading", ""⟩
  else if Struct.FromRdf.domainRangeConflict d.pMerged || Struct.FromRdf.domainRangeConflict goal then
    reject .conflict "conflicting declarations for an RDF domain or range"
  else
    match rdfProfileInputs d goal independent with
    | .ok vs => ⟨.rdf, .ok vs, ""⟩
    | .error e =>
      match fs with
      | some vs => ⟨.fallback, .ok vs, s!"reverse mapping: {e}"⟩
      | none => ⟨.undecided, .error s!"reverse mapping: {e}", e⟩

private def profileReadings (cat : Catalog) (c : Case) (fs : Option ProfileVerdicts) :
    Except String (ProfileReading × ProfileReading) := do
  let d ← speciesDocs cat c
  if !d.hasConclusion && needsConclusion c then throw "missing conclusion"
  if !d.functional && d.hasConclusion && (c.conclusion <|> c.nonConclusion).isNone then
    throw "incomplete RDF/XML inputs"
  let goal ← loadImports cat.imports d.available d.cDoc [] (d.available.length + 1)
  let read (independent : Bool) :=
    let r := readProfile d goal fs independent
    if r.route == .functional && (c.premise <|> c.inputOntology).isSome then
      { r with route := .fallback, detail := (rdfXmlPremiseDefect? c).getD "RDF/XML parse failure" }
    else r
  let corpus := read false
  return (corpus, if d.hasConclusion then read true else corpus)

private def profileRecord (c : Case) (corpus independent : ProfileReading)
    (fs : Option ProfileVerdicts) : Json :=
  let encode (r : Option ProfileVerdicts) := match r with
    | none => Json.null
    | some vs => Json.array (vs.map (Json.bool ·.1))
  .object [("iri", .string c.iri), ("id", .string c.id), ("route", .string corpus.route.label),
    ("independentRoute", .string independent.route.label),
    ("corpus", encode corpus.result.toOption), ("independent", encode independent.result.toOption),
    ("functional", encode fs), ("headers", .array ((profileHeaders c).map Json.string))]

end ProfileInputs


structure ProfScore where
  pass : Nat := 0
  fail : Nat := 0
  undecided : Nat := 0

def ProfScore.line (label : String) (s : ProfScore) : String :=
  s!"{label}: {s.pass} pass, {s.fail} fail, {s.undecided} undecided \
(out of {s.pass + s.fail + s.undecided})"

def runProfileId (name : String) (cat : Catalog) (verbose : Bool) : IO Nat := do
  let mut scores : List ProfScore := profileNames.map fun _ => {}
  let mut scoresIn : List ProfScore := profileNames.map fun _ => {}
  let mut scoresOut : List ProfScore := profileNames.map fun _ => {}
  let mut conflicts := 0
  let mut unlabelled := 0
  let mut labelled := 0
  let mut fsSame := 0
  let mut fsDiff := 0
  let mut bad := 0
  for c in cat.cases do
    if c.types.contains "ProfileIdentificationTest" then
      let fsReading := judgeProfilesFs c
      let (corpus, independent) := match profileReadings cat c fsReading with
        | .ok pair => pair
        | .error e => let u : ProfileReading := ⟨.undecided, .error e, e⟩; (u, u)
      let r := corpus.result
      if corpus.route == .fallback then
        IO.println s!"PROFILE-FALLBACK {c.id}: {corpus.detail}"
      if independent.route != corpus.route then
        IO.println s!"PROFILE-CONTEXT {c.id}: {corpus.route.label} to {independent.route.label} {independent.detail}"
      IO.println s!"PROFILE-UNIT {(profileRecord c corpus independent fsReading).toString}"
      let mut k := 0
      for pn in profileNames do
        let facet := c.facet "profile" pn
        let some expect := facet.expected? | do
          if facet == .conflict then
            conflicts := conflicts + 1
            IO.println s!"CONFLICT {c.id} [profile {pn}]"
            bad := bad + 1
          else
            IO.println s!"UNLABELLED {c.id} [profile {pn}]"
            unlabelled := unlabelled + 1
          k := k + 1
          continue
        labelled := labelled + 1
        let label := s!"{c.id} [profile {pn}]"
        let bump (l : List ProfScore) (f : ProfScore → ProfScore) (i : Nat) : List ProfScore :=
          l.mapIdx fun j s => if j == i then f s else s
        let split (f : ProfScore → ProfScore) (i : Nat) (sIn sOut : List ProfScore) :=
          if expect then (bump sIn f i, sOut) else (sIn, bump sOut f i)
        match r with
        | .error e =>
            IO.println s!"UNDECIDED {label}: {e}"
            let f := fun (s : ProfScore) => { s with undecided := s.undecided + 1 }
            scores := bump scores f k
            (scoresIn, scoresOut) := split f k scoresIn scoresOut
            bad := bad + 1
        | .ok vs =>
            let (v, why) := vs.getD k (false, [])
            let say := fun (b : Bool) => if b then "in" else "out"
            if v == expect then
              if verbose then IO.println s!"PASS {label}: {say v}"
              let f := fun (s : ProfScore) => { s with pass := s.pass + 1 }
              scores := bump scores f k
              (scoresIn, scoresOut) := split f k scoresIn scoresOut
            else
              IO.println s!"FAIL {label}: verdict {say v}, annotation {say expect}\
{if why.isEmpty then "" else "; rejected: " ++ String.intercalate ", " why}"
              let f := fun (s : ProfScore) => { s with fail := s.fail + 1 }
              scores := bump scores f k
              (scoresIn, scoresOut) := split f k scoresIn scoresOut
              bad := bad + 1
        k := k + 1
      match corpus.route, r, fsReading with
      | .rdf, .ok vs, some fs =>
        if c.normSyntax.contains "RDFXML" then
          if vs.map (·.1) == fs.map (·.1) then fsSame := fsSame + 1
          else
            fsDiff := fsDiff + 1
            IO.println s!"PROFILE-SYNTAX-DISAGREE {c.id}: RDF graph {vs.map (·.1)}, functional-style documents {fs.map (·.1)} (EL, QL, RL)"
      | _, _, _ => pure ()
  let mut k := 0
  for pn in profileNames do
    IO.println (ProfScore.line s!"{name} ProfileIdentificationTest {pn} [annotated in]" (scoresIn.getD k {}))
    IO.println (ProfScore.line s!"{name} ProfileIdentificationTest {pn} [annotated out]" (scoresOut.getD k {}))
    IO.println (ProfScore.line s!"{name} ProfileIdentificationTest {pn}" (scores.getD k {}))
    k := k + 1
  IO.println s!"{name} profile verdicts, RDF graph against functional-style documents: \
{fsSame} same, {fsDiff} different"
  IO.println s!"PROFILE EXPECTATIONS {name}: {labelled} labelled, {unlabelled} unlabelled, {conflicts} conflicting"
  return bad + fsDiff + (if labelled == 0 then 1 else 0)

/-! ## Census (kept from the first version) -/

def countTrue (f : Case → Bool) (cs : List Case) : Nat := (cs.filter f).length

def printCensus (name : String) (cs : List Case) : IO Unit := do
  let n := cs.length
  IO.println s!"{name}: {n} test cases"
  IO.println s!"    RDF/XML premise: {countTrue (·.premise.isSome) cs} of {n}"
  IO.println s!"    RDF/XML conclusion: {countTrue (·.conclusion.isSome) cs} of {n}"
  IO.println s!"    RDF/XML non-conclusion: {countTrue (·.nonConclusion.isSome) cs} of {n}"
  IO.println s!"    OWL functional-syntax premise: {countTrue (·.fsPremise) cs} of {n}"
  IO.println s!"    functional-syntax only: {countTrue isFunctionalOnly cs} of {n}"
  for ty in testTypes ++ ["ProfileIdentificationTest"] do
    IO.println s!"    {ty}: {countTrue (·.types.contains ty) cs} of {n}"

/-- A self-check that the closure engine this probe drives is actually
wired up and computing: run it over a two-triple graph and confirm
cax-sco fires and an unrelated triple does not appear. Not a
conformance measurement — it is the "the engine is loaded" line. -/
def engineSelfCheck : (Bool × Bool) :=
  let a : WfIri := ⟨"http://ex/A", by decide⟩
  let b : WfIri := ⟨"http://ex/B", by decide⟩
  let c : WfIri := ⟨"http://ex/C", by decide⟩
  let x : WfIri := ⟨"http://ex/x", by decide⟩
  let g : Graph :=
    [⟨.iri a, rdfsSubClassOf, .iri b⟩, ⟨.iri x, rdfType, .iri a⟩]
  let cl := closure g 3
  (memB cl ⟨.iri x, rdfType, .iri b⟩, memB cl ⟨.iri x, rdfType, .iri c⟩)

/-! ## Checked Direct Semantics

Use the API's definite Boolean, Unknown and Error outcomes directly.
The catalogue's expected polarity is read only after the response.
Keep one machine-readable row per case and test type.
-/

namespace Checked
open L4Factoidal.OWL.Conformance L4Factoidal.JSON

private def reason (j : Json) : String :=
  (j.getString? "error" <|> j.getString? "reason").getD ""

private def ask (cat : Catalog) (c : Case) (t : L4Factoidal.OWL.Conformance.Task)
    (fuel : Nat) : Answer × String :=
  match premiseGraph cat c with
  | .error e => (.error, e.line "premise")
  | .ok g =>
    match if t.isEntailment then rbGoalDoc c (t == .negative) else .ok [] with
    | .error e => (.error, e)
    | .ok goal =>
      let j := Harness.OwlChecked.response t (Graph.toSet g) (Graph.toSet goal) fuel
      (Harness.OwlChecked.answer t j, reason j)

private def label : Answer → String
  | .definite true => "true"
  | .definite false => "false"
  | .unknown => "unknown"
  | .error => "error"

def summary (name : String) (s : Score) : String :=
  s!"{name}: {s.correct} correct, {s.wrong} wrong, {s.unknown} unknown, {s.error} error (out of {s.total})"

def run (dir : System.FilePath) (file : String) (ids : List String) (fuel : Nat) : IO UInt32 := do
  let path := dir / file
  unless ← path.pathExists do
    IO.eprintln s!"Missing catalogue {path}"
    return 2
  let some cat ← readCatalog path | return 2
  let mut total : Score := {}
  let mut approved : Score := {}
  let mut seen := []
  for c in cat.cases do
    if !ids.isEmpty && !ids.contains c.id then continue
    if !(c.semantics.contains "DIRECT" && c.species.contains "DL") then continue
    if let some e := rdfXmlPremiseDefect? c then IO.println (fixtureDefectLine c e)
    for t in tasks do
      if !(c.types.contains t.tag) then continue
      if (seen : List (String × String)).contains (c.id, t.tag) then
        IO.eprintln s!"Duplicate checked unit {c.id} {t.tag}"
        return 2
      seen := (c.id, t.tag) :: seen
      let (a, detail) := ask cat c t fuel
      let outcome := assess t a
      total := total.bump outcome
      if statusOf c == "Approved" then approved := approved.bump outcome
      let row := Json.object [
        ("catalogue", .string file), ("iri", .string c.iri), ("id", .string c.id),
        ("type", .string t.tag), ("status", .string (statusOf c)),
        ("profiles", .array (c.profiles.map Json.string)), ("expected", .bool t.expected),
        ("answer", .string (label a)), ("reason", .string detail)]
      IO.println s!"CHECKED-UNIT {row.toString}"
  IO.println (summary "CHECKED DIRECT DL" total)
  IO.println (summary "CHECKED DIRECT DL Approved" approved)
  if total.total == 0 || ids.any (fun id => !seen.any (fun p => p.1 == id)) then
    IO.eprintln "Selection contains no applicable reasoning unit for a requested case"
    return 2
  return if total.perfect then 0 else 1

end Checked

def catalogs : List String :=
  ["profile-RL.rdf", "profile-EL.rdf", "profile-QL.rdf",
   "type-positive-entailment.rdf", "type-inconsistency.rdf",
   "type-consistency.rdf"]

/-! ## Main -/

structure Opts where
  checked : Bool := false
  checkedFuel : Nat := 20000
  dir     : String := "../../third_party/testing/owl"
  only    : List String := []
  capMs   : Nat := 30000
  verbose : Bool := false
  /-- `--profile`: per-row timing of the list engine on `--case` ids. -/
  profile : Bool := false
  /-- `--case ID` (repeatable): the cases `--profile` and
  `--tbox-census` read, and the cases a scored run is restricted to. -/
  cases   : List String := []
  rounds  : Nat := 3
  /-- `--indexed-only`: profile rounds of the indexed engine alone
  (no list-engine rows), for inputs the list engine cannot finish. -/
  indexedOnly : Bool := false
  /-- Which decision procedures this run may use. `--dl` sets the
  materialisation pass and the refuter; `--rl-refute` sets the refuter
  alone. Kept FLAGS rather than made the default so every number can
  be measured from the same binary and each difference attributed to
  the procedure that made it. -/
  regime : Regime := Regime.rl
  /-- `--refute-budget N`: the refuter's per-premise budget. -/
  refuteBudget : Nat := defaultRefuteBudget
  /-- `--refute-ms N`: the wall clock allowed for ONE refuter call.
  `--refute-budget` bounds the search shape; this bounds how long one
  expansion may take. A timeout withholds a verdict — see
  `refuteBounded`. -/
  refuteMs : Nat := defaultRefuteMs
  /-- `--tbox-census`: count the refuter's work per case instead of
  timing it. Prints, for every case, the TBox size, how many of its
  axioms are structurally distinct, the node and label counts of the
  initial tableau state, and the resulting axiom-test count of ONE
  `onePass`. A count is immune to machine load; a stopwatch is not. -/
  tboxCensus : Bool := false
  /-- `--trace`: print the refuter's saturated state for the `--case`
  ids instead of scoring (`traceMain`). -/
  trace : Bool := false
  /-- `--slow-ms N`: print every unit whose judgement took `N` ms or
  more (0, the default, prints none). -/
  slowMs : Nat := 0
  /-- Decide conclusion containment by ONE blank-node mapping over the
  whole conclusion graph (the RDF 1.1 Semantics interpolation lemma).
  This is the default since 2026-09-04. `--wildcard-match` restores the
  superseded per-triple rule, which let each conclusion triple pick its
  own witness and so reported an UPPER BOUND on every OWL score; it is
  kept only so the two numbers come from the same binary
  (`docs/designissues/2026-09-04-owl-conclusion-matching.md`). -/
  strictMatch : Bool := true
  /-- `--species`: score the `test:species` facet (OWL 2 DL against
  FULL) instead of entailment and consistency. -/
  species : Bool := false
  /-- `--profile-id`: score ProfileIdentificationTest for OWL 2 EL, QL
  and RL (`OWL.Profiles`). -/
  profileId : Bool := false
  /-- `--fs-input`: judge the cases that have a functional-style premise
  from their functional-style documents, and again from their RDF/XML
  documents, and report both. -/
  fsInput : Bool := false
  /-- `--rdf-based`: the OWL 2 RDF-Based Semantics regime (issue 721). -/
  rdfBased : Bool := false
  /-- `--srl-diff`: compare the SPARQL-RL OWL 2 RL rule set
  (`SPARQLRL/OwlRl.lean`) with the Lean closure on every premise. -/
  srlDiff : Bool := false
  /-- `--srl-max N`: skip premises of more than N triples in `--srl-diff`. -/
  srlMax : Nat := 5000

/-- Only validated arguments reach the dispatcher. The option catalogue
provides the values and the selected operation, including aliases. -/
def options (s : Harness.OwlOptions.Selection) : Opts :=
  let op := s.operation
  let n := fun key fallback => ((s.arg? key).bind String.toNat?).getD fallback
  let defaults : Opts := {}
  { checked := op == .checked, checkedFuel := n "--checked-fuel" defaults.checkedFuel,
    dir := (s.arg? "--dir").getD defaults.dir, only := s.files.reverse,
    cases := s.values.reverse.filterMap fun (k,v) => if k == "--case" then some v else none
    capMs := n "--cap-ms" defaults.capMs, verbose := s.has "-v",
    profile := op == .timing, trace := op == .trace, species := op == .species,
    profileId := op == .profiles, fsInput := op == .functional, rdfBased := op == .rdfBased,
    srlDiff := op == .srl, srlMax := n "--srl-max" defaults.srlMax,
    slowMs := n "--slow-ms" defaults.slowMs, rounds := n "--rounds" defaults.rounds,
    indexedOnly := s.has "--indexed-only", tboxCensus := op == .census,
    regime := if s.has "--dl" || op == .census then .dl
              else if s.has "--rl-refute" then .rlRefute else .rl,
    strictMatch := !s.has "--wildcard-match",
    refuteMs := n "--refute-ms" defaults.refuteMs,
    refuteBudget := n "--refute-budget" defaults.refuteBudget }

#guard (options {}).refuteBudget == 64 && (options {}).refuteMs == 20000
#guard (options {}).checkedFuel == 20000 && (options {}).capMs == 30000
#guard (options {}).rounds == 3 && (options {}).srlMax == 5000 && (options {}).slowMs == 0
#guard ((Harness.OwlOptions.parse ["--case","A","--case","B","--syntax","all.rdf"]).toOption.map
  fun s => ((options s).cases, (options s).species, (options s).only)) == some (["A","B"],true,["all.rdf"])

/-- The store-parameterised rows of `RLClosureIndexed.conclusionsListS`,
named, in that list's order. -/
def namedRowsS : List (String × (Store → Triple → List Triple)) :=
  [ ("eq-ref-s", eqRefSForS), ("eq-ref-p", eqRefPForS), ("eq-ref-o", eqRefOForS),
    ("eq-sym", eqSymForS), ("eq-trans", eqTransForS),
    ("eq-rep-s", eqRepSForS), ("eq-rep-p", eqRepPForS), ("eq-rep-o", eqRepOForS),
    ("prp-dom", prpDomForS), ("prp-rng", prpRngForS), ("prp-fp", prpFpForS),
    ("prp-ifp", prpIfpForS), ("prp-symp", prpSympForS), ("prp-trp", prpTrpForS),
    ("prp-spo1", prpSpo1ForS), ("prp-spo2", prpSpo2ForS),
    ("prp-eqp1", prpEqp1ForS), ("prp-eqp2", prpEqp2ForS),
    ("prp-inv1", prpInv1ForS), ("prp-inv2", prpInv2ForS), ("prp-key", prpKeyForS),
    ("cls-int1", clsInt1ForS), ("cls-int2", clsInt2ForS), ("cls-uni", clsUniForS),
    ("cls-svf1", clsSvf1ForS), ("cls-svf2", clsSvf2ForS), ("cls-avf", clsAvfForS),
    ("cls-hv1", clsHv1ForS), ("cls-hv2", clsHv2ForS), ("cls-maxc2", clsMaxc2ForS),
    ("cls-maxqc3", clsMaxqc3ForS), ("cls-maxqc4", clsMaxqc4ForS),
    ("cls-oo", clsOoForS),
    ("cax-sco", caxScoForS), ("cax-eqc1", caxEqc1ForS), ("cax-eqc2", caxEqc2ForS),
    ("scm-cls", scmClsForS), ("scm-sco", scmScoForS), ("scm-eqc1", scmEqc1ForS),
    ("scm-eqc2", scmEqc2ForS), ("scm-spo", scmSpoForS), ("scm-eqp1", scmEqp1ForS),
    ("scm-eqp2", scmEqp2ForS), ("scm-dom1", scmDom1ForS), ("scm-dom2", scmDom2ForS),
    ("scm-rng1", scmRng1ForS), ("scm-rng2", scmRng2ForS),
    ("scm-int", scmIntForS), ("scm-uni", scmUniForS) ]

/-- `--profile --indexed-only`: rounds of the indexed engine alone,
timed, with the size after each round, the per-row emitted counts and
times over the round's input, and the `owl:sameAs` / `rdf:type`
population of the store after the round. -/
def profileIndexed (name : String) (cat : Catalog) (c : Case) (rounds : Nat) : IO Unit := do
  say s!"PROFILE-INDEXED {name} {c.id}"
  match premiseGraph cat c with
  | .error o => say (o.line c.id)
  | .ok gp =>
    say s!"  premise triples={gp.length}"
    let idxRef ← IO.mkRef Index.empty
    let t0 ← IO.monoMsNow
    idxRef.set (Index.ofGraph gp)
    let t1 ← IO.monoMsNow
    say s!"  index build: ms={t1 - t0}"
    let mut idx ← idxRef.get
    let mut total := t1 - t0
    let outRef ← IO.mkRef (#[] : Array Triple)
    for r in [0:rounds] do
      let st := Store.ofIndex idx
      for (nm, f) in namedRowsS do
        let ra ← IO.monoMsNow
        outRef.set (st.graph.flatMap (f st)).toArray
        let rb ← IO.monoMsNow
        let out ← outRef.get
        if rb - ra > 0 || out.size > 0 then
          say s!"      {nm}: emitted={out.size} ms={rb - ra}"
      let ta ← IO.monoMsNow
      idxRef.set (stepI idx)
      let tb ← IO.monoMsNow
      let idx' ← idxRef.get
      total := total + (tb - ta)
      say s!"  round {r + 1}: input={idx.all.size} new={idx'.all.size - idx.all.size} ms={tb - ta} \
cumulative_ms={total} sameAs={(idx'.withPred owlSameAs).length} rdfType={(idx'.withPred rdfType).length}"
      if idx'.all.size = idx.all.size then
        say s!"  saturated after {r + 1} rounds, {idx'.all.size} triples, cumulative_ms={total}"
        break
      idx := idx'

/-- `--profile` entry: only the named cases, only the timing. -/
def profileMain (o : Opts) : IO UInt32 := do
  let dir : System.FilePath := o.dir
  let names := if o.only.isEmpty then catalogs else o.only
  for name in names do
    let p := dir / name
    if !(← p.pathExists) then
      IO.println s!"  MISSING {name}"
    else
      match ← readCatalog p with
      | none => pure ()
      | some cat =>
        for c in cat.cases do
          if o.cases.contains c.id then
            if o.indexedOnly then profileIndexed name cat c o.rounds
            else profileCase name cat c o.rounds
  return 0

/-! ## `--tbox-census` — counting the refuter's work, not timing it

Before 2026-10-10 `onePass` folded over the WHOLE TBox four times for
a node: once in `injectGlobalAxioms`, once per LABEL in `applyAxioms`,
once in `applyAxiomsEdges` and once in `applyAxiomsConj`, so one pass
tested each axiom `3 * nodes + labels` times. It now reads the TBox
through `Refute.TBoxIndex`, and the count printed here is the upper
bound the index cuts down, not the work done. `search` runs up to
`--refute-budget` passes per goal. These counts do not move when the
machine is loaded, which a wall clock does. -/

/-- Structural equality of TBox axiom pairs. -/
abbrev TAx := L4Factoidal.OWL.ClassExpr × L4Factoidal.OWL.ClassExpr

def axiomBeq (x y : TAx) : Bool :=
  L4Factoidal.OWL.ClassExpr.beq x.1 y.1 && L4Factoidal.OWL.ClassExpr.beq x.2 y.2

def distinctAxioms : List TAx → List TAx
  | []      => []
  | a :: tl =>
      let rest := distinctAxioms tl
      if rest.any (axiomBeq a) then rest else a :: rest

def tboxPredicates : List WfIri :=
  [rdfsSubClassOf, owlEquivalentClass, owlDisjointWith, owlComplementOf]

def censusCase (name : String) (cat : Catalog) (c : Case) (capMs : Nat) : IO Unit := do
  let (res, _) ← premiseClosure cat c capMs Regime.dl
  match res with
  | .error _ => pure ()
  | .ok r =>
    let g := r.graph
    let tbTriples := (g.filter (fun t => tboxPredicates.contains t.p)).length
    let tb := L4Factoidal.OWL.Refute.collectAxioms g
    let tbd := (distinctAxioms tb).length
    let st := L4Factoidal.OWL.Refute.initState g
    let nodes := st.nodes.size
    let labels := st.nodes.foldl (fun a n => a + n.labels.length) 0
    let perPass := tb.length * (3 * nodes + labels)
    IO.println s!"TBOX-CENSUS {name} {c.id} closure={g.length} \
tbox_triples={tbTriples} tbox={tb.length} tbox_distinct={tbd} \
nodes={nodes} labels={labels} tests_per_pass={perPass}"

def censusMain (o : Opts) : IO UInt32 := do
  let dir : System.FilePath := o.dir
  let names := if o.only.isEmpty then catalogs else o.only
  for name in names do
    let p := dir / name
    if !(← p.pathExists) then IO.println s!"  MISSING {name}"
    else
      match ← readCatalog p with
      | none => pure ()
      | some cat =>
        for c in cat.cases do
          if o.cases.isEmpty || o.cases.contains c.id then
            censusCase name cat c o.capMs
  return 0

/-! ## `--trace` — the refuter's saturated state, for one case

`--trace --case ID [catalog.rdf]` runs the premise closure under the
selected regime and then, instead of scoring, prints what the tableau
refuter sees: the graph-level violation test, the TBox size, the node
labels after deterministic saturation (`onePass` to quiescence, capped
by `--rounds`), the pending union and merge choices, and the verdict
of `tableauConsistent`. A diagnostic: it decides nothing. -/

def shortIri (i : WfIri) : String :=
  let s := i.val
  let afterHash := Harness.lastAfter s "#"
  if afterHash != s then afterHash else Harness.lastAfter s "/"

def shortTerm : Term → String
  | .iri i     => shortIri i
  | .bnode b   => s!"_:{b}"
  | .literal l => s!"\"{l.val.lexicalForm}\"^^{shortIri l.val.datatype}"
  | t          => showTerm t

def shortSubject (s : Subject) : String := shortTerm s.toTerm

partial def showCe : L4Factoidal.OWL.ClassExpr → String
  | .named c => shortIri c
  | .someOf p c => s!"∃{shortIri p}.{showCe c}"
  | .allOf p c => s!"∀{shortIri p}.{showCe c}"
  | .hasValue p v => s!"∋{shortIri p}.{shortTerm v}"
  | .intersection cs => "(" ++ String.intercalate " ⊓ " (cs.map showCe) ++ ")"
  | .union cs => "(" ++ String.intercalate " ⊔ " (cs.map showCe) ++ ")"
  | .complement c => s!"¬{showCe c}"
  | .minCard n p => s!"≥{n}{shortIri p}"
  | .maxCard n p => s!"≤{n}{shortIri p}"
  | .exactCard n p => s!"={n}{shortIri p}"
  | .minQualCard n p c => s!"≥{n}{shortIri p}.{showCe c}"
  | .maxQualCard n p c => s!"≤{n}{shortIri p}.{showCe c}"
  | .exactQualCard n p c => s!"={n}{shortIri p}.{showCe c}"
  | .oneOf vs => "{" ++ String.intercalate "," (vs.map shortTerm) ++ "}"
  | .dataRestriction dt fs =>
      s!"{shortIri dt}[" ++ String.intercalate "," (fs.map (fun (f, v) =>
        s!"{shortIri f} {shortTerm v}")) ++ "]"
  | .unknown => "?"

/-- Dump the refuter's view of one graph: TBox, saturated labels,
    pending choices, verdict. `axioms` prints the TBox. -/
def traceGraph (g : Graph) (rb : Nat) (passes : Nat) (axioms : Bool) : IO Unit := do
    IO.println s!"  closure triples={g.length} immediateInconsistency={L4Factoidal.OWL.Refute.immediateInconsistency g} inCountingFragment={L4Factoidal.OWL.CountingOracle.inCountingFragment g} classSizeUnsat={L4Factoidal.OWL.CountingOracle.classSizeUnsat g}"
    let tA ← IO.monoMsNow
    let tb ← IO.lazyPure (fun _ => L4Factoidal.OWL.Refute.collectAxioms g)
    IO.println s!"  tbox axioms={tb.length}"
    let tB ← IO.monoMsNow
    IO.println s!"  TIME collectAxioms {tB - tA} ms"
    -- The parts of `collectAxioms`, each timed on its own.
    let t0 ← IO.monoMsNow
    let ix ← IO.lazyPure (fun _ => Index.ofGraph g)
    IO.println s!"  TIME Index.ofGraph size={ix.all.size} {(← IO.monoMsNow) - t0} ms"
    let sto ← IO.lazyPure (fun _ => Store.ofIndex ix)
    let t1 ← IO.monoMsNow
    let us ← IO.lazyPure (fun _ => L4Factoidal.OWL.Refute.unsatNamedClassesS sto)
    IO.println s!"  TIME unsatNamedClasses n={us.length} {(← IO.monoMsNow) - t1} ms"
    let t2 ← IO.monoMsNow
    let a1 ← IO.lazyPure (fun _ => L4Factoidal.OWL.Refute.namedRestrictionAxioms us sto)
    IO.println s!"  TIME namedRestrictionAxioms n={a1.length} {(← IO.monoMsNow) - t2} ms"
    let t3 ← IO.monoMsNow
    let a2 ← IO.lazyPure (fun _ => L4Factoidal.OWL.Refute.namedBooleanAxioms us sto ++
      L4Factoidal.OWL.Refute.namedOneOfAxioms sto ++
      L4Factoidal.OWL.Refute.disjointUnionAxioms us sto)
    IO.println s!"  TIME boolean/oneOf/disjointUnion n={a2.length} {(← IO.monoMsNow) - t3} ms"
    let t4 ← IO.monoMsNow
    let a3 ← IO.lazyPure (fun _ => L4Factoidal.OWL.Refute.domainRangeAxioms us sto)
    IO.println s!"  TIME domainRangeAxioms n={a3.length} {(← IO.monoMsNow) - t4} ms"
    let t5 ← IO.monoMsNow
    let raw ← IO.lazyPure (fun _ => L4Factoidal.OWL.Refute.collectAxiomsS sto)
    IO.println s!"  TIME collectAxiomsS n={raw.length} {(← IO.monoMsNow) - t5} ms"
    let t6 ← IO.monoMsNow
    let sp ← IO.lazyPure (fun _ => L4Factoidal.OWL.Refute.splitUnionAntecedents raw)
    IO.println s!"  TIME splitUnionAntecedents n={sp.length} {(← IO.monoMsNow) - t6} ms"
    let t7 ← IO.monoMsNow
    let dd ← IO.lazyPure (fun _ => L4Factoidal.OWL.Refute.dedupAxioms sp)
    IO.println s!"  TIME dedupAxioms n={dd.length} {(← IO.monoMsNow) - t7} ms"
    if axioms then
      for (a, d) in tb do
        IO.println s!"    AX {showCe a} ⊑ {showCe d}"
    let mut st : L4Factoidal.OWL.Refute.RState :=
      { L4Factoidal.OWL.Refute.initState g with tbox := tb }
    let mut n := 0
    IO.println s!"  initState nodes={st.nodes.size}"
    for _ in [0:passes] do
      let t0 ← IO.monoMsNow
      let cl := L4Factoidal.OWL.Refute.clashNodes g st
      IO.println s!"  TIME clashNodes {(← IO.monoMsNow) - t0} ms -> {cl}"
      if cl then break
      let t1 ← IO.monoMsNow
      let (st', ch) := L4Factoidal.OWL.Refute.onePass tb g st
      IO.println s!"  TIME onePass {(← IO.monoMsNow) - t1} ms nodes={st'.nodes.size} changed={ch}"
      st := st'
      n := n + 1
      if !ch then break
    -- One round's rules timed apart, each over the saturated state (the
    -- states are not threaded, so this apportions the work only).
    let ix := L4Factoidal.OWL.Refute.TBoxIndex.build tb
    let mut tRules := 0
    let mut tAx := 0
    let mut tEdges := 0
    let mut tConj := 0
    let mut nLabels := 0
    let leaders := L4Factoidal.OWL.Refute.groupLeaders st
    for nd in leaders do
      let ls := L4Factoidal.OWL.Refute.labelsOf st nd.id
      nLabels := nLabels + ls.length
      let a0 ← IO.monoNanosNow
      for l in ls do
        let r ← IO.lazyPure (fun _ => (L4Factoidal.OWL.Refute.applyLabelRules g st nd.id l).2)
        if r then pure () else pure ()
      let a1 ← IO.monoNanosNow
      for l in ls do
        let r ← IO.lazyPure (fun _ => (L4Factoidal.OWL.Refute.applyAxioms
          (ix.byKey.getD (L4Factoidal.OWL.Refute.ceIndexKey l) []) st nd.id l).2)
        if r then pure () else pure ()
      let a2 ← IO.monoNanosNow
      let r2 ← IO.lazyPure (fun _ => (L4Factoidal.OWL.Refute.applyAxiomsEdges ix g st nd.id).2)
      let a3 ← IO.monoNanosNow
      let r3 ← IO.lazyPure (fun _ => (L4Factoidal.OWL.Refute.applyAxiomsConj ix st nd.id).2)
      let a4 ← IO.monoNanosNow
      if r2 || r3 then pure () else pure ()
      tRules := tRules + (a1 - a0)
      tAx := tAx + (a2 - a1)
      tEdges := tEdges + (a3 - a2)
      tConj := tConj + (a4 - a3)
    IO.println s!"  ROUND leaders={leaders.length} labels={nLabels} labelRules={tRules / 1000000}ms axioms={tAx / 1000000}ms edges={tEdges / 1000000}ms conj={tConj / 1000000}ms edgeProps={ix.edgeProps.length}"
    IO.println s!"  passes={n} clash={L4Factoidal.OWL.Refute.clashNodes g st} nodes={st.nodes.size} extra_edges={st.extra.size} ident={st.ident.length} distinct_groups={st.distinctGroups.length}"
    let t2 ← IO.monoMsNow
    let (stF, forced) := L4Factoidal.OWL.Refute.forcedIdentifications g st
    IO.println s!"  forcedIdentifications changed={forced} ident_after={stF.ident.length}"
    IO.println s!"  TIME forcedIdentifications {(← IO.monoMsNow) - t2} ms"
    for (a, b) in stF.ident do
      IO.println s!"    IDENT {shortTerm a} = {shortTerm b}"
    -- Per-node cost of the propositional clash: label sets with two or
    -- more unions, their clause sets, and the slowest ones.
    let pix := L4Factoidal.OWL.Refute.LhsAtomIndex.build st.tbox
    let mut rows : Array (Nat × Nat × Nat × Nat × String) := #[]
    for nd in L4Factoidal.OWL.Refute.groupLeaders st do
      let ls := L4Factoidal.OWL.Refute.labelsOf st nd.id
      let nu := (ls.filter (fun l => match l with | .union _ => true | _ => false)).length
      if nu ≥ 2 then
        let tq ← IO.monoMsNow
        let cs ← IO.lazyPure (fun _ => L4Factoidal.OWL.Refute.nodeClausesIx pix ls 3)
        let tq2 ← IO.monoMsNow
        let r ← IO.lazyPure (fun _ => L4Factoidal.OWL.Refute.clausesSatisfiable L4Factoidal.OWL.Refute.propFuel cs)
        let tq3 ← IO.monoMsNow
        rows := rows.push (tq3 - tq2, tq2 - tq, cs.length, ls.length, s!"{shortSubject nd.id} {repr r}")
    let sorted := rows.qsort (fun a b => a.1 > b.1)
    IO.println s!"  PROP nodes_with_2_unions={rows.size} total_sat_ms={rows.foldl (fun a r => a + r.1) 0} total_clause_ms={rows.foldl (fun a r => a + r.2.1) 0}"
    for r in sorted.toList.take 5 do
      IO.println s!"    PROP sat={r.1}ms clauses_built={r.2.1}ms n_clauses={r.2.2.1} labels={r.2.2.2.1} {r.2.2.2.2}"
    let t3 ← IO.monoMsNow
    IO.println s!"  propositionalClash={L4Factoidal.OWL.Refute.propositionalClash st}"
    let t4 ← IO.monoMsNow
    IO.println s!"  nominalClash={L4Factoidal.OWL.Refute.nominalClash g st}"
    let t5 ← IO.monoMsNow
    IO.println s!"  TIME propositional {t4 - t3} ms nominal {t5 - t4} ms"
    IO.println s!"  pendingNominal={(L4Factoidal.OWL.Refute.pendingNominal g st).map List.length}"
    for nd in st.nodes do
      IO.println s!"    NODE {shortSubject nd.id}: {String.intercalate ", " (nd.labels.map showCe)}"
    for e in st.extra do
      IO.println s!"    EDGE {shortSubject e.s} {shortIri e.p} {shortTerm e.o} counts={e.counts}"
    match L4Factoidal.OWL.Refute.pendingUnion st with
    | some (i, cs) => IO.println s!"  pendingUnion {shortSubject i}: {String.intercalate " | " (cs.map showCe)}"
    | none => IO.println "  pendingUnion none"
    match L4Factoidal.OWL.Refute.pendingMerge g st with
    | some ps => IO.println s!"  pendingMerge {String.intercalate "; " (ps.map (fun (a, b) => s!"{shortTerm a}={shortTerm b}"))}"
    | none => IO.println "  pendingMerge none"
    IO.println s!"  tableauConsistent(budget {rb}) = {repr (L4Factoidal.OWL.Refute.tableauConsistent g rb)}"

def traceCase (name : String) (cat : Catalog) (c : Case) (capMs : Nat) (rg : Regime)
    (rb : Nat) (passes : Nat) : IO Unit := do
  IO.println s!"TRACE {name} {c.id}"
  let (res, _) ← premiseClosure cat c capMs rg
  match res with
  | .error o => IO.println (o.line c.id)
  | .ok r =>
    traceGraph r.graph rb passes true
    -- A positive-entailment case: the refutation goals of its
    -- conclusion, each over the premise closure.
    match c.conclusion with
    | none => pure ()
    | some ctxt =>
      match parseDoc "conclusion" c.iri ctxt with
      | .error e => IO.println s!"  conclusion parse error: {e}"
      | .ok gc =>
        -- The graph `judgePositive` hands the refuter: the closure
        -- with the comprehension layer and one re-closure.
        let gw := L4Factoidal.OWL.Comp.comprehensionLayer r.graph
        let pg ← if gw.length == r.graph.length then pure r.graph else do
          let t2 ← IO.monoMsNow
          pure (← closureIO gw closureFuel (t2 + capMs)).graph
        match L4Factoidal.OWL.Refute.negationGoals (renameConclusionBNodes gc) with
        | none => IO.println "  GOALS none"
        | some goals =>
          IO.println s!"  GOALS {goals.length} (over {pg.length} triples)"
          for goal in goals do
            IO.println "  GOAL:"
            for t in goal do
              IO.println s!"    G {shortSubject t.s} {shortIri t.p} {shortTerm t.o}"
            traceGraph (pg ++ goal) rb passes false

def traceMain (o : Opts) : IO UInt32 := do
  let dir : System.FilePath := o.dir
  let names := if o.only.isEmpty then catalogs else o.only
  for name in names do
    let p := dir / name
    if !(← p.pathExists) then IO.println s!"  MISSING {name}"
    else
      match ← readCatalog p with
      | none => pure ()
      | some cat =>
        for c in cat.cases do
          if o.cases.contains c.id then
            traceCase name cat c o.capMs o.regime o.refuteBudget o.rounds
  return 0

/-! ## Cross-syntax agreement (`--species`, second block)

OWL 2 Conformance section 2 and the test-case format: when a test case
gives an ontology in two syntaxes, the two documents express the same
ontology. The functional-style document, mapped to RDF by OWL 2 Mapping
to RDF Graphs section 2, is therefore a graph isomorphic to the graph of
the RDF/XML document (RDF 1.1 Concepts section 3.6, blank-node
isomorphism). The comparison is made on the premise documents, and
separately on the conclusion (or non-conclusion) documents, of every case
that has both syntaxes. -/

/-- A few triples of `a` with no blank node that `b` lacks: the part of
a difference a reader can act on. -/
def groundDifference (a b : Graph) : List String :=
  (a.filter (fun t => t.bnodes.isEmpty && !b.mem t)).take 3 |>.map showTriple

/-- Compare one RDF/XML document with a document in another syntax; `read`
is that syntax's reader (mapped to RDF). -/
def agreeOne (read : String → Option Graph) (what : String)
    (base : String) (rdfTxt otherTxt : String) : Harness.Outcome × List String :=
  match parseDoc "rdf/xml" base rdfTxt with
  | .error e => (.fail e, [])
  | .ok a =>
    match read otherTxt with
    | none => (.unsupported s!"{what} document outside the grammar", [])
    | some b =>
      match Graph.isomorphicOutcome a b with
      | .equal => (.pass, [])
      | .budgetExceeded => (.skip "isomorphism work budget exceeded", [])
      | .notEqual =>
          (.fail s!"{what}-rdfxml: graphs differ ({a.length} triples from RDF/XML, \
{b.length} from the {what} mapping)",
           (groundDifference a b).map (fun t => s!"only in RDF/XML: {t}") ++
           (groundDifference b a).map (fun t => s!"only in {what}: {t}"))

structure AgreeResult where
  premise    : Harness.Score := {}
  conclusion : Harness.Score := {}

/-- One agreement block: for every case with an RDF/XML document and a
document of the other syntax, in the premise position and in the
conclusion position. `kind` names the pair in the output. -/
def runAgreementWith (name kind : String) (read : String → Option Graph) (what : String)
    (otherPremise : Case → Option String) (otherConclusion : Case → Option String)
    (cat : Catalog) (verbose : Bool) : IO AgreeResult := do
  let mut r : AgreeResult := {}
  for c in cat.cases do
    match c.premise, otherPremise c with
    | some rx, some other =>
        let (o, notes) := agreeOne read what c.iri rx other
        let label := s!"{c.id} [{kind}, premise]"
        match o with
        | .pass => if verbose then IO.println (o.line label)
        | _ => IO.println (o.line label)
        for n in notes do IO.println s!"      {n}"
        r := { r with premise := r.premise.bump o }
    | _, _ => pure ()
    match c.conclusion <|> c.nonConclusion, otherConclusion c with
    | some rx, some other =>
        let (o, notes) := agreeOne read what c.iri rx other
        let label := s!"{c.id} [{kind}, conclusion]"
        match o with
        | .pass => if verbose then IO.println (o.line label)
        | _ => IO.println (o.line label)
        for n in notes do IO.println s!"      {n}"
        r := { r with conclusion := r.conclusion.bump o }
    | _, _ => pure ()
  IO.println (Harness.Score.line s!"{name} {kind} agreement" r.premise)
  IO.println (Harness.Score.line s!"{name} {kind} agreement [conclusion]" r.conclusion)
  return r

def runAgreement (name : String) (cat : Catalog) (verbose : Bool) : IO AgreeResult := do
  let r ← runAgreementWith name "fs-rdfxml" L4Factoidal.OWL.FS.parseFunctionalSyntax
    "functional-syntax" (·.fsPremiseText) (fun c => c.fsConclusionText <|> c.fsNonConclusionText)
    cat verbose
  let x ← runAgreementWith name "owlxml-rdfxml" L4Factoidal.OWL.OwlXml.parseOwlXmlGraph
    "owl-xml" (·.owlXmlPremise) (fun c => c.owlXmlConclusion <|> c.owlXmlNonConclusion)
    cat verbose
  if x.premise.total + x.conclusion.total == 0 then
    IO.println s!"NOT MEASURED {name} owlxml-rdfxml agreement: the catalog has no \
test:owlXmlPremiseOntology or test:owlXmlConclusionOntology element, so no case \
carries an OWL/XML document to compare"
  return r

/-! ## Functional-style input (`--fs-input`)

A case that carries a functional-style premise is judged twice: once with
the functional-style documents (`premise`, `conclusion` and
`nonConclusion` blanked wherever a functional-style twin exists, so the
judges take the `OWL.FS` path) and once with the RDF/XML documents. The
verdict of a test case must not depend on the syntax its ontology is
written in (OWL 2 Conformance section 2), so a unit the two disagree on
is a defect in a reader, in the mapping, or in the fixture. -/

/-- Use the functional-style documents of a case wherever it has them. -/
def fsInputCase (c : Case) : Case :=
  { c with premise := none,
           conclusion := if c.fsConclusionText.isSome then none else c.conclusion,
           nonConclusion := if c.fsNonConclusionText.isSome then none else c.nonConclusion }

def fsInputMain (o : Opts) : IO UInt32 := do
  let dir : System.FilePath := o.dir
  let names := if o.only.isEmpty then ["all.rdf"] else o.only
  let mut notRead : List String := []
  let mut totalFs : Harness.Score := {}
  let mut totalRx : Harness.Score := {}
  for name in names do
    let p := dir / name
    if !(← p.pathExists) then
      IO.println s!"  MISSING {name}"
      notRead := notRead ++ [name]
    else
      match ← readCatalog p with
      | none => notRead := notRead ++ [name]
      | some cat0 =>
        let withFs := cat0.cases.filter (·.fsPremiseText.isSome)
        let withFs := if o.cases.isEmpty then withFs
          else withFs.filter (fun c => o.cases.contains c.id)
        IO.println s!"{name}: {withFs.length} test cases carry a functional-style premise"
        let catFs := { cat0 with cases := withFs.map fsInputCase }
        let catRx := { cat0 with cases := withFs }
        IO.println "-- judged from the functional-style documents"
        let rFs ← runCatalog s!"{name} [fs-input]" catFs o.capMs o.regime o.refuteBudget
                    o.refuteMs o.strictMatch o.verbose o.slowMs
        IO.println "-- judged from the RDF/XML documents (same cases)"
        let rRx ← runCatalog s!"{name} [rdfxml-input]" catRx o.capMs o.regime o.refuteBudget
                    o.refuteMs o.strictMatch o.verbose o.slowMs
        let fsFail := rFs.fails.map (·.2.1)
        let rxFail := rRx.fails.map (·.2.1)
        IO.println s!"FS-INPUT-ONLY-FAILS {name}: {String.intercalate ", " (fsFail.filter (fun i => !rxFail.contains i))}"
        IO.println s!"RDFXML-INPUT-ONLY-FAILS {name}: {String.intercalate ", " (rxFail.filter (fun i => !fsFail.contains i))}"
        totalFs := totalFs.add rFs.score
        totalRx := totalRx.add rRx.score
        IO.println ""
  IO.println (Harness.Score.line "fs-input TOTAL" totalFs)
  IO.println (Harness.Score.line "rdfxml-input TOTAL (same cases)" totalRx)
  for f in notRead do
    IO.println s!"  catalog not read: {f}"
  return (if notRead.isEmpty then 0 else 1)

/-- `--rdf-based`: the OWL 2 RDF-Based Semantics regime over each
catalog named (default `all.rdf`, the union of the others, so no unit
is counted twice). Exit 0 when no unit FAILS; a `not-refuted` unit is
not a failure and not a pass. -/
def rdfBasedMain (o : Opts) : IO UInt32 := do
  let dir : System.FilePath := o.dir
  let names := if o.only.isEmpty then ["all.rdf"] else o.only
  IO.println "regime: OWL 2 RDF-Based Semantics (--rdf-based): RL closure + RDF-Based rules"
  IO.println s!"  ({rbRounds} rounds); no comprehension layer, no materialisation, no refuter."
  IO.println "  Buckets: pass = entailment or inconsistency PROVED; not-refuted ="
  IO.println "  non-entailment or consistency NOT REFUTED (never counted as proved);"
  IO.println "  fail = not proved (positive, inconsistency) or refuted (negative, consistency)."
  IO.println s!"  Separate line [{balancedTag}] (issue 732): a PositiveEntailmentTest or"
  IO.println "  InconsistencyTest the rules did not prove, whose pair is balanced (section 7.3),"
  IO.println "  is given to the DL path (--dl: RL closure, materialisation, refuter, certificate)."
  IO.println "  Its answers are never counted in the [rdf-based] lines or the exit code."
  let mut total : RbScore := {}
  let mut notRead : List String := []
  let overrides ← loadLocalOverrides "owl-rdf-based"
  let mut applied : List String := []
  let mut stale : List String := []
  for name in names do
    let p := dir / name
    if !(← p.pathExists) then
      IO.println s!"  MISSING {name}"
      notRead := notRead ++ [name]
    else
      match ← readCatalog p with
      | none => notRead := notRead ++ [name]
      | some cat0 =>
        let cat := if o.cases.isEmpty then cat0
          else { cat0 with cases := cat0.cases.filter (fun c => o.cases.contains c.id) }
        let r ← runRdfBased name cat o.capMs o.verbose overrides
                  (some (o.refuteBudget, o.refuteMs, o.strictMatch))
        total := total.add r.score
        applied := applied ++ r.applied
        stale := stale ++ r.stale
        IO.println ""
  for l in scopeLines "rdf-based" Scope.rdfBased do IO.println l
  for f in notRead do
    IO.println s!"  catalog not read: {f}"
  if !overrides.isEmpty then
    IO.println "LOCAL OVERRIDES (tests/local-overrides, suite owl-rdf-based): a disputed case"
    IO.println "is counted in the local-override bucket, never as a pass."
    for (i, issue) in overrides do
      IO.println s!"  {i}: {issue}"
  for i in stale do
    IO.println s!"FAILURE: STALE local override {i}: a unit of the case now passes"
  let unmatched := overrides.filter (fun kv =>
    !(applied.contains kv.1) && !(stale.contains kv.1) &&
    (o.cases.isEmpty || o.cases.contains kv.1))
  for (i, issue) in unmatched do
    IO.println s!"FAILURE: local override {i} ({issue}) matches no failing unit"
  return (if notRead.isEmpty && total.fail == 0 && total.total > 0 &&
             stale.isEmpty && unmatched.isEmpty then 0 else 1)

/-- `--species`: read each catalog, score the species facet of every
case that carries one. The default catalog is `all.rdf`, the union of
the others. -/
def profileIdMain (o : Opts) : IO UInt32 := do
  let dir : System.FilePath := o.dir
  let names := if o.only.isEmpty then ["all.rdf"] else o.only
  let mut bad := 0
  for name in names do
    let p := dir / name
    if !(← p.pathExists) then
      IO.println s!"  MISSING {name}"
      bad := bad + 1
    else
      match ← readCatalog p with
      | none => bad := bad + 1
      | some cat0 =>
        let cat := if o.cases.isEmpty then cat0
          else { cat0 with cases := cat0.cases.filter (fun c => o.cases.contains c.id) }
        bad := bad + (← runProfileId name cat o.verbose)
  return (if bad == 0 then 0 else 1)

def speciesMain (o : Opts) : IO UInt32 := do
  let dir : System.FilePath := o.dir
  let names := if o.only.isEmpty then ["all.rdf"] else o.only
  let mut total : Harness.Score := {}
  let mut notRead : List String := []
  let overrides ← loadLocalOverrides "owl-species"
  let mut applied : List String := []
  let mut stale : List String := []
  for name in names do
    let p := dir / name
    if !(← p.pathExists) then
      IO.println s!"  MISSING {name}"
      notRead := notRead ++ [name]
    else
      match ← readCatalog p with
      | none => notRead := notRead ++ [name]
      | some cat0 =>
        let cat := if o.cases.isEmpty then cat0
          else { cat0 with cases := cat0.cases.filter (fun c => o.cases.contains c.id) }
        let r ← runSpecies name cat o.verbose overrides
        total := total.add r.score.score
        applied := applied ++ r.applied
        stale := stale ++ r.stale
        IO.println ""
        let _ ← runAgreement name cat o.verbose
        IO.println ""
  for f in notRead do
    IO.println s!"  catalog not read: {f}"
  if !overrides.isEmpty then
    IO.println "LOCAL OVERRIDES (tests/local-overrides, suite owl-species): a disputed case"
    IO.println "is counted in the local-override bucket, never as a pass."
    for (i, issue) in overrides do
      IO.println s!"  {i}: {issue}"
  for i in stale do
    IO.println s!"FAILURE: STALE local override {i}: the species verdict now passes"
  -- An override that took effect nowhere names no scored case (a
  -- `--case` filter that leaves it out is not such a run).
  let unmatched := overrides.filter (fun kv =>
    !(applied.contains kv.1) && !(stale.contains kv.1) &&
    (o.cases.isEmpty || o.cases.contains kv.1))
  for (i, issue) in unmatched do
    IO.println s!"FAILURE: local override {i} ({issue}) matches no scored case"
  return (if notRead.isEmpty && total.fail == 0 && total.total > 0 &&
             stale.isEmpty && unmatched.isEmpty then 0 else 1)


/-! ## `--srl-diff`: the SPARQL-RL OWL 2 RL rule set against the Lean closure

For each case with a premise graph (`premiseGraph`: RDF/XML premise plus
imports, else the functional-syntax or OWL/XML premise), two comparisons
(`SPARQLRL/OwlRlDiff.lean`):

* `[table]`: `OwlRl.owlRlCommon` against `OwlRl.tableClosure` (the table
  rows of the Lean closure). Every case must agree; the exit code is 1 when
  one differs.
* `[library]`: `OwlRl.owlRl` (all rows) against `indexedClosureSN` (the
  closure with the `[ext]` rows). This diagnostic includes extra rules
  beyond the shared W3C tables.

The unit is a test case (not a case and test type), once per catalog. A
premise of more than `--srl-max` triples is skipped and counted. -/

def srlDiffLine (tag id : String) (d : L4Factoidal.SPARQLRL.OwlRl.Diff) (ms : Nat) : String :=
  s!"SRL-DIFF [{tag}] {id}: {if d.agrees then "agree" else "differ"} rules={d.ruleCount} \
lean={d.leanCount} only_rules={d.onlyRules.length} only_lean={d.onlyLean.length} \
clash_rules={d.rulesClash} clash_lean={d.leanClash} ms={ms}"

def srlDiffMain (o : Opts) : IO UInt32 := do
  let dir : System.FilePath := o.dir
  let names := if o.only.isEmpty then ["profile-RL.rdf"] else o.only
  let mut bad := false
  for name in names do
    let p := dir / name
    if !(← p.pathExists) then
      IO.println s!"MISSING {name}"
      bad := true
      continue
    match ← readCatalog p with
    | none => bad := true
    | some cat =>
      let mut agreeT := 0
      let mut differT := 0
      let mut agreeL := 0
      let mut differL := 0
      let mut skipped := 0
      let mut total := 0
      for c in cat.cases do
        if !o.cases.isEmpty && !o.cases.contains c.id then continue
        total := total + 1
        match premiseGraph cat c with
        | .error _ =>
            IO.println s!"SRL-SKIP {c.id}: no premise graph"
            skipped := skipped + 1
        | .ok g =>
          if g.length > o.srlMax then
            IO.println s!"SRL-SKIP {c.id}: premise of {g.length} triples (--srl-max {o.srlMax})"
            skipped := skipped + 1
            continue
          for (tag, f) in [("table", L4Factoidal.SPARQLRL.OwlRl.compareTable),
                           ("library", L4Factoidal.SPARQLRL.OwlRl.compareLibrary)] do
            let t0 ← IO.monoMsNow
            let r := f g
            let n := match r with | .ok d => d.ruleCount + d.leanCount | .error _ => 0
            let t1 ← IO.monoMsNow
            match r with
            | .error e =>
                IO.println s!"SRL-DIFF [{tag}] {c.id}: differ (infer error: {e}) ms={t1 - t0} n={n}"
                if tag == "table" then differT := differT + 1 else differL := differL + 1
            | .ok d =>
                IO.println (srlDiffLine tag c.id d (t1 - t0))
                if !d.agrees then
                  for t in d.onlyRules.take 5 do IO.println s!"    only-rules {showTriple t}"
                  for t in d.onlyLean.take 5 do IO.println s!"    only-lean {showTriple t}"
                if tag == "table" then
                  if d.agrees then agreeT := agreeT + 1 else differT := differT + 1
                else
                  if d.agrees then agreeL := agreeL + 1 else differL := differL + 1
      IO.println s!"{name} [table]: {agreeT} agree, {differT} differ, {skipped} skipped (out of {total})"
      IO.println s!"{name} [library]: {agreeL} agree, {differL} differ, {skipped} skipped (out of {total})"
      if differT > 0 then bad := true
  return (if bad then 1 else 0)

def main (args : List String) : IO UInt32 := do
  if args == ["--capabilities"] then
    IO.println (Harness.OwlOptions.capabilities closureFuel rbRounds defaultCertMs).toString
    return 0
  let selection ← match Harness.OwlOptions.parse args with
    | .error msg => IO.eprintln msg *> pure none
    | .ok s => pure (some s)
  let some s := selection | return 2
  let o := options s
  let dir : System.FilePath := o.dir
  if o.checked then return ← Checked.run dir (o.only.headD "all.rdf") o.cases o.checkedFuel
  IO.println s!"OWL 2 (2012) operation {s.operation.label}, corpus {dir}"
  if s.operation == .reasoning || o.fsInput then
    IO.println s!"regime: {o.regime.describe}, closure fuel {closureFuel}, cap {o.capMs} ms"
    if o.regime.refuter then
      IO.println s!"refuter budget {o.refuteBudget}, per-call cap {o.refuteMs} ms"
      IO.println "Closure alone excludes refutation but includes any selected materialisation."
    IO.println "Experimental scores include consistency and non-entailment by absence of a refutation."
    IO.println "Use --checked-direct to require a proof or model for a definite Direct answer."
  if s.operation == .reasoning || o.fsInput || o.rdfBased then
    IO.println (if o.strictMatch then "conclusion matching: single blank-node mapping"
      else "DIAGNOSTIC ONLY: per-triple wildcard matching over-reports entailments.")
  let (scoOk, unrelatedAbsent) := engineSelfCheck
  IO.println s!"engine self-check: cax-sco fires = {scoOk}, \
unrelated triple absent = {!unrelatedAbsent}"
  if o.tboxCensus then return (← censusMain o)
  if o.profile then return (← profileMain o)
  if o.trace then return (← traceMain o)
  if o.profileId then return (← profileIdMain o)
  if o.species then return (← speciesMain o)
  if o.fsInput then return (← fsInputMain o)
  if o.rdfBased then return (← rdfBasedMain o)
  if o.srlDiff then return (← srlDiffMain o)
  let names := if o.only.isEmpty then catalogs else o.only
  let mut total : Harness.Score := {}
  let mut totalClosure : Harness.Score := {}
  let mut totalRefPass := 0
  let mut totalRefFlip := 0
  let mut totalCertProved := 0
  let mut totalCertUnchecked := 0
  let mut totalM : Measure := {}
  let mut totalCases := 0
  let mut allUnits : List (UnitFacts × Harness.Outcome) := []
  let mut notRead : List String := []
  for name in names do
    let p := dir / name
    if !(← p.pathExists) then
      IO.println s!"  MISSING {name}"
      notRead := notRead ++ [name]
    else
      match ← readCatalog p with
      | none => notRead := notRead ++ [name]
      | some cat0 =>
        -- `--case ID` (repeatable) restricts the scored run to the named
        -- cases. A filtered run's score line covers those cases only.
        let cat := if o.cases.isEmpty then cat0
          else { cat0 with cases := cat0.cases.filter (fun c => o.cases.contains c.id) }
        printCensus name cat.cases
        let r ← runCatalog name cat o.capMs o.regime o.refuteBudget o.refuteMs
                  o.strictMatch o.verbose o.slowMs
        total := total.add r.score
        totalClosure := totalClosure.add r.closureScore
        totalRefPass := totalRefPass + r.refuterPasses
        totalRefFlip := totalRefFlip + r.refuterFlips
        totalCertProved := totalCertProved + r.certProved
        totalCertUnchecked := totalCertUnchecked + r.certUnchecked
        totalM := totalM.add r.measure
        totalCases := totalCases + cat.cases.length
        allUnits := allUnits ++ r.unitFacts
        IO.println ""
  if o.regime.refuter then
    IO.println (Harness.Score.line "TOTAL [closure alone]" totalClosure)
    IO.println (Harness.Score.line "TOTAL [closure or refutation]" total)
  else
    IO.println (Harness.Score.line "TOTAL" total)
  IO.println s!"HARNESS-DIAG-OWL TOTAL: cases={totalCases} units={total.total} \
triples_parsed={totalM.triplesParsed} closure_rounds={totalM.closureRounds} \
clashes={totalM.clashes} cap_hits={totalM.capHits} parse_failures={totalM.parseFailures} \
refuter_passes={totalRefPass} refuter_flips_to_fail={totalRefFlip} \
pe_no_negation_goal={totalM.peNoGoals} pe_refuter_budget={totalM.peBudget} \
pe_countermodel={totalM.peCountermodel} ne_refuter_checked={totalM.neChecked}"
  if o.regime.refuter then
    IO.println s!"REFUTER-REACH: {totalRefPass} units the closure failed were decided \
by refutation; {totalM.peNoGoals} positive-entailment units the closure failed produced \
NO negation goal at all (`negationGoals` does not negate that conclusion shape, so the \
refuter could not state the question), {totalM.peBudget} exhausted the tableau budget, \
{totalM.peCountermodel} were answered with a countermodel."
    IO.println s!"CERTIFICATE TOTAL: {totalCertProved} certificate-checked, \
{totalCertUnchecked} unchecked (out of {totalRefPass} decided by refutation)"

  -- Breakdown of the TOTAL by status and species, and what the
  -- IN-SCOPE lines count (reporting only; see `breakdownLines`). The
  -- catalogs overlap, so these lines add the same units more than once,
  -- exactly as the TOTAL line does.
  let totalScope := scopeOfRegime o.regime
  let totalTag := regimeTag o.regime
  for l in breakdownLines "TOTAL" totalTag totalScope allUnits ({} : Harness.Score)
      (fun s o => s.bump o) Harness.Score.line do
    IO.println l
  for l in scopeLines totalTag totalScope do IO.println l
  for f in notRead do
    IO.println s!"  catalog not read: {f}"
  if totalScope == .directDl then
    let dlUnits := allUnits.filter fun (f, _) => f.species == "DL" && f.direct
    let dlScore := dlUnits.foldl (fun score u => score.bump u.2) ({} : Harness.Score)
    IO.println (Harness.Score.line "EXPERIMENTAL DIRECT DL all statuses" dlScore)
  let selectedUnits := allUnits.filter fun (f, _) => totalScope.inScope f
  let absence := selectedUnits.filter fun (f, result) =>
    (f.ty == "ConsistencyTest" || f.ty == "NegativeEntailmentTest") &&
      (match result with | .pass => true | _ => false)
  IO.println s!"IN-SCOPE EVIDENCE [{totalTag}]: {absence.length} consistency or negative matches without a required model"
  let missing := o.cases.filter fun id => !allUnits.any (fun (f, _) => f.caseId == id)
  for id in missing do IO.eprintln s!"No reasoning unit for {id}"
  return (if notRead.isEmpty && missing.isEmpty && scoOk && !unrelatedAbsent &&
             total.total > 0 && total.pass == total.total then 0 else 1)

end OwlProbe

def main (args : List String) : IO UInt32 := OwlProbe.main args
