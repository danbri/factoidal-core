import Harness.OwlScopeReport
import L4Factoidal.OWL.DirectTestInputs
import L4Factoidal.JSON.Serialize
import L4Factoidal.OWL.ProfileRefinement
import L4Factoidal.OWL.StructureFromRdf
import L4Factoidal.OWL.MappingDocument
import L4Factoidal.OWL.VerifiedDirect
import L4Factoidal.OWL.ReadingComparison
import L4Factoidal.OWL.FunctionalSyntax

/-!
Review the OWL 2 RDF mapping on the normative RDF/XML case inputs in
all.rdf. See docs/20261214-owl-rdf-annotation-inventory.md. Each document
goes to the three readers on its own, without imported declarations, a supplied
header, another syntax or a premise used to type a conclusion. A candidate
is a reader result. Neither DL validity nor semantic conformance follows.

FAMILY lines additionally measure complete families where an import
predicate is present, plus named class and object property links for all tasks.
WITNESS lines retain all family answers and try additional certificates
only for mapped inputs left undecided. Disagreements keep their labels.
NONCONCLUSION records an independent consistency check on the same
resolved non-conclusion used by the negative entailment checker (§3.1.2.2).
The separate mapped field in MAPPING lines reports Checked.read. Its successful
results satisfy Mapping.Maps for the parsed graph. A null means the
fragment did not return a result. Neither reader checks DL conditions.
The profile vector tests annotation positions alone in EL, QL, RL order.
Counts refer to occurrences in each returned structural document. An
ontology annotation and an assertion from that same row of ANN have
separate positions under Mapping §§3.2.3 and 3.2.5.
-/

/-
Additional RDF/XML family observations for the pinned OWL 2 export.
Only wrappers explicitly linked to the case may supply an auxiliary
document. The independent XML audit validates the normative syntax,
wrapper records and case selection. This is a fixture adapter, separate
from the certified graph operations.
-/

namespace OwlFamilyReview
open L4Factoidal.RDF L4Factoidal.OWL Struct Mapping.Resolve L4Factoidal.JSON

def roleName : Profiles.Identification.Purpose → String
  | .input => "input"
  | .premise => "premise"
  | .conclusion => "conclusion"
  | .nonConclusion => "nonConclusion"

structure Observation where
  route : String
  result : Except String (Nat × Ontology)

def Observation.logical (o : Observation) := o.result.toOption.map Prod.snd

def Observation.json (o : Observation) (c : OwlProbe.Case) (role : String) : Json :=
  .object [("id",.string c.id), ("iri",.string c.iri), ("role",.string role),
    ("route",.string o.route), ("wrappers",.array (c.imports.map Json.string)),
    ("keys", (o.result.toOption.map fun p => Json.number (toString p.1)).getD .null),
    ("axioms", (o.logical.map fun d => Json.number (toString d.axioms.length)).getD .null),
    ("reason", match o.result with | .ok _ => .null | .error why => .string why)]

private def iri (s : String) : Except String WfIri :=
  if h : isIri s then .ok ⟨s,h⟩ else .error ("invalid fixture IRI " ++ s)

/-- Reject conflicting records for one wrapper. Repeated identical
triples in the RDF/XML catalogue have no effect. -/
private def auxiliary (imports : List OwlProbe.ImportDoc) (w : String) :
    Except String (WfIri × String) := do
  let records : List (String × Option String) := (imports.filter (·.wrapper == w)).map (fun d => (d.ontIri,d.text))
  let [(i,some text)] := records.eraseDups | throw ("absent or ambiguous wrapper " ++ w)
  return (← iri i,text)

/-- The test IRI is the retrieval key for the supplied root. We do not
infer aliases from xml:base, ontology names or file extensions. -/
private def fromWrappers (imports : List OwlProbe.ImportDoc) (c : OwlProbe.Case) (g : Graph) :
    Except String (Nat × Ontology) := do
  let start ← iri c.iri
  let available := (← c.imports.mapM (auxiliary imports)).eraseDups
  let names := available.map Prod.fst
  if names.contains start || names.eraseDups.length != names.length then
    throw "ambiguous document key"
  let r : Retrieval := {
    resolve := fun i => if i == start || names.contains i then some i else none
    load := fun i =>
      if i == start then some (.ofList (g.prefixBnodes "root_"))
      else do
        let text ← available.lookup i
        let xs ← (OwlProbe.parseDoc "import" i.val text).toOption
        let n ← names.idxOf? i
        return .ofList (xs.prefixBnodes s!"source{n}_") }
  -- Include fuel counts (subject, IRI) pairs. The catalogue is small.
  match read r ⟨names.length + 1, 256⟩ start with
  | .error why => throw (reprStr why)
  | .ok out => return (out.keys.length,out.logical)

/-- Reuse the checked standalone observation when there is no import
predicate. A listed wrapper alone cannot trigger a retrieval. -/
def observe (imports : List OwlProbe.ImportDoc) (c : OwlProbe.Case) (g : Graph)
    (standalone : Option Ontology) : Observation :=
  if g.any (·.p == Mapping.owlImports) then ⟨"imports",fromWrappers imports c g⟩
  else ⟨"standalone",match standalone with
    | some doc => .ok (1,doc)
    | none => .error "standalone mapping unavailable"⟩

structure Row where
  iri : String
  role : String
  observation : Observation

private structure Question where
  premise : Ontology
  goal : Option Ontology

private def question (rows : List Row) (c : OwlProbe.Case) (task : Conformance.Task) :
    Except String Question := do
  if !c.normSyntax.contains "RDFXML" then throw "no normative RDF/XML"
  let getDoc (role : String) :=
    (rows.find? (fun r => r.iri == c.iri && r.role == role)).bind (·.observation.logical)
  let some p := getDoc "premise" | throw "premise outside mapping fragment"
  if let some purpose := task.goal then
    let some q := getDoc (OwlFamilyReview.roleName purpose)
      | throw "goal outside mapping fragment"
    return ⟨p,some q⟩
  return ⟨p,none⟩

-- Include larger axiom closures in this review. Application defaults
-- and the semantic definition of a model are independent of this choice.
private def limits : Finite.Limits := { maxAxioms := 512, maxProposalTerms := 16384 }

/-- The selection comes from the catalogue. Search capabilities describe
only this client. They are never used to decide DL membership. -/
private def config : Json :=
  let n := fun x : Nat => Json.number (toString x)
  .object [
    ("edition",.string Conformance.Edition.owl2012.year),
    ("language",.string Conformance.Language.dl.name),
    ("semantics",.string Conformance.Semantics.direct.tag),
    ("syntax",.string "RDFXML"), ("support",.string "partial"),
    ("xmlLiteralMode",.string (match OwlProbe.literalMode with
      | .rdf2004 => "RDFXML-2004"
      | .legacy => "legacy")),
    ("booleanClass", .object [
      ("maxDepth",n BooleanClassCheck.maxDepth), ("maxAxioms",n BooleanClassCheck.maxAxioms),
      ("maxOccurrences",n BooleanClassCheck.maxOccurrences), ("maxAtoms",n BooleanClassCheck.maxAtoms)]),
    ("membership", .object [
      ("maxRounds",n MembershipCheck.maxRounds), ("maxIndividuals",n MembershipCheck.maxIndividuals)]),
    ("witnessTransfer", .object [
      ("rounds", n WitnessTransferCheck.rounds), ("maxLabels", n WitnessTransferCheck.maxLabels),
      ("maxAxioms", n WitnessTransferCheck.maxAxioms)]),
    ("inverseTransfer", .object [
      ("maxDepth", n InverseTransferClash.maxDepth), ("maxLabels", n InverseTransferClash.maxLabels),
      ("maxAxioms", n InverseTransferClash.maxAxioms), ("maxRoots", n InverseTransferClash.maxRoots),
      ("maxExistentials", n InverseTransferClash.maxExistentials)]),
    ("finiteInclusion", .object [
      ("maxDepth", n FiniteInclusionClash.maxDepth), ("maxAxioms", n FiniteInclusionClash.maxAxioms),
      ("maxOperands", n FiniteInclusionClash.maxOperands)]),
    ("fillerProposal", .object [
      ("maxObjects", n Finite.FillerProposal.maxObjects),
      ("maxTerms", n (min limits.maxProposalTerms Finite.FillerProposal.maxTerms)),
      ("maxAxioms", n (min limits.maxAxioms Finite.FillerProposal.maxAxioms))]),
    ("edgeProposal", .object [
      ("maxObjects",n Finite.EdgeProposal.maxObjects), ("maxFrames",n Finite.EdgeProposal.maxFrames),
      ("maxSteps",n (min limits.maxEdgeSteps Finite.EdgeProposal.maxSteps)),
      ("maxTerms",n (min limits.maxProposalTerms Finite.EdgeProposal.maxTerms)),
      ("maxAxioms",n (min limits.maxAxioms Finite.EdgeProposal.maxAxioms))]),
    ("maxAxioms",n limits.maxAxioms), ("maxBits",n limits.bitBudget),
    ("maxPairs",n DisjointClauses.maxPairs),
    ("maxProposalSteps",n limits.maxProposalSteps), ("maxProposalTerms",n limits.maxProposalTerms),
    ("maxAssignments",n limits.maxAssignments), ("maxDepth",n limits.maxDepth),
    ("maxChainLength",n limits.maxChainLength), ("objectSizes",.array [n 1,n 2,n 3,n 4])]

/-- The search receives the same logical projections as the family
check. No expected answer or test identity enters either search. -/
private def Question.observe (q : Question) :
    Direct.Evidence × Option Bool × String × Option Nat :=
  let result := Verified.check limits q.premise q.goal
  (result.prior,result.answer,result.description,result.objects)

def report (rows : List Row) (cases : List OwlProbe.Case) : IO Unit := do
  let imported := rows.filter (fun r => r.observation.route == "imports")
  let accepted := imported.countP (fun r => r.observation.result.isOk)
  IO.println s!"Checked mapping for {accepted}/{imported.length} import-bearing documents"
  if imported.length != 14 || accepted < 5 then
    throw (IO.userError "Unexpected import coverage")
  let mut score : Conformance.Score := {}
  let mut approved : Conformance.Score := {}
  IO.println s!"WITNESS-CONFIG {config.toString}"
  let mut withProof : Conformance.Score := {}
  let mut withApproved : Conformance.Score := {}
  let mut mapped := 0
  for c in cases do
    if !(c.semantics.contains "DIRECT" && c.species.contains "DL") then continue
    for t in Conformance.tasks do
      if !c.types.contains t.tag then continue
      let input := question rows c t
      if t == .negative && c.normSyntax.contains "RDFXML" then
        match input.toOption.bind (·.goal) with
        | none => IO.println s!"NONCONCLUSION RDFXML {c.iri} unavailable -"
        | some q =>
          let model := Verified.check limits q none
          let n := (model.objects.map toString).getD "-"
          IO.println s!"NONCONCLUSION RDFXML {c.iri} {model.description} {n}"
      let result := input.map Question.observe
      if result.isOk then mapped := mapped + 1
      -- An unavailable input counts against coverage. It is not a
      -- checker response on a successfully resolved family.
      let (answer,evidence,finalAnswer,why,size) := match result with
        | .ok (prior,a,name,n) => (prior.answer,prior.description,a,name,n)
        | .error msg => (none,msg,none,msg,none)
      let assess := fun (a : Option Bool) =>
        Conformance.assess t ((a.map Conformance.Answer.definite).getD .unknown)
      let emit (a : Option Bool) (why : String) (extra : List (String × Json)) :=
        Json.object ([
          ("iri", .string c.iri), ("id", .string c.id), ("type", .string t.tag),
          ("status", .string (OwlProbe.statusOf c)), ("expected", .bool t.expected),
          ("answer", (a.map Json.bool).getD .null), ("mapped", .bool result.isOk),
          ("evidence", .string why)] ++ extra)
      let outcome := assess answer
      score := score.bump outcome
      if OwlProbe.statusOf c == "Approved" then approved := approved.bump outcome
      IO.println s!"FAMILY-DIRECT {(emit answer evidence []).toString}"
      let observed := assess finalAnswer
      withProof := withProof.bump observed
      if OwlProbe.statusOf c == "Approved" then withApproved := withApproved.bump observed
      let objects := (size.map fun n => Json.number (toString n)).getD .null
      let row := emit finalAnswer why [("objects",objects)]
      IO.println s!"WITNESS-DIRECT {row.toString}"
  IO.println s!"Family mapping available for {mapped}/{score.total} Direct DL tasks"
  IO.println (OwlProbe.Checked.summary "FAMILY DIRECT DL" score)
  IO.println (OwlProbe.Checked.summary "FAMILY DIRECT DL Approved" approved)
  IO.println (OwlProbe.Checked.summary "WITNESS DIRECT DL" withProof)
  IO.println (OwlProbe.Checked.summary "WITNESS DIRECT DL Approved" withApproved)
  if score.total != 411 || approved.total != 350 || score.wrong + score.error != 0 then
    throw (IO.userError "Unexpected family Direct results")
  -- The XML audit checks the evidence, each newly definite answer
  -- and every disagreement by IRI and task. The strict gate includes all.
  if withProof.total != 411 || withApproved.total != 350 || withProof.error != 0 ||
      withProof.correct < score.correct || withApproved.correct < approved.correct then
    throw (IO.userError "Unexpected evidence results")
  if mapped < 365 || score.correct < 169 || approved.correct < 149 then
    throw (IO.userError "Lost coverage in Direct checks over mapped families")

end OwlFamilyReview

namespace OwlMappingReview
open L4Factoidal.OWL L4Factoidal.OWL.Struct L4Factoidal.JSON

private def number (n : Nat) : Json := .number (toString n)

private def treeSize : Annotation → Nat
  | .mk xs _ _ => 1 + (xs.attach.map (fun a => treeSize a.val)).sum
termination_by a => sizeOf a
decreasing_by
  have := List.sizeOf_lt_of_mem a.property
  simp_wf
  omega

private def nested (xs : List Annotation) : Nat :=
  (xs.map treeSize).sum - xs.length

private def isAssertion : Axiom → Bool
  | .annotationAssertion .. => true
  | _ => false

private structure Counts where
  ontology : Nat := 0
  assertions : Nat := 0
  attached : Nat := 0
  annotatedAxioms : Nat := 0
  attachedAssertions : Nat := 0
  ontologyNested : Nat := 0
  axiomNested : Nat := 0

private def counts (o : Ontology) : Counts :=
  let attachments := o.axioms.map Mapping.annotations
  let assertions := o.axioms.filter isAssertion
  { ontology := o.annotations.length
    assertions := assertions.length
    attached := (attachments.map List.length).sum
    annotatedAxioms := attachments.countP (!·.isEmpty)
    attachedAssertions := (assertions.map fun a => (Mapping.annotations a).length).sum
    ontologyNested := nested o.annotations
    axiomNested := (attachments.map nested).sum }

private def Counts.add (a b : Counts) : Counts :=
  ⟨a.ontology + b.ontology, a.assertions + b.assertions, a.attached + b.attached,
   a.annotatedAxioms + b.annotatedAxioms, a.attachedAssertions + b.attachedAssertions,
   a.ontologyNested + b.ontologyNested, a.axiomNested + b.axiomNested⟩

/-- Total counts Annotation nodes. The assertion itself is an Axiom.
Its attached annotations are included in attached, then their children
are included in nested. -/
private def Counts.json (c : Counts) : Json :=
  let children := c.ontologyNested + c.axiomNested
  .object [
    ("ontology", number c.ontology), ("assertions", number c.assertions),
    ("attached", number c.attached), ("nested", number children),
    ("annotatedAxioms", number c.annotatedAxioms),
    ("attachedAssertions", number c.attachedAssertions),
    ("ontologyNested", number c.ontologyNested), ("axiomNested", number c.axiomNested),
    ("total", number (c.ontology + c.attached + children))]

private def profiles (o : Ontology) : List Bool :=
  ([.el, .ql, .rl] : List Profiles.Profile).map fun p => p.checkAnnotations o

private structure Sample where
  id : String
  iri : String
  role : String
  status : String
  family : OwlFamilyReview.Observation
  reason : Option String := none
  candidate : Option Ontology := none
  mapped : Option Ontology := none
  old : Option Counts := none
  oldError : Option String := none

private def inspect (imports : List OwlProbe.ImportDoc) (c : OwlProbe.Case) (role text : String) : Sample :=
  match OwlProbe.parseDoc role c.iri text with
  | .error e => { id := c.id, iri := c.iri, role, status := "syntax", family := ⟨"syntax",.error e⟩, reason := some e }
  | .ok g =>
    let old := FromRdf.ontologyOfGraph g
    let candidate := Mapping.Document.read g
    let mapped := Mapping.Checked.read g
    let sample : Sample :=
      { id := c.id, iri := c.iri, role, mapped, status := "candidate"
        family := OwlFamilyReview.observe imports c g mapped
        old := old.toOption.map counts
        oldError := match old with | .error e => some e | .ok _ => none }
    match candidate with
    | .error e => { sample with status := "error", reason := some e }
    | .ok o => { sample with candidate := some o }

private def Sample.json (r : Sample) : Json :=
  .object [
    ("id", .string r.id), ("iri", .string r.iri), ("role", .string r.role),
    ("status", .string r.status), ("reason", (r.reason.map Json.string).getD .null),
    ("mapped", (r.mapped.map fun o => Json.object [
      ("axioms", number o.axioms.length), ("annotations", (counts o).json),
      ("profiles", Json.array ((profiles o).map Json.bool))]).getD .null),
    ("annotations", (r.candidate.map fun o => (counts o).json).getD .null),
    ("profiles", (r.candidate.map fun o => Json.array ((profiles o).map Json.bool)).getD .null),
    ("old", (r.old.map Counts.json).getD .null),
    ("oldError", (r.oldError.map Json.string).getD .null)]

/-- Check both the carrier and the multiplicity. A three-member
equivalence or equality repeats its annotation on each binary axiom. -/
private def comments (kind : String) (n : Nat) (o : Ontology) : Bool :=
  let decorated := o.axioms.filter fun a => !(Mapping.annotations a).isEmpty
  decorated.length == n && (counts o).assertions == 0 && decorated.all fun a =>
    Profiles.axiomName a == kind && match Mapping.annotations a with
      | [.mk [] p (.lit _)] => p == Mapping.rdfsComment
      | _ => false

private def negative (o : Ontology) : Bool :=
  let c := counts o
  let decorated := o.axioms.filter fun a => !(Mapping.annotations a).isEmpty
  c.assertions == 0 && c.attached == 6 && c.axiomNested == 3 &&
    decorated.countP (fun a => Profiles.axiomName a == "NegativeObjectPropertyAssertion") == 4 &&
    decorated.countP (fun a => Profiles.axiomName a == "NegativeDataPropertyAssertion") == 2 &&
    decorated.all fun a => match Mapping.annotations a with
      | [.mk [] p (.lit _)] => p == Mapping.rdfsComment
      | [.mk [.mk [] q (.lit _)] p (.lit _)] => p == Mapping.rdfsComment && q == Mapping.rdfsLabel
      | _ => false

private def author : Annotation → Bool
  | .mk [] p (.lit v) =>
      p.val == "http://example.org/author" && v.val.lexicalForm == "Mike Smith"
  | _ => false

private def nestedLabel (o : Ontology) : Bool :=
  match o.annotations, o.axioms.filter isAssertion with
  | [.mk [a] p (.lit v)], [.annotationAssertion [b] q (.named s) (.lit w)] =>
    p == Mapping.rdfsLabel && p == q && s.val == "http://example.org/" &&
    v.val.lexicalForm == "An example ontology" && v == w && author a && author b
  | _, _ => false

private def anonymous (o : Ontology) : Bool :=
  profiles o == [false, false, true] && match o.axioms.filter isAssertion with
    | [.annotationAssertion [] p (.anon _) (.iri target)] =>
        p.val == "http://www.w3.org/2002/07/owl#backwardCompatibleWith" &&
        target.val == "http://www.example.org/"
    | _ => false

private def controls : List (String × (Ontology → Bool)) :=
  [("FS2RDF-different-individuals-2-annotation-ar", comments "DifferentIndividuals" 1),
   ("FS2RDF-different-individuals-3-annotation-ar", comments "DifferentIndividuals" 1),
   ("FS2RDF-disjoint-classes-2-annotation-ar", comments "DisjointClasses" 1),
   ("FS2RDF-disjoint-classes-3-annotation-ar", comments "DisjointClasses" 1),
   ("FS2RDF-equivalent-classes-2-annotation-ar", comments "EquivalentClasses" 1),
   ("FS2RDF-propertychain-2-annotated-ar", comments "SubObjectPropertyOf" 1),
   ("FS2RDF-same-individual-2-annotation-ar", comments "SameIndividual" 1),
   ("FS2RDF-same-individual-3-annotation-ar", comments "SameIndividual" 2),
   ("New-Feature-AxiomAnnotations-001", comments "SubClassOf" 1),
   ("FS2RDF-negative-property-assertion-ar", negative),
   ("New-Feature-AnnotationAnnotations-001", nestedLabel),
   ("WebOnt-backwardCompatibleWith-002", anonymous)]

/-- The supplied RDF contains the two annotated equivalence triples but
no declarations for the three classes. The current standalone reader
reports an unresolved class. If a reader recovers the axioms, both
comments must survive. This control changes no mapping result. -/
private def undeclaredClasses (r : Sample) : Bool :=
  match r.candidate with
  | none => r.status == "error" && r.reason.any (·.contains "unread class expression")
  | some o => comments "EquivalentClasses" 2 o

private def finish (rows : List Sample) : IO Unit := do
  let mapped := rows.filterMap (·.mapped)
  let candidates := rows.filterMap (·.candidate)
  let old := rows.filterMap (·.old)
  let sum := (candidates.map counts).foldl Counts.add {}
  let errors := rows.countP (·.status == "error")
  let syntaxErrors := rows.filter (·.status == "syntax")
  let summary := Json.object [
    ("inputs", number rows.length), ("syntax", number syntaxErrors.length),
    ("mapped", number mapped.length), ("mappedAnnotations", ((mapped.map counts).foldl Counts.add {}).json),
    ("error", number errors), ("candidate", number candidates.length),
    ("annotations", sum.json), ("oldCandidates", number old.length),
    ("old", (old.foldl Counts.add {}).json)]
  IO.println s!"MAPPING-SUMMARY {summary.toString}"
  for (role, n) in [("premise", 459), ("conclusion", 203), ("nonConclusion", 23), ("input", 7)] do
    let actual := rows.countP (·.role == role)
    if actual != n then throw (IO.userError s!"Expected {n} {role} inputs, saw {actual}")
  if rows.length != 692 || candidates.length + errors + syntaxErrors.length != rows.length then
    throw (IO.userError "RDF/XML mapping inventory changed")
  if syntaxErrors.any (fun r => r.id != "FS2RDF-literals-ar" || r.role != "premise") then
    throw (IO.userError "Unexpected RDF/XML parse failure")
  if mapped.length < 387 then throw (IO.userError "Lost coverage in checked OWL RDF mappings")
  for (id, test) in controls do
    let row := rows.find? (fun r => r.id == id && r.role == "premise")
    if !(row.bind (·.mapped)).any test then
      throw (IO.userError s!"Lost mapped annotation result for {id}")
  let failed := controls.filterMap fun (id, test) =>
    let row := rows.find? (fun r => r.id == id && r.role == "premise")
    if (row.bind (·.candidate)).any test then none else some id
  let trio := "FS2RDF-equivalent-classes-3-annotation-ar"
  let failed := if rows.any (fun r => r.id == trio && r.role == "premise" && undeclaredClasses r)
    then failed else trio :: failed
  if !failed.isEmpty then
    throw (IO.userError ("RDF mapping controls failed for " ++ String.intercalate ", " failed))

/-- Use only successfully mapped normative RDF/XML. We have not
proved that a separate checker accepts a structurally equal document.
A supplied import closure is outside this experiment. -/
private def reason (rows : List Sample) (c : OwlProbe.Case) (task : Conformance.Task) :
    Except String Mapping.DirectCheck.Evidence := do
  if !c.normSyntax.contains "RDFXML" then throw "no normative RDF/XML"
  if !c.imports.isEmpty then throw "requires imports"
  let getDoc (role : String) : Option Ontology :=
    (rows.find? (fun r => r.iri == c.iri && r.role == role)).bind (·.mapped)
  let some p := getDoc "premise" | throw "premise outside mapping fragment"
  if let some purpose := task.goal then
    let some q := getDoc (OwlFamilyReview.roleName purpose)
      | throw "goal outside mapping fragment"
    return Mapping.DirectCheck.entailment p q
  return Mapping.DirectCheck.consistency p

/-- Keep these observations separate from the public API run. Unknown
includes every absent input, failed mapping and undecided task. -/
private def direct (rows : List Sample) (cases : List OwlProbe.Case) : IO Unit := do
  let mut score : Conformance.Score := {}
  let mut approved : Conformance.Score := {}
  let mut mapped := 0
  for c in cases do
    if !(c.semantics.contains "DIRECT" && c.species.contains "DL") then continue
    for t in Conformance.tasks do
      if !c.types.contains t.tag then continue
      let result := reason rows c t
      if result.isOk then mapped := mapped + 1
      let answer := result.toOption.bind (·.answer)
      let outcome := Conformance.assess t ((answer.map Conformance.Answer.definite).getD .unknown)
      score := score.bump outcome
      if OwlProbe.statusOf c == "Approved" then approved := approved.bump outcome
      let row := Json.object [
        ("iri", .string c.iri), ("id", .string c.id), ("type", .string t.tag),
        ("status", .string (OwlProbe.statusOf c)), ("expected", .bool t.expected),
        ("answer", (answer.map Json.bool).getD .null), ("mapped", .bool result.isOk),
        ("evidence", .string (match result with | .ok e => e.description | .error msg => msg))]
      IO.println s!"MAPPING-DIRECT {row.toString}"
  IO.println s!"Mapping available for {mapped}/{score.total} Direct DL tasks"
  IO.println (OwlProbe.Checked.summary "MAPPED DIRECT DL" score)
  IO.println (OwlProbe.Checked.summary "MAPPED DIRECT DL Approved" approved)
  if score.total != 411 || approved.total != 350 || score.wrong + score.error != 0 then
    throw (IO.userError "Unexpected mapped Direct results")
  if mapped < 363 || score.correct < 160 || approved.correct < 140 then
    throw (IO.userError "Lost coverage in Direct checks over mapped ontologies")

/-- Compare the axiom sets of the standalone reader outputs on each
paired normative input, independently of the answers. Keep even missing
results visible. Only the required goal for each task participates. -/
private def alignment (c : OwlProbe.Case) (role : String) (sample : Sample) : Option Json := do
  guard (c.normSyntax.contains "FUNCTIONAL" && c.normSyntax.contains "RDFXML" &&
    c.semantics.contains "DIRECT" && c.species.contains "DL")
  let tasks := Conformance.tasks.filter fun t => c.types.contains t.tag
  let source ← match role with
    | "premise" => if tasks.isEmpty then none else some c.fsPremiseText
    | "conclusion" => if tasks.any (·.goal == some .conclusion) then some c.fsConclusionText else none
    | "nonConclusion" => if tasks.any (·.goal == some .nonConclusion) then some c.fsNonConclusionText else none
    | _ => none
  let result := match sample.mapped, source.bind FS.parseOntology with
    | none, _ => "rdfUnavailable"
    | _, none => "functionalUnavailable"
    | some p, some q =>
      if !c.imports.isEmpty then "unresolvedImports"
      else match ReadingComparison.check p q with
        | .sameAxioms => "sameAxioms"
        | .sameLogical => "sameLogical"
        | .sameChain => "sameChain"
        | .sameStrings => "sameStrings"
        | .countermodel => "countermodel"
        | .unproved => "unproved"
        | .unresolvedImports => "unresolvedImports"
  return .object [("iri", .string c.iri), ("id", .string c.id), ("role", .string role),
    ("comparison", .string result)]

/-- Run from formal/lean4. The catalogue reader checks case identifiers
and IRIs for uniqueness. Import wrappers are outside the case-role count. -/
def review : IO Unit := do
  let some catalogue ← OwlProbe.readCatalog "../../third_party/testing/owl/all.rdf"
    | throw (IO.userError "Cannot read OWL catalogue")
  -- Inputs are independent. Print in catalogue order, including every
  -- parse or mapping failure. Imports are resolved only within a case.
  let mut jobs : Array (OwlProbe.Case × String × Task Sample) := #[]
  for c in catalogue.cases do
    if c.normSyntax.contains "RDFXML" then
      for (role, text) in [("premise", c.premise), ("conclusion", c.conclusion),
          ("nonConclusion", c.nonConclusion), ("input", c.inputOntology)] do
        if let some source := text then
          let work := Task.spawn fun _ => inspect catalogue.imports c role source
          jobs := jobs.push (c,role,work)
  let mut rows := #[]
  for (c,role,job) in jobs do
    let row := job.get
    OwlScopeReport.emit c "RDFXML" role row.family.logical
    IO.println s!"FAMILY-UNIT {(row.family.json c role).toString}"
    IO.println s!"MAPPING-UNIT {row.json.toString}"
    if let some pair := alignment c role row then
      IO.println s!"ALIGNMENT-UNIT {pair.toString}"
    rows := rows.push row
  finish rows.toList
  direct rows.toList catalogue.cases
  OwlFamilyReview.report (rows.toList.map fun s => ⟨s.iri,s.role,s.family⟩) catalogue.cases

end OwlMappingReview

#eval OwlMappingReview.review
