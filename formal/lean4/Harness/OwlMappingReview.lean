import Harness.OwlProbe
import L4Factoidal.OWL.MappingDocument
import L4Factoidal.OWL.MappingDirectCheck

/-!
Review the OWL 2 RDF mapping on the normative RDF/XML case inputs in
all.rdf. See docs/20261214-owl-rdf-annotation-inventory.md. Each document
goes to the three readers on its own, without imported declarations, a supplied
header, another syntax or a premise used to type a conclusion. A candidate
is a reader result. Neither DL validity nor semantic conformance follows.

The separate mapped field reports NamedCheck.read. Its successful
results satisfy Mapping.Maps for the parsed graph. A null means the
fragment did not return a result. Neither reader checks DL conditions.
The profile vector tests annotation positions alone in EL, QL, RL order.
Counts refer to occurrences in each returned structural document. An
ontology annotation and an assertion from that same row of ANN have
separate positions under Mapping §§3.2.3 and 3.2.5.
-/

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
  reason : Option String := none
  candidate : Option Ontology := none
  mapped : Option Ontology := none
  old : Option Counts := none
  oldError : Option String := none

/-- Share the expensive part of the two reads. -/
private def readers (g : List L4Factoidal.RDF.Triple) :
    Except String Ontology × Option Ontology :=
  if Mapping.NamedCheck.standalone g then
    let p := Mapping.prepare g []
    (Mapping.Document.afterHeader g p, p.bind (Mapping.NamedCheck.finish · []))
  else (Mapping.Document.read g, none)

private theorem readers_eq (g : List L4Factoidal.RDF.Triple) :
    readers g = (Mapping.Document.read g, Mapping.NamedCheck.read g) := by
  by_cases h : Mapping.NamedCheck.standalone g = true
  · have absent : g.any (fun t => t.p == Mapping.owlImports) = false := by
      apply Bool.eq_false_iff.mpr
      intro e
      obtain ⟨t,ht,hp⟩ := List.any_eq_true.mp e
      exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h t ht)).1 (beq_iff_eq.mp hp)
    unfold readers Mapping.Document.read Mapping.NamedCheck.read
    rw [absent, h]
    rfl
  · simp [readers, Mapping.NamedCheck.read, h]

private def inspect (c : OwlProbe.Case) (role text : String) : Sample :=
  match OwlProbe.parseDoc role c.iri text with
  | .error e => { id := c.id, iri := c.iri, role, status := "syntax", reason := some e }
  | .ok g =>
    let old := FromRdf.ontologyOfGraph g
    let (candidate, mapped) := readers g
    let sample : Sample :=
      { id := c.id, iri := c.iri, role, mapped, status := "candidate"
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
  if mapped.length < 132 then throw (IO.userError "Lost coverage in the named-subject mapping fragment")
  for (id, test) in [("New-Feature-AnnotationAnnotations-001", nestedLabel),
      ("WebOnt-backwardCompatibleWith-002", anonymous)] do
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
  if task.isEntailment then
    let some q := getDoc (if task == .negative then "nonConclusion" else "conclusion")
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
  if mapped < 78 || score.correct < 60 || approved.correct < 53 then
    throw (IO.userError "Lost coverage in Direct checks over mapped ontologies")

/-- Run from formal/lean4. The catalogue reader checks case identifiers
and IRIs for uniqueness. Import wrappers are outside the case-role count. -/
def review : IO Unit := do
  let some catalogue ← OwlProbe.readCatalog "../../third_party/testing/owl/all.rdf"
    | throw (IO.userError "Cannot read OWL catalogue")
  let mut rows := #[]
  for c in catalogue.cases do
    if c.normSyntax.contains "RDFXML" then
      for (role, text) in [("premise", c.premise), ("conclusion", c.conclusion),
          ("nonConclusion", c.nonConclusion), ("input", c.inputOntology)] do
        if let some source := text then
          let row := inspect c role source
          IO.println s!"MAPPING-UNIT {row.json.toString}"
          rows := rows.push row
  finish rows.toList
  direct rows.toList catalogue.cases

end OwlMappingReview

#eval OwlMappingReview.review
