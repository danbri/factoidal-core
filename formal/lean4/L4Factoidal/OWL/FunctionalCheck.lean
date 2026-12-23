/-
Client diagnostics for OWL 2 Functional-Style Syntax (2012).
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

The spec uses the written declarations and the populated family.
Extraction from text is a separate boundary. The caller connects
those results to the original documents. A missed parse, an import
requiring resolution and an unsuccessful check are inconclusive.
-/
import L4Factoidal.OWL.DirectDocument
import L4Factoidal.OWL.FunctionalNames
import L4Factoidal.OWL.TypingCheck

namespace L4Factoidal.OWL.FunctionalCheck
open FS FS.Prefix Struct Struct.Structural Conformance Conformance.DLDocument
open Profiles.Identification

inductive Reason where
  | names
  | typing
  deriving DecidableEq, Repr

/-- Preserve a typed standalone structure for subsequent checks.
Neither this state nor an incomplete parse certifies DL membership. -/
inductive Stage where
  | incomplete
  | failed (why : Reason)
  | typed (doc : Ontology)

/-- No interpreter for the IRI grammar is needed for either exclusion. -/
def screen (mode : Mode) (text : String) : Stage := Id.run do
  let some ds := extract text | return .incomplete
  unless namesAllowed mode ds do return .failed .names
  let some o := parseOntology text | return .incomplete
  unless o.imports.isEmpty do return .incomplete
  if (TypingCheck.check o).typed then return .typed o else return .failed .typing

def inspect (mode : Mode) (text : String) : Option Reason :=
  match screen mode text with
  | .failed reason => some reason
  | _ => none

variable {mode : Mode} {text : String} {why : Reason}

/-- Evidence for each finding. The explicit header is a list of
occurrences. Typing uses the set of structural axiom identities. -/
def Evidence (mode : Mode) (text : String) : Reason → Prop
  | .names => ∃ ds, extract text = some ds ∧ namesAllowed mode ds = false
  | .typing => ∃ ds, extract text = some ds ∧ namesAllowed mode ds = true ∧
      ∃ o, parseOntology text = some o ∧ o.imports = [] ∧
        ¬ DL.Typing (ontologyId o.written).axioms

/-- Reflection.
Says: each finding has exactly the indicated positive evidence.
Does not say: a missing finding establishes validity or a reading. -/
theorem inspect_iff (mode : Mode) (text : String) (why : Reason) :
    inspect mode text = some why ↔ Evidence mode text why := by
  cases ex : extract text with
  | none => cases why <;> simp [inspect,screen,Evidence,ex]
  | some ds =>
    cases ok : namesAllowed mode ds with
    | false => cases why <;> simp [inspect,screen,Evidence,ex,ok]
    | true =>
      cases p : parseOntology text with
      | none => cases why <;> simp [inspect,screen,Evidence,ex,ok,p]
      | some o =>
        cases why <;> cases hi : o.imports <;> cases ht : (TypingCheck.check o).typed <;>
          simp [inspect,screen,Evidence,ex,ok,p,hi,← TypingCheck.check_iff,ht]

/-- Representation.
Says: a typed result retains the entire standalone reader output
with its header and mandatory typing evidence.
Does not say: the grammar or datatype requirements hold. -/
theorem typed_iff (mode : Mode) (text : String) (o : Ontology) :
    screen mode text = .typed o ↔
      (∃ ds, extract text = some ds ∧ namesAllowed mode ds = true) ∧
      parseOntology text = some o ∧ o.imports = [] ∧ DL.Typing (ontologyId o.written).axioms := by
  cases ex : extract text with
  | none => simp [screen,ex]
  | some ds =>
    cases ok : namesAllowed mode ds with
    | false => simp [screen,ex,ok]
    | true =>
      cases p : parseOntology text with
      | none => simp [screen,ex,ok,p]
      | some x =>
        by_cases eq : x = o
        · subst x
          cases hi : o.imports <;> cases ht : (TypingCheck.check o).typed <;>
            simp [screen,ex,ok,p,hi,← TypingCheck.check_iff,ht]
        · cases hi : x.imports <;> cases ht : (TypingCheck.check x).typed <;>
            simp [screen,ex,ok,p,hi,ht,eq]

variable {Id V : Type} {D : DS.DatatypeMap V}
    {candidate : Input Id → DL.Family Id → Prop} {d : Input Id}

/-- Link a recovered header and any standalone structure to a supplied
input. A name failure only needs the header. For a typing failure, every
candidate must agree on the structural root, including declarations.
The link requires neither grammar validity nor a successful CP 6. -/
structure Linked (candidate : Input Id → DL.Family Id → Prop) (d : Input Id)
    (mode : Mode) (text : String) : Prop where
  header : ∀ ds, extract text = some ds → ∃ grammar, d.form = .functional ds grammar
  source : ∀ ds, extract text = some ds → namesAllowed mode ds = true →
    ∀ o, parseOntology text = some o → o.imports = [] → Represents candidate d o.written

/-- A necessary name condition for this implementation policy.
In tolerant mode the reader can admit some nonconforming documents. -/
def HeaderAllowed (iri : String → Prop) (mode : Mode) (d : Input Id) : Prop :=
  ∀ ds grammar, d.form = .functional ds grammar → Accepts iri mode ds

theorem header_of_readable {iri : String → Prop} (ok : d.Readable iri) :
    HeaderAllowed iri mode d := by
  intro ds grammar eq
  have valid := ok.1
  rw [eq] at valid
  cases mode with
  | strict => exact valid.1
  | tolerant => exact accepts_tolerant valid.1

/-- Exclusion for both reader modes.
Says: a linked finding rules out even the conjunction of the selected
header policy and the structural conditions, for every candidate.
Does not say: a tolerant acceptance establishes §3.7. -/
theorem obstruction (link : Linked candidate d mode text) (hit : inspect mode text = some why)
    (iri : String → Prop) (standard : DS.DatatypeMap V) (F : DL.Family Id)
    (mem : candidate d F) : ¬ (HeaderAllowed iri mode d ∧ F.Conditions standard d.root) := by
  intro ok
  have ev := (inspect_iff ..).mp hit
  cases why with
  | names =>
    obtain ⟨ds,ex,bad⟩ := ev
    obtain ⟨grammar,form⟩ := link.header ds ex
    exact Bool.false_ne_true (bad.symm.trans (ok.1 ds grammar form).namesAllowed)
  | typing =>
    obtain ⟨ds,ex,accepted,o,parsed,none,bad⟩ := ev
    have same := link.source ds ex accepted o parsed none F mem
    have empty : ∀ i, ¬ o.written.imports i := by simp [Ontology.written,none]
    exact DL.Family.no_conditions_of_typing same empty bad ok.2

/-- Refinement to the specification.
Says: a linked finding prevents DL membership under the Recommendation
for every IRI predicate and datatype map.
Does not say: the extraction or the caller's correspondence is verified. -/
theorem excluded (link : Linked candidate d mode text) (hit : inspect mode text = some why)
    (iri : String → Prop) (standard : DS.DatatypeMap V) : Excluded iri candidate standard d :=
  fun F mem ok => obstruction link hit iri standard F mem ⟨header_of_readable ok.1,ok.2⟩

/-- Task coverage.
Says: even a matching answer in another normative syntax cannot supply
an excluded Functional-Style Syntax input. The link must cover every
supplied alternative for the affected role.
Does not say: the role is needed by any other task on the same case. -/
theorem no_selection {t : Conformance.Task} {test : Test Id} {role : Purpose}
    (norm : test.normative .functional) (used : t.uses role)
    (all : ∀ doc, test.supplied doc → doc.form.kind = .functional → doc.purpose = role →
      Linked candidate doc mode text)
    (hit : inspect mode text = some why) (iri : String → Prop)
    (v : DS.Vocabulary D) (chosen : Conformance.Task.Readings) :
    ¬ t.Selects test (Denotes iri candidate v) chosen :=
  DLDocument.no_selection v norm used (fun doc supplied kind purpose =>
    excluded (all doc supplied kind purpose) hit iri D) chosen

#print axioms inspect_iff
#print axioms typed_iff
#print axioms header_of_readable
#print axioms obstruction
#print axioms excluded
#print axioms no_selection
end L4Factoidal.OWL.FunctionalCheck
