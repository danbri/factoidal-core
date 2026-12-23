/-
Connect two finite observations to Direct test inputs.
A graph finding uses the retrieval supplied to canonical parsing.
An XML finding requires a faithful projection of the XML events.
Neither a parser exception nor failure to find a graph witness
is itself a certificate.
-/
import L4Factoidal.OWL.MappingTaskDomain
import L4Factoidal.OWL.MappingFailureCheck
import L4Factoidal.OWL.MappingFirstFamilyCheck
import L4Factoidal.RDF.XmlPropertyCheck

namespace L4Factoidal.OWL.Mapping.TaskCheck
open L4Factoidal.RDF Conformance Profiles.Identification

inductive Input where
  | xml (source : String)
  | graphs (files : FirstCheck.Documents) (start : WfIri)

inductive Obstruction where
  | syntax
  | mapping (why : FailureCheck.Reason)
  deriving BEq, DecidableEq, Repr

/-- The Boolean records whether this finding also excludes a reading
with arbitrary objects in the Table 5 rdf:first row. -/
structure Finding where
  why : Obstruction
  both : Bool
  deriving BEq, DecidableEq, Repr

def Finding.covers (f : Finding) (r : FirstReading) : Prop :=
  r = .iriOrBlank ∨ f.both = true

/-- At the XML boundary only a necessary condition on valid inputs
is required. No converse parser correctness assumption is used. -/
def Input.matches {Id : Type} (d : RdfInput Id) : Input → Prop
  | .xml text => d.xml → ∀ rows, XmlPropertyCheck.project text = some rows →
      ∃ ed, XmlPropertySyntax.Admissible ed (XmlPropertyCheck.view rows)
  | .graphs files start =>
    d.fetch = HeaderFailureCheck.den (FirstCheck.fetch files) ∧ d.start = start

def inspect : Input → Option Finding
  | .xml text => if XmlPropertyCheck.rejects text then some ⟨.syntax,true⟩ else none
  | .graphs files start =>
    (FailureCheck.find (FirstCheck.fetch files) start).map fun why =>
      ⟨.mapping why, FirstCheck.agreeAt files start⟩

variable {Id V : Type} {d : RdfInput Id} {r : FirstReading}
    {input : Input} {f : Finding}

/-- Both the reported obstruction and its coverage depend only on the
retrievals as RDF graph sets and the starting access IRI. -/
theorem inspect_congr {xs ys : FirstCheck.Documents}
    (same : HeaderFailureCheck.den (FirstCheck.fetch xs) =
      HeaderFailureCheck.den (FirstCheck.fetch ys)) (start : WfIri) :
    inspect (.graphs xs start) = inspect (.graphs ys start) := by
  simp only [inspect,FailureCheck.find_congr same,FirstCheck.agreeAt_congr same]

theorem inspect_matches {xs ys : FirstCheck.Documents} {i j : WfIri}
    (left : (Input.graphs xs i).matches d) (right : (Input.graphs ys j).matches d) :
    inspect (.graphs xs i) = inspect (.graphs ys j) := by
  obtain ⟨fx,rfl⟩ := left
  obtain ⟨fy,rfl⟩ := right
  exact inspect_congr (fx.symm.trans fy) d.start

/-- Both the population obstruction and the reading comparison
refer to the same access IRI and the same set of retrievals. -/
theorem sound (source : input.matches d) (hit : inspect input = some f)
    (reading : f.covers r) : r.Blocked d := by
  cases input with
  | xml text =>
    simp only [inspect] at hit
    split at hit
    · rename_i reject
      obtain ⟨rows,proj,bad⟩ := XmlPropertyCheck.sound reject
      apply FirstReading.Blocked.of_syntax
      intro xml
      obtain ⟨ed,allowed⟩ := source xml rows proj
      exact bad ed allowed
    contradiction
  | graphs files start =>
    obtain ⟨fetch,rfl⟩ := source
    obtain ⟨reason,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    have no := FailureCheck.sound fetch found
    apply FirstReading.Blocked.of_population no
    cases r with
    | iriOrBlank => exact fun F root doc => FirstReading.populated_iriOrBlank F d.start root doc
    | anyObject =>
      have alt : FirstCheck.agreeAt files d.start = true := reading.resolve_left (by intro h; cases h)
      intro F root doc
      rw [fetch]
      exact FirstCheck.agreeAt_sound alt F root doc

variable {I : Purpose → Type} {docs : ∀ role, RdfInput (I role)}
    {role : Purpose} {t : Task}

/-- For example, a malformed conclusion excludes the positive task,
but the consistency task uses the premise alone. -/
theorem task (used : t.uses role) (source : input.matches (docs role))
    (hit : inspect input = some f) (reading : f.covers r) :
    r.TaskBlocked t docs :=
  ⟨role,used,sound source hit reading⟩

theorem no_reading (used : t.uses role) (source : input.matches (docs role))
    (hit : inspect input = some f) (reading : f.covers r)
    {D : DS.DatatypeMap V} (v : DS.Vocabulary D) :
    ¬ ∃ O, r.DLTask v t docs O :=
  (task used source hit reading).no_task v

#print axioms inspect_congr
#print axioms inspect_matches
#print axioms sound
#print axioms task
#print axioms no_reading
end L4Factoidal.OWL.Mapping.TaskCheck
