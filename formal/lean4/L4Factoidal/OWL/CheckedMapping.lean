/-
OWL 2 Mapping to RDF Graphs §3 and Structural Specification §3.6.
The executable reader uses finite triple sets. For a standalone
document the Table 5 choice is made by FirstCheck.read. A resolved
import family uses the base reader, with an agreement proof for the
alternative interpretation on the whole retrieval. A miss on either
route has no negative semantic force.
-/
import L4Factoidal.OWL.CheckedMappingStandalone
import L4Factoidal.OWL.CheckedMappingImports
import L4Factoidal.OWL.MappingTaskCheck

namespace L4Factoidal.OWL.CheckedStructure
open L4Factoidal.RDF Mapping RdfBased.JointDatatypes

/-- The same snapshot supplies the documents to the graph reader,
the header and body checks and the comparison of Table 5 readings.
The equality also covers unresolved IRIs and shadowed bindings. -/
structure Snapshot where
  start : WfIri
  retrieval : Resolve.Retrieval
  files : FirstCheck.Documents
  fetch_eq : retrieval.fetch = HeaderFailureCheck.den (FirstCheck.fetch files)

namespace Snapshot

private def imports (g : FiniteGraph) : Bool :=
  FiniteGraph.lift (fun xs => xs.any (·.p == owlImports)) (by
    intro xs ys eq
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,GraphDen.ofList_eq_iff.mp eq]) g

private def one (r : FirstReading) (g : FiniteGraph) : Option Source :=
  (FiniteGraph.lift (FirstCheck.read r) (FirstCheck.read_congr r) g).bind Source.standalone

def input (x : Snapshot) (xml : Prop) := x.retrieval.source x.start xml

private def agrees (x : Snapshot) : FirstReading → Bool
  | .iriOrBlank => true
  | .anyObject => FirstCheck.agreeAt x.files x.start

def read (x : Snapshot) (r : FirstReading) (limits : Resolve.Limits) : Option Source := do
  let g ← FirstCheck.fetch x.files x.start
  if imports g then
    if agrees x r then
      (Resolve.read x.retrieval limits x.start).toOption.map Source.resolved
    else none
  else one r g

variable {x : Snapshot} {mode : Policy} {o : Options} {s : Source}
  {r : FirstReading} {limits : Resolve.Limits} {xml : Prop}

/-- Soundness.
Says: The root's original set of statements has a standalone reading
which supplies exactly this DL input.
Does not say: The other Table 5 reading gives the same result. -/
private theorem one_sound {g : FiniteGraph}
    (found : FirstCheck.fetch x.files x.start = some g) (hit : one r g = some s)
    (law : mode.Allows o) (ok : s.accepts mode = true) (valid : xml) :
    r.DLInput (x.input xml) (JointScope.vocab o) s.theory := by
  have eq : x.retrieval.fetch x.start = some g.denote := by
    rw [x.fetch_eq,HeaderFailureCheck.den,found]
    rfl
  obtain ⟨key,resolved⟩ : ∃ key, x.retrieval.resolve x.start = some key := by
    cases e : x.retrieval.resolve x.start with
    | none => simp [Resolve.Retrieval.fetch,e] at eq
    | some key => exact ⟨key,rfl⟩
  induction g using FiniteGraph.induction with
  | each xs =>
    change (FirstCheck.read r xs).bind Source.standalone = some s at hit
    obtain ⟨d,read,built⟩ := Option.bind_eq_some_iff.mp hit
    exact Source.standalone_input law read built ok valid eq resolved

/-- Composition.
Says: At either reading the checked source is a witness for canonical
parsing through CP 6 and for scope in the same Direct vocabulary.
Does not say: A search limit determines which documents are in DL. -/
theorem read_sound (hit : x.read r limits = some s)
    (law : mode.Allows o) (ok : s.accepts mode = true) (valid : xml) :
    r.DLInput (x.input xml) (JointScope.vocab o) s.theory := by
  unfold read at hit
  obtain ⟨g,found,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases branch : imports g with
  | false =>
    simp [branch] at hit
    exact one_sound found hit law ok valid
  | true =>
    cases same : x.agrees r with
    | false => simp [branch,same] at hit
    | true =>
      cases result : Resolve.read x.retrieval limits x.start with
      | error _ => simp [branch,same,result,Except.toOption] at hit
      | ok out =>
        have eq : Source.resolved out = s := by simpa [branch,same,result,Except.toOption] using hit
        subst s
        cases r with
        | iriOrBlank => exact Source.resolved_input_base out law ok valid
        | anyObject => exact Source.resolved_input_broad out law ok valid x.fetch_eq same

#print axioms read_sound
end Snapshot

/-- An XML projection is available when a graph could not be obtained.
A positive obstruction is the only way to reach 'blocked'. -/
inductive Material where
  | missing
  | xml (text : String)
  | graphs (data : Snapshot)

inductive Observation where
  | mapped (source : Source)
  | blocked (reason : TaskCheck.Obstruction)
  | unknown

namespace Material
variable {m : Material} {r : FirstReading} {d : RdfInput WfIri}
  {limits : Resolve.Limits}

/-- The XML judgement and the link from bytes to graph sets are
premises supplied by the caller. No parser completeness is assumed. -/
def Matches (d : RdfInput WfIri) : Material → Prop
  | .missing => True
  | .xml text => (TaskCheck.Input.xml text).matches d
  | .graphs x => d.xml ∧ d = x.input d.xml

private def diagnose (r : FirstReading) (i : TaskCheck.Input) : Observation :=
  match TaskCheck.inspect i with
  | none => .unknown
  | some f => match r with
    | .iriOrBlank => .blocked f.why
    | .anyObject => if f.both then .blocked f.why else .unknown

def observe (r : FirstReading) (limits : Resolve.Limits) : Material → Observation
  | .missing => .unknown
  | .xml text => diagnose r (.xml text)
  | .graphs x => match x.read r limits with
    | some s => .mapped s
    | none => diagnose r (.graphs x.files x.start)

/-- Obstruction.
Says: Only a finding covering the selected Table 5 reading is used.
Does not say: Every failed parse gives such a finding. -/
private theorem diagnosis {i : TaskCheck.Input} {why : TaskCheck.Obstruction}
    (matchesDoc : i.matches d) (bad : diagnose r i = .blocked why) :
    r.Blocked d := by
  cases h : TaskCheck.inspect i with
  | none => simp [diagnose,h] at bad
  | some f =>
    apply TaskCheck.sound matchesDoc h
    cases r with
    | iriOrBlank => exact .inl rfl
    | anyObject =>
      cases both : f.both with
      | false => simp [diagnose,h,both] at bad
      | true => exact .inr both

/-- Separation.
Says: The diagnostic branch can never supply a structural ontology.
Does not say: A diagnosis always establishes an obstruction. -/
private theorem no_source (r : FirstReading) (i : TaskCheck.Input) (s : Source) :
    diagnose r i ≠ .mapped s := by
  unfold diagnose
  split
  · simp
  · cases r <;> simp
    split <;> simp

/-- Soundness.
Says: A blocked result excludes every XML and population witness
on the supplied retrieval and selected reading.
Does not say: Failure to meet a sufficient DL check has this force. -/
theorem blocked {why} (same : m.Matches d) (bad : observe r limits m = .blocked why) :
    r.Blocked d := by
  cases m with
  | missing => contradiction
  | xml text => exact diagnosis (i := .xml text) same bad
  | graphs x =>
    simp only [observe] at bad
    split at bad
    · contradiction
    · apply diagnosis (i := .graphs x.files x.start) _ bad
      have eq := same.2
      exact ⟨(congrArg RdfInput.fetch eq).trans x.fetch_eq,congrArg RdfInput.start eq⟩

/-- Soundness.
Says: An accepted observation supplies a DL input on the original
retrieval, on the same joint map as the semantic checker.
Does not say: A mapped source automatically passes CP 6. -/
theorem mapped {s : Source} {mode : Policy} {o : Options}
    (same : m.Matches d) (hit : observe r limits m = .mapped s)
    (law : mode.Allows o) (ok : s.accepts mode = true) :
    r.DLInput d (JointScope.vocab o) s.theory := by
  cases m with
  | missing => contradiction
  | xml text => exact (no_source r (.xml text) s hit).elim
  | graphs x =>
    simp only [observe] at hit
    split at hit
    · rename_i s' read
      cases hit
      rw [same.2]
      exact Snapshot.read_sound read law ok same.1
    · exact (no_source _ _ _ hit).elim

#print axioms blocked
#print axioms mapped
end Material
end L4Factoidal.OWL.CheckedStructure
