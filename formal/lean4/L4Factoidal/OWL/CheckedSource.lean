/-
OWL 2 Structural Specification (2012) §§3–5 and 11, Direct Semantics §2.1.

A client of the family and datatype judgements. Keep the original
sources for the DL conditions and expose the axiom closure to the
logical checker. The policy selects which external grammar laws the
caller can supply. Both choices use the same joint datatype map.
-/
import L4Factoidal.OWL.JointFamilyProofs

namespace L4Factoidal.OWL.CheckedStructure
open L4Factoidal.RDF Struct RdfBased.JointDatatypes

inductive Policy where
  | universal
  | fragments
  deriving Repr, DecidableEq

def Policy.Allows (mode : Policy) (o : Options) : Prop :=
  match mode with
  | .universal => True
  | .fragments => JointFragments.Laws o

/-- The family witness is erased. It prevents an unchecked report or
an arbitrary list of logical axioms from being used as a source. -/
structure Source where
  reading : JointFamily.Reading
  valid : ∃ (Id : Type) (F : DL.Family Id) (root : Id), reading.Valid F root

namespace Source

def logical (s : Source) := s.reading.logical

def standalone (d : Ontology) : Option Source :=
  match h : JointFamily.Reading.standalone d with
  | none => none
  | some x => some ⟨x,⟨Unit,FamilySyntaxCheck.single d,(),JointFamily.Reading.standalone_valid h⟩⟩

variable {d : Ontology} {s : Source}

/-- Representation.
Says: The source retains the single document and its family report.
Does not say: The document meets the DL conditions. -/
theorem standalone_reading (hit : standalone d = some s) :
    JointFamily.Reading.standalone d = some s.reading := by
  unfold standalone at hit
  split at hit
  · contradiction
  · cases hit
    assumption

/-- Representation.
Says: No imported source is missing from a successful standalone reading.
Does not say: This constructor resolves imports. -/
theorem standalone_valid (hit : standalone d = some s) :
    s.reading.Valid (FamilySyntaxCheck.single d) () :=
  JointFamily.Reading.standalone_valid (standalone_reading hit)

/-- Identity.
Says: The standalone logical input is the supplied document.
Does not say: Syntax checking has succeeded. -/
theorem standalone_logical (hit : standalone d = some s) : s.logical = d := by
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp (standalone_reading hit)
  exact (congrArg JointFamily.Reading.logical eq).symm

variable {r : Mapping.Resolve.Retrieval} {start : WfIri} (out : Mapping.Resolve.Result r start)

def resolved : Source :=
  ⟨JointFamily.Reading.resolved out, ⟨_,out.family,out.root,JointFamily.Reading.resolved_valid out⟩⟩

/-- Representation.
Says: The resolved source represents the whole family at its given root.
Does not say: Every retrieval can be resolved. -/
theorem resolved_valid : (resolved out).reading.Valid out.family out.root :=
  JointFamily.Reading.resolved_valid out

/-- Projection.
Says: The logical input is the resolver's projection of the axiom closure.
Does not say: Projecting retains annotations on each source. -/
theorem resolved_logical : (resolved out).logical = out.logical := rfl

/-- Universal acceptance needs no additional lexical premises on
logical axioms or annotations. Fragment acceptance permits precisely
the extra requirements covered by the supplied grammar laws. -/
def accepts (s : Source) (mode : Policy) : Bool :=
  s.reading.family.mandatory && match mode with
  | .universal => JointScope.check s.logical && s.reading.annotations.isEmpty
  | .fragments => JointFragments.check s.logical && s.reading.annotationGrammar

/-- Inclusion.
Says: Allowing the grammar fragments retains all universal acceptances.
Does not say: The grammar laws hold for every choice of parameters. -/
theorem preserves (ok : s.accepts .universal = true) : s.accepts .fragments = true := by
  obtain ⟨mandatory,scopeOk,empty⟩ := (show s.reading.family.mandatory = true ∧
      JointScope.check s.logical = true ∧ s.reading.annotations.isEmpty = true by
    simpa only [accepts,Bool.and_eq_true] using ok)
  simp only [accepts,mandatory,JointFragments.preserves scopeOk,
    JointFamily.Reading.annotationGrammar,List.isEmpty_iff.mp empty,List.all_nil,Bool.and_true]

variable {mode : Policy} {o : Options}

/-- Soundness.
Says: All logical and annotation requirements hold on one map.
Does not say: A failed check rules out any interpretation. -/
private theorem requirements (law : mode.Allows o) (ok : s.accepts mode = true) :
    JointScope.Met o (JointScope.requirements s.logical) ∧
      JointScope.Met o s.reading.annotations := by
  cases mode <;> simp only [accepts,Bool.and_eq_true] at ok
  · refine ⟨JointScope.of_check o ok.2.1,?_⟩
    simp only [List.isEmpty_iff.mp ok.2.2,JointScope.Met,List.not_mem_nil,false_implies,implies_true]
  · exact ⟨JointFragments.met law ok.2.1,JointFamily.Reading.annotation_met law ok.2.2⟩

/-- Soundness.
Says: Every logical axiom is in scope for the selected map.
Does not say: The axioms have a model. -/
theorem scope (law : mode.Allows o) (ok : s.accepts mode = true) :
    StructuralCheck.InScope (JointScope.vocab o) s.logical :=
  JointScope.scope o (requirements law ok).1

/-- Soundness.
Says: Every represented family meets the DL conditions on the same map.
Does not say: A parser read the original bytes correctly. -/
theorem conditions {Id : Type} {F : DL.Family Id} {root : Id}
    (law : mode.Allows o) (ok : s.accepts mode = true) (h : s.reading.Valid F root) :
    F.Conditions (direct o) root :=
  h.dl_of_met (Bool.and_eq_true_iff.mp ok).1 (requirements law ok).1 (requirements law ok).2

#print axioms standalone_reading
#print axioms standalone_valid
#print axioms standalone_logical
#print axioms resolved_valid
#print axioms resolved_logical
#print axioms preserves
#print axioms scope
#print axioms conditions

end Source
end L4Factoidal.OWL.CheckedStructure
