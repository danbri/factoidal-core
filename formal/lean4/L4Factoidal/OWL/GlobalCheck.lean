/-
Decide OWL 2 §11.2 on an already converted axiom closure for either
edition. No RDF mapping, DL syntax, profile or implementation support
claim follows from the result. In particular, shared reference names
need not give the same interpretation to all lexical forms.
-/
import L4Factoidal.OWL.GlobalEditions
import L4Factoidal.OWL.Anonymous2009Check
import L4Factoidal.OWL.FamilySyntaxCheck

namespace L4Factoidal.OWL.GlobalCheck
open Struct Struct.Structural Struct.DL Conformance

def anonymous (ref : OWL2Reference) (o : Ontology) : Bool :=
  match ref with
  | .firstBeforeXSD11 | .firstAfterXSD11 => Anonymous2009Check.check o
  | .second => AnonymousCheck.check o

theorem anonymous_iff (ref : OWL2Reference) (o : Ontology) :
    anonymous ref o = true ↔ AnonymousFor ref o.written.axioms := by
  cases ref with
  | firstBeforeXSD11 | firstAfterXSD11 => exact Anonymous2009Check.check_iff o
  | second => exact AnonymousCheck.check_iff o

def check (ref : OWL2Reference) (o : Ontology) : Bool :=
  TopDataCheck.check o && DatatypeDefinitionCheck.check o && DatatypeOrderCheck.check o &&
    RoleSimplicity.check o && RoleHierarchy.check o && anonymous ref o

theorem check_iff (ref : OWL2Reference) (o : Ontology) :
    check ref o = true ↔ GlobalFor ref o.written.axioms := by
  simp only [check, Bool.and_eq_true, TopDataCheck.check_iff,
    DatatypeDefinitionCheck.check_iff, DatatypeOrderCheck.check_iff,
    RoleSimplicity.check_iff, RoleHierarchy.check_iff, anonymous_iff, and_assoc,
    GlobalFor, Datatypes, ontologyId]

theorem of_second {o : Ontology} (pass : check .second o = true) (ref : OWL2Reference) :
    check ref o = true :=
  (check_iff ..).mpr (((check_iff ..).mp pass).of_second ref)

/-- A general finite presentation needs the written axiom set of each
closure to recover all vertices, including isolated individuals. -/
def family {Id : Type} (ref : OWL2Reference) (keys : List Id)
    (closures : (i : Id) → i ∈ keys → Ontology) : Bool :=
  keys.attach.all fun i => check ref (closures i.val i.property)

theorem family_iff {Id : Type} {F : Family Id} {root : Id} {keys : List Id}
    {closures : (i : Id) → i ∈ keys → Ontology}
    (reach : ∀ i, i ∈ keys ↔ Imports.Closure F.edge root i)
    (sources : ∀ i (h : i ∈ keys), (closures i h).written.axioms = F.axiomSet i)
    (ref : OWL2Reference) :
    family ref keys closures = true ↔ F.GlobalForEach root ref := by
  rw [family,List.all_eq_true]
  constructor
  · intro all i path
    have h := (reach i).mpr path
    have hit := (check_iff ref (closures i h)).mp
      (all ⟨i,h⟩ (List.mem_attach ..))
    rwa [sources i h] at hit
  · intro iok i _
    rw [check_iff, sources]
    exact iok _ ((reach _).mp i.property)

variable {r : Mapping.Resolve.Retrieval} {i : RDF.WfIri} (out : Mapping.Resolve.Result r i)

theorem resolved_iff (ref : OWL2Reference) :
    family ref out.keys out.closureAt = true ↔ out.family.GlobalForEach out.root ref :=
  family_iff out.keys_iff (fun _ h => out.closureAt_eq h) ref

/-- Full per-source replay agrees with the 2012 report that shares
inherited decisions and checks definitions inside each source. -/
theorem report_agrees :
    family .second out.keys out.closureAt = out.syntaxReport.globals := by
  apply Bool.eq_iff_iff.mpr
  rw [resolved_iff, Family.global_second, out.syntaxReport_spec.globals]

theorem report_transfers (hit : out.syntaxReport.globals = true) (ref : OWL2Reference) :
    family ref out.keys out.closureAt = true :=
  (resolved_iff out ref).mpr ((out.syntaxReport_spec.globals.mp hit).for_reference ref)

#print axioms anonymous_iff
#print axioms check_iff
#print axioms of_second
#print axioms family_iff
#print axioms resolved_iff
#print axioms report_agrees
#print axioms report_transfers
end L4Factoidal.OWL.GlobalCheck
