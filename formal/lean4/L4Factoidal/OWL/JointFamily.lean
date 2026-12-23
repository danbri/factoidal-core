/-
OWL 2 (2012) Structural Specification §§3–5 and 11, Profiles §§2–4.
The clients operate on a selected reading of a document. Check the
profile restrictions and the DL conditions on that very same reading.
An unsupported lexical requirement supplies no negative evidence.
-/
import L4Factoidal.OWL.JointAnnotationScope
import L4Factoidal.OWL.JointFragments
import L4Factoidal.OWL.MappingCheckedProfiles
import L4Factoidal.OWL.ProfileRefinement

namespace L4Factoidal.OWL.JointFamily
open Struct Struct.Imports Struct.DL L4Factoidal.RDF Profiles

inductive Status where
  | certified | excluded | pending
  deriving Repr, DecidableEq

def Status.restrict (s : Status) (ok : Bool) : Status :=
  if ok then s else .excluded

/-- An axiom union alone would lose ontology annotations. -/
structure Reading where
  logical : Ontology
  sources : List Ontology
  family : FamilySyntaxCheck.Report

namespace Reading

def standalone (d : Ontology) : Option Reading :=
  (FamilySyntaxCheck.standalone d).map fun report => ⟨d,[d],report⟩

def resolved {r : Mapping.Resolve.Retrieval} {start : WfIri}
    (out : Mapping.Resolve.Result r start) : Reading :=
  ⟨out.logical,out.keys.map out.docs,out.syntaxReport⟩

variable (x : Reading)

def annotations : JointScope.Needs :=
  (x.sources.flatMap JointAnnotationScope.requirements).eraseDups

def annotationGrammar := x.annotations.all JointFragments.covers

/-- These tests exclude the chosen family only when a required
condition fails. Certification uses JointFragments.Laws. -/
def dl : Status :=
  if !x.family.mandatory || !(JointScope.rejectedXml x.logical).isEmpty then .excluded
  else if JointFragments.check x.logical && x.annotationGrammar then .certified
  else .pending

def restrictions (p : Profile) := p.check x.logical x.sources

def profile (p : Profile) : Status := x.dl.restrict (x.restrictions p)

structure Valid {Id : Type} (F : Family Id) (root : Id) : Prop where
  syntaxReport : x.family.Spec F root
  resolution : F.Resolved root
  cover : x.logical.written.axioms = F.axiomSet root
  docs : ∀ d : Source, (∃ o ∈ x.sources, o.written = d) ↔
      ∃ j, Closure F.edge root j ∧ F.doc j = d

theorem resolved_valid {r : Mapping.Resolve.Retrieval} {start : WfIri}
    (out : Mapping.Resolve.Result r start) : (resolved out).Valid out.family out.root := by
  refine ⟨out.syntaxReport_spec,fun _ path => out.imports_resolved path,out.logical_eq,?_⟩
  intro d
  constructor
  · rintro ⟨o,h,rfl⟩
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp h
    exact ⟨i,(out.keys_iff i).mp mem,rfl⟩
  · rintro ⟨i,path,rfl⟩
    exact ⟨out.docs i,List.mem_map_of_mem ((out.keys_iff i).mpr path),rfl⟩

theorem standalone_valid {d : Ontology} {input : Reading} (hit : standalone d = some input) :
    input.Valid (FamilySyntaxCheck.single d) () := by
  obtain ⟨s,info,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨empty,spec⟩ := FamilySyntaxCheck.standalone_spec info
  refine ⟨spec,?_,?_,?_⟩
  · rintro _ _ _ h
    simp [FamilySyntaxCheck.single,Ontology.written,empty] at h
  · funext a
    exact propext ⟨fun m => ⟨(),.self,m⟩,fun ⟨_,_,m⟩ => m⟩
  · intro doc
    constructor
    · rintro ⟨o,mem,rfl⟩
      cases List.mem_singleton.mp mem
      exact ⟨(),.self,rfl⟩
    · rintro ⟨_,_,rfl⟩
      exact ⟨d,List.mem_singleton_self _,rfl⟩

variable {Id : Type} {F : Family Id} {root : Id} {x : Reading}

theorem Valid.restrictions_iff (h : x.Valid F root) (p : Profile) :
    x.restrictions p = true ↔ p.Restrictions F root :=
  p.check_iff h.cover h.docs

#print axioms resolved_valid
#print axioms standalone_valid
#print axioms Valid.restrictions_iff
end Reading
end L4Factoidal.OWL.JointFamily
