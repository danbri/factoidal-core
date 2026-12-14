/-
OWL 2 Structural Specification §3.6, Direct Semantics §§2.3.7–2.4,
and Profiles §§2–4, second edition. Connect a populated RDF document
family to a family of written structural objects. The latter supplies
the proof that anonymous individuals are standardised apart.
No grammar, profile or logical consequence follows from mapping alone.
-/
import L4Factoidal.OWL.MappingFamily
import L4Factoidal.OWL.ProfileConditions

namespace L4Factoidal.OWL.Mapping.Index
open L4Factoidal.RDF Struct Struct.Structural Struct.Imports

variable {Id V : Type}

/-- Compare only structural identities. Written trees can differ in
the order of unordered operands, annotations or axioms. -/
def project (s : DL.Source) : StructuralOntology :=
  ⟨s.iri,s.versionIri,s.imports,image annotationId s.annotations,image axiomId s.axioms⟩

/-- Match the declarations, headers and axiom sets of the two families
on the actual import closure. No equality is required off that closure. -/
structure Linked (F : Index Id) (fetch : WfIri → Option GraphDen) (start : WfIri) (root : Id)
    (doc : Id → StructuralOntology) (S : DL.Family Id) : Prop where
  mapping : F.Populated fetch start root doc
  written : ∀ o, Closure F.edge root o → project (S.doc o) = doc o
  resolves : ∀ o, Closure F.edge root o → ∀ i, (F.header o).imports i → S.resolve i = F.resolve i

/-- Structural axiom identities collected over the mapped documents. -/
def axioms (F : Index Id) (doc : Id → StructuralOntology) (root : Id) : Axioms.Result :=
  fun a => ∃ o, Closure F.edge root o ∧ (doc o).axioms a

namespace Linked
variable {F : Index Id} {fetch : WfIri → Option GraphDen} {start : WfIri}
  {root o p : Id} {doc : Id → StructuralOntology} {S : DL.Family Id}
  (h : F.Linked fetch start root doc S)
include h

theorem header (path : Closure F.edge root o) : (S.doc o).imports = (F.header o).imports :=
  (congrArg OntologyDen.imports (h.written _ path)).trans (h.mapping.header path).2.2

theorem direct (path : Closure F.edge root o) : S.edge o p ↔ F.edge o p := by
  unfold DL.Family.edge Directly edge
  rw [h.header path]
  exact exists_congr fun i => and_congr_right fun used =>
    iff_of_eq (congrArg (· = some p) (h.resolves _ path _ used))

theorem closure : Closure S.edge root p ↔ Closure F.edge root p := by
  constructor
  · intro path
    induction path with
    | self => exact .self
    | step _ e ih => exact .step ih ((h.direct ih).mp e)
  · intro path
    induction path with
    | self => exact .self
    | step pre e ih => exact .step ih ((h.direct pre).mpr e)

theorem identities : S.identities root = F.axioms doc root := by
  funext a
  apply propext
  constructor
  · rintro ⟨b,⟨o,path,hb⟩,eq⟩
    have seen := h.closure.mp path
    refine ⟨o,seen,?_⟩
    rw [← h.written o seen]
    exact ⟨b,hb,eq⟩
  · rintro ⟨o,path,ha⟩
    rw [← h.written o path] at ha
    obtain ⟨b,hb,eq⟩ := ha
    exact ⟨b,⟨o,h.closure.mpr path,hb⟩,eq⟩

/-- A single interpretation must satisfy the whole mapped family. An
independent model for each graph would be insufficient. -/
theorem model_iff {D : DS.DatatypeMap V} {v : DS.Vocabulary D} {Obj Data : Type}
    (I : DS.Interpretation v Obj Data)
    (scope : ∀ a, S.axiomSet root a → DS.Scope.axiom v a) :
    I.modelIds (F.axioms doc root) ↔ I.ModelsImports S.edge root (fun i => (S.doc i).axioms) := by
  rw [← h.identities]
  exact S.model_iff root I scope

/-- Resolution for all imports follows from the mapping of the family.
The separate source and axiom-closure obligations still apply, including
at imported sources and within cycles. -/
theorem dl_iff (standard : DS.DatatypeMap V) :
    S.Conditions standard root ↔ standard.names = DL.StandardDatatype ∧
      ∀ o, Closure F.edge root o →
        DL.SourceConditions standard (S.doc o) ∧ DL.ClosureConditions (S.identities o) := by
  constructor
  · intro valid
    refine ⟨valid.names,fun o path => ?_⟩
    have ok := valid.sources _ (h.closure.mpr path)
    exact ⟨ok.source,ok.closure⟩
  · rintro ⟨names,all⟩
    refine ⟨names,fun o reach => ?_⟩
    have path := h.closure.mp reach
    refine ⟨?_,(all o path).1,(all o path).2⟩
    intro i used
    rw [h.header path] at used
    obtain ⟨p,res,_⟩ := h.mapping.resolved i (.inr ⟨_,path,used⟩)
    exact ⟨p,(h.resolves _ path i used).trans res⟩

/-- Local grammar and annotation conditions apply at each source.
The EL range condition is tested on the root's entire axiom closure. -/
theorem profile_iff (standard : DS.DatatypeMap V) (profile : Profiles.Profile) :
    profile.Conditions S standard root ↔ S.Conditions standard root ∧
      (∀ o, Closure F.edge root o →
        profile.grammar (S.doc o).axioms ∧ profile.annotations (S.doc o)) ∧
      profile.global (S.axiomSet root) := by
  constructor
  · intro ok
    refine ⟨ok.dl,fun o path => ?_,ok.profile.extra⟩
    have reach := h.closure.mpr path
    exact ⟨(profile.grammar_iff S root).mp ok.profile.grammar _ reach,ok.profile.annotations _ reach⟩
  · rintro ⟨dl,localOk,extra⟩
    exact ⟨dl,(profile.grammar_iff S root).mpr (fun o path => (localOk o (h.closure.mp path)).1),
      fun o path => (localOk o (h.closure.mp path)).2,extra⟩

#print axioms identities
#print axioms model_iff
#print axioms dl_iff
#print axioms profile_iff

end Linked
end L4Factoidal.OWL.Mapping.Index
