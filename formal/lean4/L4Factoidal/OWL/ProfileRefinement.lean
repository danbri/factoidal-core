/-
Finite checking of the OWL 2 profile restrictions, §§2–4 and 6.
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/

The input documents are already parsed and standardised apart. An
exact enumeration of the resolved import closure justifies the check.
The EL property-chain condition runs on the union of axioms. Ontology
annotations are checked on the individual sources, including sources
with no axioms. Full profile membership also requires a DL witness.
-/
import L4Factoidal.OWL.ProfileConditions
import L4Factoidal.OWL.ProfileELRangeRefinement
import L4Factoidal.OWL.ProfileQLRefinement
import L4Factoidal.OWL.ProfileAnnotationCheck

namespace L4Factoidal.OWL.Profiles.Profile
open Struct Struct.Imports

/-- The profile grammar and any additional axiom-closure condition. -/
def checkFragment : Profile → Ontology → Bool
  | .el => inEL
  | .ql => inQL
  | .rl => inRL

def checkAnnotations : Profile → Ontology → Bool
  | .el => elAnnotations
  | .ql => qlAnnotations
  | .rl => rlAnnotations

def check (p : Profile) (closure : Ontology) (sources : List Ontology) : Bool :=
  p.checkFragment closure && sources.all p.checkAnnotations

variable (p : Profile)

theorem checkFragment_iff (o : Ontology) :
    p.checkFragment o = true ↔ p.fragment o.written.axioms := by
  cases p with
  | el => exact inEL_iff o
  | ql => exact (inQL_iff o).trans (and_iff_left trivial).symm
  | rl => exact (inRL_iff o).trans (and_iff_left trivial).symm

theorem checkAnnotations_iff (o : Ontology) :
    p.checkAnnotations o = true ↔ p.annotations o.written := by
  cases p with
  | el => exact elAnnotations_iff o
  | ql => exact qlAnnotations_iff o
  | rl => exact rlAnnotations_iff o

variable {Id V : Type} {F : DL.Family Id} {root : Id} {standard : DS.DatatypeMap V}
    {closure o : Ontology} {sources : List Ontology}

/-- Exact coverage uses equality of sets. Repeated sources and
different traversal orders therefore impose the same restrictions. -/
theorem check_iff (cover : closure.written.axioms = F.axiomSet root)
    (docs : ∀ d : DL.Source, (∃ o ∈ sources, o.written = d) ↔
      ∃ j, Closure F.edge root j ∧ F.doc j = d) :
    p.check closure sources = true ↔ p.Restrictions F root := by
  simp only [check, Bool.and_eq_true, checkFragment_iff, List.all_eq_true,
    checkAnnotations_iff, cover, fragment]
  constructor
  · rintro ⟨⟨grammar, extra⟩, anns⟩
    refine ⟨grammar, ?_, extra⟩
    intro j path
    obtain ⟨source, mem, same⟩ := (docs _).mpr ⟨j, path, rfl⟩
    rw [← same]
    exact anns source mem
  · intro h
    refine ⟨⟨h.grammar, h.extra⟩, ?_⟩
    intro source mem
    obtain ⟨j, path, same⟩ := (docs _).mp ⟨source, mem, rfl⟩
    rw [← same]
    exact h.annotations j path

/-- The separate DL premise includes resolution of import IRIs and
the typing and global conditions of the Structural Specification. -/
theorem check_iff_conditions (cover : closure.written.axioms = F.axiomSet root)
    (docs : ∀ d : DL.Source, (∃ o ∈ sources, o.written = d) ↔
      ∃ j, Closure F.edge root j ∧ F.doc j = d)
    (dl : F.Conditions standard root) :
    p.check closure sources = true ↔ p.Conditions F standard root := by
  rw [p.check_iff cover docs]
  exact ⟨fun h => ⟨dl, h⟩, fun h => h.profile⟩

/-- A finite presentation of just the axioms. The original documents
are still available to the annotation check. -/
def axiomUnion (sources : List Ontology) : Ontology :=
  { axioms := sources.flatMap Ontology.axioms }

theorem axiomUnion_cover
    (docs : ∀ d : DL.Source, (∃ o ∈ sources, o.written = d) ↔
      ∃ j, Closure F.edge root j ∧ F.doc j = d) :
    (axiomUnion sources).written.axioms = F.axiomSet root := by
  funext a
  apply propext
  change a ∈ sources.flatMap Ontology.axioms ↔ _
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨source, mem, ha⟩
    obtain ⟨j, path, same⟩ := (docs _).mp ⟨source, mem, rfl⟩
    refine ⟨j, path, ?_⟩
    change (F.doc j).axioms a
    rw [same]
    exact ha
  · rintro ⟨j, path, ha⟩
    obtain ⟨source, mem, same⟩ := (docs _).mpr ⟨j, path, rfl⟩
    rw [← same] at ha
    exact ⟨source, mem, ha⟩

/-- With the union formed from the same sources, only coverage of
the documents needs a separate proof. -/
theorem check_union_iff
    (docs : ∀ d : DL.Source, (∃ o ∈ sources, o.written = d) ↔
      ∃ j, Closure F.edge root j ∧ F.doc j = d) :
    p.check (axiomUnion sources) sources = true ↔ p.Restrictions F root :=
  p.check_iff (axiomUnion_cover docs) docs

private theorem singleton_docs (doc : F.doc root = o.written) (noImports : o.imports = []) :
    ∀ d : DL.Source, (∃ source ∈ [o], source.written = d) ↔
      ∃ j, Closure F.edge root j ∧ F.doc j = d := by
  have only (j : Id) (path : Closure F.edge root j) : j = root := by
    induction path with
    | self => rfl
    | step _ edge ih =>
      obtain ⟨i, imported, _⟩ := edge
      rw [ih, doc] at imported
      simp [Ontology.written, noImports] at imported
  intro d
  constructor
  · rintro ⟨source, mem, rfl⟩
    cases List.mem_singleton.mp mem
    exact ⟨root, .self, doc⟩
  · rintro ⟨j, path, rfl⟩
    exact ⟨o, List.mem_singleton_self _, by rw [only j path, doc]⟩

/-- With no imports, the written ontology itself supplies both
the axiom closure and the only source. -/
theorem check_singleton_iff (doc : F.doc root = o.written) (noImports : o.imports = []) :
    p.check o [o] = true ↔ p.Restrictions F root := by
  have docs := singleton_docs doc noImports
  have cover : o.written.axioms = F.axiomSet root := by
    rw [← axiomUnion_cover docs]
    simp [axiomUnion, Ontology.written]
  exact p.check_iff cover docs

theorem check_singleton_iff_conditions (doc : F.doc root = o.written)
    (noImports : o.imports = []) (dl : F.Conditions standard root) :
    p.check o [o] = true ↔ p.Conditions F standard root := by
  rw [p.check_singleton_iff doc noImports]
  exact ⟨fun h => ⟨dl, h⟩, fun h => h.profile⟩

#print axioms checkFragment_iff
#print axioms checkAnnotations_iff
#print axioms check_iff
#print axioms check_iff_conditions
#print axioms axiomUnion_cover
#print axioms check_union_iff
#print axioms check_singleton_iff
#print axioms check_singleton_iff_conditions

end L4Factoidal.OWL.Profiles.Profile
