/-
Finite sufficient test for a stranded triple in an OWL 2 graph with a
single header and no imports. False is inconclusive. The equivalence
with the set condition makes the test independent of presentation.
-/
import L4Factoidal.OWL.MappingSimpleBody
import L4Factoidal.OWL.MappingHeaderCheck
import L4Factoidal.OWL.MappingDeclarationCheck

namespace L4Factoidal.OWL.Mapping.SimpleBodyCheck
open L4Factoidal.RDF Struct SimpleBody

private instance (t : Triple) : Decidable (Plain t) := by
  rcases t with ⟨s,p,o⟩
  cases s <;> unfold Plain <;> dsimp <;> infer_instance

private instance (a : Assignments) (t : Triple) : Decidable (Orphan a t) := by
  rcases t with ⟨s,p,o⟩
  cases s <;> cases o <;> unfold Orphan <;> dsimp <;> infer_instance

private def inspect (xs : List Triple) : Bool :=
  (xs.all fun t => decide (Plain t) && !allDecl xs [] .annotationProperty t.p) &&
    xs.any fun t => decide (Orphan (initialMaps xs []) t)

private def Stuck (g : GraphDen) : Prop :=
  let ds := AllDecl g (ofDeclarations [])
  Simple g ds ∧ ∃ t ∈ g, Orphan (initial ds) t

private theorem inspect_iff (xs : List Triple) :
    inspect xs = true ↔ Stuck (.ofList xs) := by
  simp only [inspect, Stuck, initialMaps_eq, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    GraphDen.mem_ofList, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, allDecl_iff, decide_eq_true_eq]
  apply and_congr_left'
  exact ⟨fun h => ⟨fun t m => (h t m).1,fun t m => (h t m).2⟩,
    fun h t m => ⟨h.plain t m, h.noAP t m⟩⟩

def check (xs : List Triple) : Bool :=
  (xs.all fun t => t.p != owlImports) &&
  (extractHeader xs).any fun r => inspect (declarationResidualList r.rest)

theorem check_iff (xs : List Triple) :
    check xs = true ↔ (∀ t ∈ GraphDen.ofList xs, t.p ≠ owlImports) ∧
      Failure (.ofList xs) (ofDeclarations []) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, GraphDen.mem_ofList]
  apply and_congr_right'
  constructor
  · cases eq : extractHeader xs with
    | none => intro h; contradiction
    | some r =>
      intro ok
      refine ⟨r.header, (extractHeader_iff ..).mp ⟨r,eq,rfl⟩, ?_⟩
      have ok' := (inspect_iff (declarationResidualList r.rest)).mp ok
      rw [declarationResidualList_eq, residual_eq eq] at ok'
      exact ok'
  · rintro ⟨h,unique,bad⟩
    obtain ⟨r,eq,rfl⟩ := (extractHeader_iff ..).mpr unique
    rw [eq]
    apply (inspect_iff (declarationResidualList r.rest)).mpr
    rw [declarationResidualList_eq, residual_eq eq]
    exact bad

theorem check_congr {xs ys : List Triple} (eq : GraphDen.ofList xs = .ofList ys) :
    check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  rw [check_iff,check_iff,eq]

theorem sound {xs : List Triple} {fetch : WfIri → Option GraphDen} {o : StructuralOntology}
    (ok : check xs = true) : ¬ Maps fetch (GraphDen.ofList xs) (ofDeclarations []) o := by
  obtain ⟨none,bad⟩ := (check_iff xs).mp ok
  rw [Maps.no_imports (fun x i mem => none ⟨x,owlImports,.iri i⟩ mem rfl)]
  exact bad.no_parses

#print axioms check_congr
#print axioms sound
end L4Factoidal.OWL.Mapping.SimpleBodyCheck
