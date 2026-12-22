/-
Partial standalone reader for the two interpretations of OWL 2 Mapping
Table 5. An unsupported input gives no negative evidence. In particular
the early-removal guard is a restriction of this implementation alone.
-/
import L4Factoidal.OWL.MappingFirstEquivalence
import L4Factoidal.OWL.MappingChecked
import L4Factoidal.OWL.RedundantListTypesCheck

namespace L4Factoidal.OWL.Mapping.FirstCheck
open L4Factoidal.RDF Struct Struct.Structural

private def declaration : Triple := ⟨.iri rdfType,rdfType,.iri owlOntologyProperty⟩

def eligible (xs : List Triple) : Bool :=
  !xs.contains declaration && xs.all (·.p != owlImports)

theorem eligible_iff {xs : List Triple} :
    eligible xs = true ↔ declaration ∉ GraphDen.ofList xs ∧
      ∀ t ∈ GraphDen.ofList xs, t.p ≠ owlImports := by
  simp [eligible,List.all_eq_true]

def read (r : FirstReading) (xs : List Triple) : Option Ontology :=
  match r with
  | .iriOrBlank => Checked.read xs
  | .anyObject => if eligible xs then Checked.read (RedundantListTypesCheck.clean xs) else none

theorem read_congr (r : FirstReading) {xs ys : List Triple}
    (same : GraphDen.ofList xs = .ofList ys) : read r xs = read r ys := by
  have eq : eligible xs = eligible ys := by
    rw [Bool.eq_iff_iff, eligible_iff, eligible_iff, same]
  cases r with
  | iriOrBlank => exact Checked.read_congr same
  | anyObject =>
    simp only [read,eq,Checked.read_congr (RedundantListTypesCheck.clean_congr same)]

/-- Successful execution supplies a reading of the original graph.
The filtered sequence is internal to the finite algorithm. -/
theorem read_sound {r : FirstReading} {xs : List Triple} {o : Ontology}
    (ok : read r xs = some o) (fetch : WfIri → Option GraphDen) :
    r.Maps fetch (.ofList xs) (ofDeclarations []) (o.denote axiomId annotationId) := by
  cases r with
  | iriOrBlank => exact FirstReading.maps_iriOrBlank.mpr (Checked.read_sound ok fetch)
  | anyObject =>
    simp only [read] at ok
    split at ok
    · rename_i yes
      obtain ⟨safe,all⟩ := eligible_iff.mp yes
      rw [FirstReading.maps_anyObject safe (fun _ _ mem => all _ mem rfl),
        ← RedundantListTypesCheck.clean_den]
      exact Checked.read_sound ok fetch
    · contradiction

/-- Fast sufficient test for equal readings on an unexpanded graph. -/
def fixed (xs : List Triple) : Bool := RedundantListTypesCheck.clean xs == xs

theorem fixed_iff (xs : List Triple) :
    fixed xs = true ↔ RedundantListTypes.clean (.ofList xs) = .ofList xs := by
  rw [fixed,beq_iff_eq,← RedundantListTypesCheck.clean_den]
  constructor
  · exact congrArg GraphDen.ofList
  · intro eq
    apply List.filter_eq_self.mpr
    intro t mem
    have hit : t ∈ GraphDen.ofList (RedundantListTypesCheck.clean xs) := eq.symm ▸
      (show t ∈ GraphDen.ofList xs from mem)
    exact (List.mem_filter.mp hit).2

#print axioms eligible_iff
#print axioms read_congr
#print axioms read_sound
#print axioms fixed_iff
end L4Factoidal.OWL.Mapping.FirstCheck
