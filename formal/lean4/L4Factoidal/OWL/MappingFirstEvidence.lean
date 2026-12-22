/-
A sufficient check for a Direct Semantics consistency and positive
entailment pair under an explicit reading of Table 5. Both standalone
documents have their own scope. The joint datatype map retains its
external lexical parameters. No DL grammar decision is inferred.
-/
import L4Factoidal.OWL.MappingFirstCheck
import L4Factoidal.OWL.MappingFirstStandalone
import L4Factoidal.OWL.MappingListTypeFailureCheck
import L4Factoidal.OWL.DirectTestInputs
import L4Factoidal.OWL.JointScope
import L4Factoidal.OWL.NumericWitness
import L4Factoidal.OWL.EnumerationOverlapCheck

namespace L4Factoidal.OWL.Mapping.FirstCheck
open L4Factoidal.RDF Struct Struct.Structural Conformance RdfBased.JointDatatypes
open Profiles.Identification

private def confirms (p q : Ontology) : Bool :=
  p.imports.isEmpty && q.imports.isEmpty && JointScope.check p && JointScope.check q &&
  NumericWitness.check p.axioms && EnumerationOverlapCheck.check p.axioms q.axioms

def numericPair (r : FirstReading) (premise conclusion : List Triple) : Bool :=
  eligible premise && eligible conclusion &&
    (read r premise).any fun p => (read r conclusion).any fun q => confirms p q

theorem numericPair_congr (r : FirstReading) {xs ys us vs : List Triple}
    (p : GraphDen.ofList xs = .ofList us) (q : GraphDen.ofList ys = .ofList vs) :
    numericPair r xs ys = numericPair r us vs := by
  have ep : eligible xs = eligible us := by rw [Bool.eq_iff_iff,eligible_iff,eligible_iff,p]
  have eq : eligible ys = eligible vs := by rw [Bool.eq_iff_iff,eligible_iff,eligible_iff,q]
  rw [numericPair,numericPair,ep,eq,read_congr r p,read_congr r q]

def inputs (p q : Ontology) : Purpose → DS.Ontology
  | .conclusion => q.written.axioms
  | _ => p.written.axioms

/-- Keep the resolver and actual fetched graph as explicit premises.
The existence claim includes CP 1–5 with no borrowed declarations. -/
def Standalone (r : FirstReading) (xs : List Triple) (o : Ontology) : Prop :=
  ∀ {Id : Type} (d : RdfInput Id) (root : Id),
    d.fetch d.start = some (.ofList xs) → d.resolve d.start = some root →
    r.Reads d (o.denote axiomId annotationId)

private theorem standalone {r : FirstReading} {xs : List Triple} {o : Ontology}
    (ok : read r xs = some o) (safe : eligible xs = true) : Standalone r xs o := by
  intro Id d root found resolved
  have none := (eligible_iff.mp safe).2
  rw [FirstReading.reads_no_imports r found resolved (fun _ _ mem => none _ mem rfl)]
  have empty : ofDeclarations [] = fun _ _ => False := by
    funext k i
    simp [ofDeclarations]
  rw [← empty]
  exact read_sound ok d.fetch

/-- The conclusion is also consistent, by the premise model and
entailment. The check supplies witnesses, without requiring that every
possible mapping result has the same logical consequences. -/
theorem numericPair_sound {r : FirstReading} {xs ys : List Triple}
    (ok : numericPair r xs ys = true) :
    ∃ p q : Ontology, Standalone r xs p ∧ Standalone r ys q ∧
      p.imports = [] ∧ q.imports = [] ∧
      ∀ opt : Options, StructuralCheck.InScope (JointScope.vocab opt) p ∧
        StructuralCheck.InScope (JointScope.vocab opt) q ∧
        Task.ValidReading (JointScope.vocab opt) .consistency (inputs p q) ∧
        Task.ValidReading (JointScope.vocab opt) .positive (inputs p q) := by
  simp only [numericPair,Bool.and_eq_true] at ok
  obtain ⟨⟨ep,eq⟩,ok⟩ := ok
  cases a : read r xs with
  | none => rw [a] at ok; contradiction
  | some p =>
    cases b : read r ys with
    | none => rw [a,b] at ok; contradiction
    | some q =>
      rw [a,b] at ok
      change confirms p q = true at ok
      simp only [confirms,Bool.and_eq_true,List.isEmpty_iff] at ok
      obtain ⟨⟨⟨⟨⟨pi,qi⟩,sp⟩,sq⟩,sat⟩,ent⟩ := ok
      refine ⟨p,q,standalone a ep,standalone b eq,pi,qi,fun opt =>
        ⟨JointScope.sound opt sp,JointScope.sound opt sq,?_,?_⟩⟩
      · exact NumericWitness.sound _ (numeric opt) sat
      · apply (Task.positive_iff _ _).mpr
        exact ⟨NumericWitness.sound _ (numeric opt) sat,
          EnumerationOverlapCheck.sound _ (numeric opt) ent⟩

/-- A failed search alone cannot establish that the readings differ. -/
theorem excluded {xs : List Triple} (hit : ListTypeFailureCheck.check xs = true)
    (fetch : WfIri → Option GraphDen) (o : StructuralOntology) :
    ¬ FirstReading.Maps .iriOrBlank fetch (.ofList xs) (ofDeclarations []) o :=
  fun yes => ListTypeFailureCheck.sound_empty hit (FirstReading.maps_iriOrBlank.mp yes)

#print axioms numericPair_congr
#print axioms numericPair_sound
#print axioms excluded
end L4Factoidal.OWL.Mapping.FirstCheck
