/-
Executable OWL 2 Structural Specification §5.8 checks, given a finite
enumeration of occurrences in an axiom closure. The hypotheses on this
enumeration are set equalities, independent of traversal order.
-/
import L4Factoidal.OWL.TypingExtension
import L4Factoidal.OWL.Structure

namespace L4Factoidal.OWL.TypingCheck
open Struct Struct.Structural Struct.DL L4Factoidal.RDF

abbrev Entry := EntityKind × WfIri

/-- Three independent yes/no questions. Only the first two are
mandatory in §5.8.1. §5.8.2 does not require disjointness. -/
structure Result where
  covered : Bool
  compatible : Bool
  consistent : Bool
  deriving DecidableEq, Repr, BEq

def Result.typed (r : Result) : Bool := r.covered && r.compatible

def Result.Spec (r : Result) (ax : AxiomId → Prop) : Prop :=
  (r.covered = true ↔ Covered ax) ∧
  (r.compatible = true ↔ CompatibleUses ax) ∧
  (r.consistent = true ↔ ConsistentDeclarations ax)

variable {r s : Result} {ax : AxiomId → Prop}

theorem Result.Spec.typed (ok : r.Spec ax) : r.typed = true ↔ Typing ax := by
  rw [Result.typed,Bool.and_eq_true,ok.1,ok.2.1,typing_iff]

theorem Result.Spec.extension (ok : r.Spec ax) :
    r.compatible = true ↔ ∃ bx, (∀ a, ax a → bx a) ∧ Typing bx :=
  ok.2.1.trans compatible_iff_extension

theorem Result.Spec.unique (x : r.Spec ax) (y : s.Spec ax) : r = s := by
  have a := Bool.eq_iff_iff.mpr (x.1.trans y.1.symm)
  have b := Bool.eq_iff_iff.mpr (x.2.1.trans y.2.1.symm)
  have c := Bool.eq_iff_iff.mpr (x.2.2.trans y.2.2.symm)
  cases r
  cases s
  congr

private def declaration : Axiom → Option Entry
  | .declaration _ k i => some (k,i)
  | _ => none

private theorem declaration_iff (a : Axiom) (k : EntityKind) (i : WfIri) :
    declaration a = some (k,i) ↔ ∃ anns, axiomId a = .declaration anns k i := by
  cases a <;> simp [declaration,axiomId]

private def declared (ds : List Entry) (x : Entry) :=
  decide (x ∈ ds) || decide (Builtin x.1 x.2)

private theorem declared_iff (o : Ontology) (k : EntityKind) (i : WfIri) :
    declared (o.axioms.filterMap declaration) (k,i) = true ↔
      Declared (ontologyId o.written).axioms k i := by
  simp only [declared,Bool.or_eq_true,decide_eq_true_eq,List.mem_filterMap,declaration_iff,Declared]
  rw [or_comm]
  apply or_congr_right
  constructor
  · rintro ⟨a,h,anns,eq⟩
    exact ⟨anns,a,h,eq⟩
  · rintro ⟨anns,a,h,eq⟩
    exact ⟨a,h,anns,eq⟩

private instance (k : EntityKind) : Decidable (PropertyKind k) := by
  cases k <;> simp only [PropertyKind] <;> infer_instance

private instance (k l : EntityKind) : Decidable (CompatibleKinds k l) := by
  unfold CompatibleKinds
  infer_instance

private def kinds : List EntityKind :=
  [.cls,.datatype,.objectProperty,.dataProperty,.annotationProperty,.namedIndividual]

private theorem kinds_all (k : EntityKind) : k ∈ kinds := by
  cases k <;> decide

private def agrees (xs : List Entry) (x : Entry) : Bool :=
  xs.all (fun y => decide (x.2 = y.2 → CompatibleKinds x.1 y.1)) &&
  kinds.all (fun l => decide (Builtin l x.2 → CompatibleKinds x.1 l))

def Enumerates (xs : List Entry) (ax : AxiomId → Prop) : Prop :=
  ∀ k i, (k,i) ∈ xs ↔ Occurs ax k i

private theorem agrees_iff {xs : List Entry} (all : Enumerates xs ax) (k : EntityKind) (i : WfIri) :
    agrees xs (k,i) = true ↔ ∀ l, Occurs ax l i ∨ Builtin l i → CompatibleKinds k l := by
  simp only [agrees,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨used,built⟩ l (h|h)
    · exact used (l,i) ((all l i).mpr h) rfl
    · exact built l (kinds_all l) h
  · intro h
    refine ⟨?_,fun l _ b => h l (.inr b)⟩
    rintro ⟨l,j⟩ mem eq
    change i = j at eq
    subst j
    exact h l (.inl ((all l i).mp mem))

def review (o : Ontology) (xs : List Entry) : Result :=
  let ds := o.axioms.filterMap declaration
  ⟨xs.all (fun x => decide (x.1 ≠ .namedIndividual → declared ds x = true)),
   xs.all (agrees xs), xs.all (declared ds)⟩

theorem review_spec (o : Ontology) {xs : List Entry}
    (all : Enumerates xs (ontologyId o.written).axioms) :
    (review o xs).Spec (ontologyId o.written).axioms := by
  simp only [Result.Spec,review,List.all_eq_true,decide_eq_true_eq]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact fun h k i hk occ => (declared_iff o k i).mp (h (k,i) ((all k i).mpr occ) hk)
  · rintro h ⟨k,i⟩ mem hk
    exact (declared_iff o k i).mpr (h k i hk ((all k i).mp mem))
  · exact fun h k i occ => (agrees_iff all k i).mp (h (k,i) ((all k i).mpr occ))
  · rintro h ⟨k,i⟩ mem
    exact (agrees_iff all k i).mpr (h k i ((all k i).mp mem))
  · exact fun h k i occ => (declared_iff o k i).mp (h (k,i) ((all k i).mpr occ))
  · rintro h ⟨k,i⟩ mem
    exact (declared_iff o k i).mpr (h k i ((all k i).mp mem))

#print axioms Result.Spec.typed
#print axioms Result.Spec.extension
#print axioms Result.Spec.unique
#print axioms review_spec
end L4Factoidal.OWL.TypingCheck
