/-
OWL 2 RDF-Based Semantics Tables 5.11–5.15. Nonempty sequences
are absent. Negative value assertions are unchanged because data
properties retain their extensions. The individual witnesses must
use the new target relation even inside nested assertions.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRoleTables
import L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRoleFeatures
import L4Factoidal.OWL.RdfBased.Model.Expanded.Properties

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRole
open L4Factoidal.RDF RL
variable (k : Mode) {M : Family} (lit : WfLiteral → U M)
local notation "I" => model M lit
local notation "J" => interp k lit

private def rowMask (p : Pred) (x : Point) := (lo p >>> (x.val * width)) % 2^width

private theorem empty_row {p : Pred} {x y : Point} (zero : rowMask p x = 0) :
    ¬ Rel (lo p) x y := by
  have no := congrArg (fun r => r.testBit y.val) zero
  unfold rowMask at no
  rw [Nat.testBit_mod_two_pow,decide_eq_true y.isLt,Bool.true_and,Nat.testBit_shiftRight,
    Nat.zero_testBit] at no
  unfold Rel
  rw [no]
  exact Bool.false_ne_true

/-- Some resources have two assertion links. A complete triple must
include a link generated at a negative assertion node. -/
private theorem complete {z a p b : U M} (src : edge 20 z a) (relation : edge 23 z p)
    (hit : target k z b) :
    ∃ u q w v, z = .neg u q w v := by
  have missing : ∀ x : Point, rowMask 20 x = 0 ∨ rowMask 23 x = 0 ∨
      rowMask 21 x = 0 := by decide +kernel
  apply Classical.byContradiction
  intro ordinary
  have base {r : Pred} (h : Regular r) {y : U M} (e : edge r z y) :
      Rel (lo r) (tag z) (tag y) := by
    apply ((regular h z y).mp e).resolve_right
    cases z <;> first | exact id | exact fun _ => ordinary ⟨_,_,_,_,rfl⟩
  rcases missing (tag z) with s | r | i
  · exact empty_row s (base (by decide) src)
  · exact empty_row r (base (by decide) relation)
  · apply empty_row (y := tag b) i
    cases z <;> first | exact hit | exact (ordinary ⟨_,_,_,_,rfl⟩).elim

private theorem individual_links (z a p b : U M) :
    NegativeIndividual J z a p b ↔ edge 20 z a ∧ edge 23 z p ∧ target k z b :=
  and_congr (prop_edge lit 20 z a) (and_congr (prop_edge lit 23 z p) Iff.rfl)

private theorem typed_property (c : Kind) (incl : below (ext c) (ext 1) = true)
    {x : U M} (h : icext I x (cls c)) : ∃ p, x = property p :=
  (member_ip x).mp (below_at incl (tag x).val ((classOf lit c x).mp h))

private theorem characteristic (c : Kind) (incl : below (ext c) (ext 1) = true)
    (C : (U M → U M → Prop) → Prop)
    (law : ∀ p, member c (property (M := M) p) ↔ C (extension k (property p))) (z : U M) :
    icext I z (cls c) ↔ icext I z ((I).iIri RDFS.rdfProperty) ∧ C (extension k z) := by
  rw [ip]
  constructor
  · intro hz
    obtain ⟨p,rfl⟩ := typed_property lit c incl hz
    refine ⟨⟨p,rfl⟩,?_⟩
    exact (law p).mp ((classOf lit c _).mp hz)
  · rintro ⟨⟨p,rfl⟩,test⟩
    exact (classOf lit c _).mpr ((law p).mpr test)

theorem properties : PropertyTables J where
  chain p s ps read := by
    obtain ⟨rfl,rfl⟩ := EmptySequences.only_nil (empty k lit) read
    have old := (Expanded.property_tables lit).chain p nil [] rfl
    simp [PropertyPath] at old ⊢
    have first := (Expanded.property_tables lit).reflexive p
    have second := characteristic k lit 13 (by decide +kernel) (fun e => ∀ x, e x x)
      (fun q => (features k q).reflexive) p
    exact old.trans (first.symm.trans second)
  inverse := pp_pair lit 9 (by decide)
    (fun p q => ∀ x y, extension k p x y ↔ extension k q y x) (inverse k)
  functional := characteristic k lit 9 (by decide +kernel)
    (fun e => ∀ x y z, e x y → e x z → y = z) (fun q => (features k q).functional)
  inverseFunctional := characteristic k lit 10 (by decide +kernel)
    (fun e => ∀ x y z, e x z → e y z → x = y) (fun q => (features k q).inverseFunctional)
  symmetric := characteristic k lit 11 (by decide +kernel)
    (fun e => ∀ x y, e x y → e y x) (fun q => (features k q).symmetric)
  asymmetric := characteristic k lit 12 (by decide +kernel)
    (fun e => ∀ x y, e x y → ¬ e y x) (fun q => (features k q).asymmetric)
  reflexive := characteristic k lit 13 (by decide +kernel)
    (fun e => ∀ x, e x x) (fun q => (features k q).reflexive)
  irreflexive := characteristic k lit 14 (by decide +kernel)
    (fun e => ∀ x, ¬ e x x) (fun q => (features k q).irreflexive)
  transitive := characteristic k lit 15 (by decide +kernel)
    (fun e => ∀ x y z, e x y → e y z → e x z) (fun q => (features k q).transitive)
  hasKey c s ps read := by
    obtain ⟨rfl,rfl⟩ := EmptySequences.only_nil (empty k lit) read
    have old := (Expanded.property_tables lit).hasKey c nil [] rfl
    simp [keyCondition_iff] at old ⊢
    exact old
  negativeIndividual z a p b hit := by
    obtain ⟨s,r,t⟩ := (individual_links k lit z a p b).mp hit
    obtain ⟨u,q,w,v,rfl⟩ := complete k s r t
    rw [at_source] at s
    rw [at_property] at r
    rw [at_target k] at t
    obtain ⟨_,eq,miss⟩ := t
    rw [s,r,eq]
    exact miss
  negativeIndividualWitness a p b hp miss := by
    obtain ⟨q,rfl⟩ := (ip lit p).mp hp
    exact ⟨.neg a q b false,(individual_links k lit ..).mpr
      ⟨(at_source ..).mpr rfl,(at_property ..).mpr rfl,(at_target k ..).mpr ⟨rfl,rfl,miss⟩⟩⟩
  negativeValue z a p b hit := by
    obtain ⟨hp,miss⟩ := (Expanded.property_tables lit).negativeValue z a p b hit
    refine ⟨hp,?_⟩
    change ¬ extension k p a b
    rw [original k (.inl ((classOf lit 6 _).mp hp))]
    exact miss
  negativeValueWitness a p b hp hv miss := by
    change ¬ extension k p a b at miss
    rw [original k (.inl ((classOf lit 6 _).mp hp))] at miss
    exact (Expanded.property_tables lit).negativeValueWitness a p b hp hv miss

#print axioms properties
end L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRole
