/-
OWL 2 RDF-Based Semantics, Tables 5.11–5.15. Both target predicates
are defined recursively using the new extension of the property
being denied. This includes negative assertions about the maximum
predicates themselves.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumTables
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumFeatures
import L4Factoidal.OWL.RdfBased.Model.Expanded.Properties

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole
open L4Factoidal.RDF RL
variable {M : Family} (n : Numbers M) (lit : WfLiteral → U M)
local notation "I" => model M lit
local notation "J" => interp n lit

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
    (d : Bool) (hit : target n d z b) :
    ∃ u q w v, z = .neg u q w v := by
  have missing : ∀ x : Point, rowMask 20 x = 0 ∨ rowMask 23 x = 0 ∨
      (rowMask 21 x = 0 ∧ rowMask 22 x = 0) := by decide +kernel
  apply Classical.byContradiction
  intro ordinary
  have base {r : Pred} (h : Regular r) {y : U M} (e : edge r z y) :
      Rel (lo r) (tag z) (tag y) := by
    apply ((regular h z y).mp e).resolve_right
    cases z <;> first | exact id | exact fun _ => ordinary ⟨_,_,_,_,rfl⟩
  rcases missing (tag z) with s | r | ⟨i,j⟩
  · exact empty_row s (base (by decide) src)
  · exact empty_row r (base (by decide) relation)
  · have e : Rel (lo (if d then 22 else 21)) (tag z) (tag b) := by
      cases z <;> first | exact hit | exact (ordinary ⟨_,_,_,_,rfl⟩).elim
    cases d
    · exact empty_row i e
    · exact empty_row j e

private theorem individual_links (z a p b : U M) :
    NegativeIndividual J z a p b ↔ edge 20 z a ∧ edge 23 z p ∧ target n false z b :=
  and_congr (prop_edge lit 20 z a) (and_congr (prop_edge lit 23 z p) Iff.rfl)

private theorem value_links (z a p b : U M) :
    NegativeValue J z a p b ↔ edge 20 z a ∧ edge 23 z p ∧ target n true z b :=
  and_congr (prop_edge lit 20 z a) (and_congr (prop_edge lit 23 z p) Iff.rfl)

private theorem typed_property (c : Kind) (incl : below (ext c) (ext 1) = true)
    {x : U M} (h : icext I x (cls c)) : ∃ p, x = property p :=
  (member_ip x).mp (below_at incl (tag x).val ((classOf lit c x).mp h))

private theorem characteristic (c : Kind) (incl : below (ext c) (ext 1) = true)
    (C : (U M → U M → Prop) → Prop)
    (law : ∀ p, member c (property (M := M) p) ↔ C (extension n (property p))) (z : U M) :
    icext I z (cls c) ↔ icext I z ((I).iIri RDFS.rdfProperty) ∧ C (extension n z) := by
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
    obtain ⟨rfl,rfl⟩ := EmptySequences.only_nil (empty n lit) read
    have old := (Expanded.property_tables lit).chain p nil [] rfl
    simp [PropertyPath] at old ⊢
    have first := (Expanded.property_tables lit).reflexive p
    have second := characteristic n lit 13 (by decide +kernel) (fun e => ∀ x, e x x)
      (fun q => (features n q).reflexive) p
    exact old.trans (first.symm.trans second)
  inverse := pp_pair lit 9 (by decide)
    (fun p q => ∀ x y, extension n p x y ↔ extension n q y x) (inverse n)
  functional := characteristic n lit 9 (by decide +kernel)
    (fun e => ∀ x y z, e x y → e x z → y = z) (fun q => (features n q).functional)
  inverseFunctional := characteristic n lit 10 (by decide +kernel)
    (fun e => ∀ x y z, e x z → e y z → x = y) (fun q => (features n q).inverseFunctional)
  symmetric := characteristic n lit 11 (by decide +kernel)
    (fun e => ∀ x y, e x y → e y x) (fun q => (features n q).symmetric)
  asymmetric := characteristic n lit 12 (by decide +kernel)
    (fun e => ∀ x y, e x y → ¬ e y x) (fun q => (features n q).asymmetric)
  reflexive := characteristic n lit 13 (by decide +kernel)
    (fun e => ∀ x, e x x) (fun q => (features n q).reflexive)
  irreflexive := characteristic n lit 14 (by decide +kernel)
    (fun e => ∀ x, ¬ e x x) (fun q => (features n q).irreflexive)
  transitive := characteristic n lit 15 (by decide +kernel)
    (fun e => ∀ x y z, e x y → e y z → e x z) (fun q => (features n q).transitive)
  hasKey c s ps read := by
    obtain ⟨rfl,rfl⟩ := EmptySequences.only_nil (empty n lit) read
    have old := (Expanded.property_tables lit).hasKey c nil [] rfl
    simp [keyCondition_iff] at old ⊢
    exact old
  negativeIndividual z a p b hit := by
    obtain ⟨s,r,t⟩ := (individual_links n lit z a p b).mp hit
    obtain ⟨u,q,w,v,rfl⟩ := complete n s r false t
    rw [at_source] at s
    rw [at_property] at r
    rw [at_target] at t
    obtain ⟨_,eq,_,miss⟩ := t
    rw [s,r,eq]
    exact miss
  negativeIndividualWitness a p b hp miss := by
    obtain ⟨q,rfl⟩ := (ip lit p).mp hp
    exact ⟨.neg a q b false,(individual_links n lit ..).mpr
      ⟨(at_source ..).mpr rfl,(at_property ..).mpr rfl,(at_target n ..).mpr ⟨rfl,rfl,by nofun,miss⟩⟩⟩
  negativeValue z a p b hit := by
    obtain ⟨s,r,t⟩ := (value_links n lit z a p b).mp hit
    obtain ⟨u,q,w,v,rfl⟩ := complete n s r true t
    rw [at_source] at s
    rw [at_property] at r
    rw [at_target] at t
    obtain ⟨_,eq,conditions,miss⟩ := t
    rw [s,r,eq]
    exact ⟨(classOf lit 6 _).mpr (conditions rfl).1,miss⟩
  negativeValueWitness a p b hp hv miss := by
    obtain ⟨q,rfl⟩ := typed_property lit 6 (by decide +kernel) hp
    exact ⟨.neg a q b true,(value_links n lit ..).mpr
      ⟨(at_source ..).mpr rfl,(at_property ..).mpr rfl,(at_target n ..).mpr
        ⟨rfl,rfl,fun _ => ⟨(classOf lit 6 _).mp hp,(classOf lit 2 _).mp hv⟩,miss⟩⟩⟩

#print axioms properties
end L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole
