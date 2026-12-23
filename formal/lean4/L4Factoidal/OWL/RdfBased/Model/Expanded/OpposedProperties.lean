/-
OWL 2 RDF-Based Semantics (2012), §5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Tables 5.11–5.15. Both target predicates take account of the
changed relations, including every nested negative assertion.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedFeatures
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedClassKeys
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedClassRelations

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
variable {M : Family} (n : Numbers M)

open L4Factoidal.RDF RL
variable (lit : WfLiteral → U M)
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

private def active (k : Kind) (x : U M) := if k = 10 then contains k x else member k x

private theorem classified (k : Kind) (x : U M) : classify x (cls k) ↔ active k x := by
  rw [classOf,active]
  split
  · rfl
  · have ne : ∀ i : Kind, i ≠ 10 → cc i ≠ 35 := by decide
    exact and_iff_left (fun e => ne k (by assumption) e.2)

private theorem typed_property (c : Kind) (incl : below (ext c) (ext 1) = true)
    {x : U M} (h : classify x (cls c)) : ∃ p, x = property p :=
  (member_ip x).mp (below_at incl (tag x).val ((type_cls c x).mp h.1))

private theorem characteristic (c : Kind) (incl : below (ext c) (ext 1) = true)
    (C : (U M → U M → Prop) → Prop)
    (law : ∀ p, active c (property (M := M) p) ↔ C (extension n (property p))) (z : U M) :
    icext J z (cls c) ↔ icext J z ((J).iIri RDFS.rdfProperty) ∧ C (extension n z) := by
  change classify z (cls c) ↔ classify z (cls 1) ∧ _
  rw [isProperty,member_ip]
  constructor
  · intro hz
    obtain ⟨p,rfl⟩ := typed_property c incl hz
    exact ⟨⟨p,rfl⟩,(law p).mp ((classified c _).mp hz)⟩
  · rintro ⟨⟨p,rfl⟩,test⟩
    exact (classified c _).mpr ((law p).mpr test)

/-- Soundness.
Says: all property tables are satisfied, including the existential
witnesses for absent pairs of the modified predicates.
Does not say: absent triples of a graph entail negative assertions. -/
theorem properties : PropertyTables J where
  chain := chain n lit (relations n lit) (characteristic n lit 13 (by decide +kernel)
    (fun e => ∀ x, e x x) (fun q => (features n q).reflexive))
  inverse := compareProperties n lit 9 (by decide)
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
  hasKey := hasKey n lit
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
    obtain ⟨q,rfl⟩ := (member_ip p).mp ((isProperty p).mp hp)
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
    exact ⟨(classified 6 _).mpr (conditions rfl).1,miss⟩
  negativeValueWitness a p b hp hv miss := by
    obtain ⟨q,rfl⟩ := typed_property 6 (by decide +kernel) hp
    exact ⟨.neg a q b true,(value_links n lit ..).mpr
      ⟨(at_source ..).mpr rfl,(at_property ..).mpr rfl,(at_target n ..).mpr
        ⟨rfl,rfl,fun _ => ⟨(classified 6 _).mp hp,(classified 2 _).mp hv⟩,miss⟩⟩⟩

#print axioms properties

end L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
