/-
OWL 2 RDF-Based Semantics (2012), Tables 5.11–5.15.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The model has exactly the empty sequence, at rdf:nil. Chain and key
conditions therefore depend on reflexivity and on having at most one
class member. A negative assertion can refer to other negative
assertions at arbitrary depth.
-/
import L4Factoidal.OWL.RdfBased.Model.Characteristics
import L4Factoidal.OWL.RdfBased.Model.Interpretation
import L4Factoidal.OWL.RdfBased.Model.TableEdges

namespace L4Factoidal.OWL.RdfBased.Model
open L4Factoidal.RDF RL

/-! ## Table 5.14. Empty keys -/

-- Two different members for each class with at least two members.
-- The default pair also serves the property and universal classes.
private def twoMembers : Nat → Point × Point
  | 0 => (25,26)
  | 2 | 16 | 19 => (46,47)
  | 3 => (27,41)
  | 6 => (14,24)
  | 9 | 10 => (5,9)
  | 11 => (5,6)
  | 12 | 14 | 15 => (1,2)
  | 13 => (11,13)
  | 17 => (49,50)
  | 18 => (52,53)
  | _ => (0,1)

private theorem unique_members (c : Kind) :
    (c = 5 ∨ c = 7 ∨ c = 8) ↔ ∀ x y, member c x → member c y → x = y := by
  constructor
  · intro small x y hx hy
    -- The two singleton classes contain a fixed atom each. The first
    -- alternative has no members, so either bound also holds there.
    let unit (k : Kind) : Fin 46 := if k = 8 then 45 else 24
    have single : ∀ k : Kind, k = 5 ∨ k = 7 ∨ k = 8 → ∀ i : Point, Mem (ext k) i →
        i.val = (unit k).val := by
      unfold Mem unit
      decide +kernel
    have pin (z : Node) (hz : member c z) : z = .fixed (unit c) :=
      point_eq_fixed.mp (Fin.ext (single c small _ hz))
    exact (pin x hx).trans (pin y hy).symm
  · intro unique
    apply Classical.byContradiction
    intro other
    have many : ∀ k : Kind, ¬ (k = 5 ∨ k = 7 ∨ k = 8) →
        Mem (ext k) (twoMembers k.val).1 ∧ Mem (ext k) (twoMembers k.val).2 ∧
        (twoMembers k.val).1 ≠ (twoMembers k.val).2 := by
      unfold Mem
      decide +kernel
    obtain ⟨a,b,ne⟩ := many c other
    exact ne (embed_injective (unique _ _ ((member_embed c _).mpr a) ((member_embed c _).mpr b)))

/-! ## Table 5.15. Recognising complete negative assertions -/

private def rowMask (p : Pred) (x : Point) := (lo p >>> (x.val * 64)) % 2^64

private theorem empty_row {p : Pred} {x y : Point} (zero : rowMask p x = 0) :
    ¬ Rel (lo p) x y := by
  have no := congrArg (fun r => r.testBit y.val) zero
  unfold rowMask at no
  rw [Nat.testBit_mod_two_pow,decide_eq_true y.isLt,Bool.true_and,Nat.testBit_shiftRight,
    Nat.zero_testBit] at no
  unfold Rel
  rw [no]
  exact Bool.false_ne_true

/-- Some embedded nodes have two of the three assertion links. A
complete triple of links can occur only at a generated assertion node. -/
private theorem complete {z a q b : Node} (src : edge 20 z a) (relation : edge 23 z q)
    (target : edge 21 z b ∨ edge 22 z b) :
    ∃ u p w v, z = .neg u p w v := by
  have missing : ∀ x : Point, rowMask 20 x = 0 ∨ rowMask 23 x = 0 ∨
      (rowMask 21 x = 0 ∧ rowMask 22 x = 0) := by decide +kernel
  have fresh : ¬ SimpleNode z := by
    intro h
    have base (p : Pred) (ordinary : 20 ≤ p.val ∧ p.val ≤ 23) (y : Node)
        (e : edge p z y) : Rel (lo p) (point z) (point y) := by
      have ne11 : p ≠ 11 := by intro eq; subst p; revert ordinary; decide
      have ne12 : p ≠ 12 := by intro eq; subst p; revert ordinary; decide
      exact (unextended ne11 ne12 h y).mp e
    rcases missing (point z) with s | r | ⟨i,d⟩
    · exact empty_row s (base 20 (by decide) a src)
    · exact empty_row r (base 23 (by decide) q relation)
    · exact target.elim (fun ht => empty_row i (base 21 (by decide) b ht))
        (fun ht => empty_row d (base 22 (by decide) b ht))
  cases z <;> first | exact (fresh True.intro).elim | exact ⟨_,_,_,_,rfl⟩

private theorem individual_links (z a q b : Node) :
    NegativeIndividual model z a q b ↔ edge 20 z a ∧ edge 23 z q ∧ edge 21 z b := by
  exact and_congr (prop_edge 20 z a) (and_congr (prop_edge 23 z q) (prop_edge 21 z b))

private theorem value_links (z a q b : Node) :
    NegativeValue model z a q b ↔ edge 20 z a ∧ edge 23 z q ∧ edge 22 z b := by
  exact and_congr (prop_edge 20 z a) (and_congr (prop_edge 23 z q) (prop_edge 22 z b))

/-! ## Table 5.13. The seven characteristic classes -/

private theorem typed_property (c : Kind) (incl : below (ext c) (ext 1) = true)
    {x : Node} (h : icext model x (cls c)) : ∃ p, x = prop p :=
  (member_ip x).mp (below_at incl (point x).val ((classOf c x).mp h))

private theorem characteristic (c : Kind) (incl : below (ext c) (ext 1) = true)
    (C : (Node → Node → Prop) → Prop)
    (law : ∀ p, member c (prop p) ↔ C (edge p)) (z : Node) :
    icext model z (cls c) ↔ IP z ∧ C (model.iext z) := by
  have eq (p : Pred) : model.iext (prop p) = edge p :=
    funext fun x => funext fun y => propext (prop_edge p x y)
  constructor
  · intro hz
    obtain ⟨p,rfl⟩ := typed_property c incl hz
    refine ⟨(ip _).mpr ⟨p,rfl⟩,?_⟩
    rw [eq]
    exact (law p).mp ((classOf c _).mp hz)
  · rintro ⟨hp,test⟩
    obtain ⟨p,rfl⟩ := (ip z).mp hp
    rw [eq] at test
    exact (classOf c _).mpr ((law p).mpr test)

/-! ## Tables 5.11 and 5.14 at the empty sequence -/

private theorem chain_nil (p : Node) :
    edge 18 p nil ↔ IP p ∧ ∀ y : Node, model.iext p y y := by
  rw [chain_link,and_iff_left rfl]
  have ref := characteristic 13 (by decide +kernel) (fun e => ∀ x, e x x) reflexive_iff p
  rw [← ref,classOf]
  have shape : ∀ i : Point, Mem (ext 13) i ↔ i = pp 11 ∨ i = pp 13 := by
    unfold Mem
    decide +kernel
  have pin (k : Pred) : point p = pp k ↔ p = prop k :=
    point_eq_fixed (i := ⟨k.val,by omega⟩)
  unfold member
  rw [shape,pin,pin]

private theorem key_nil (z : Node) :
    edge 19 z nil ↔ IC z ∧ ∀ x y, icext model x z → icext model y z → x = y := by
  rw [key_link,and_iff_left rfl]
  constructor
  · intro eq
    have kz : ∃ c : Kind, z = cls c ∧ (c = 5 ∨ c = 7 ∨ c = 8) := by
      rcases eq with e|e|e
      · exact ⟨5,e,.inl rfl⟩
      · exact ⟨7,e,.inr (.inl rfl)⟩
      · exact ⟨8,e,.inr (.inr rfl)⟩
    obtain ⟨c,rfl,small⟩ := kz
    refine ⟨(ic _).mpr ⟨_,rfl⟩,?_⟩
    simp only [classOf]
    exact (unique_members c).mp small
  · rintro ⟨typed,uniq⟩
    obtain ⟨c,rfl⟩ := (ic _).mp typed
    simp only [classOf] at uniq
    rcases (unique_members c).mpr uniq with rfl|rfl|rfl <;> simp

theorem property_tables : PropertyTables model where
  chain := by
    intro p s ps seq
    obtain ⟨rfl,rfl⟩ := only_nil seq
    change model.iext (prop 18) p nil ↔ IP p ∧ _ ∧ _
    rw [prop_edge,chain_nil]
    simp [PropertyPath]
  inverse := pp_pair 9 (by decide) (fun p q => ∀ x y, model.iext p x y ↔ model.iext q y x)
    (fun p q => (inverse_prop p q).trans (forall_congr' fun x => forall_congr' fun y =>
      iff_congr (prop_edge p x y).symm (prop_edge q y x).symm))
  functional := characteristic 9 (by decide +kernel)
    (fun e => ∀ x y z, e x y → e x z → y = z) functional_iff
  inverseFunctional := characteristic 10 (by decide +kernel)
    (fun e => ∀ x y z, e x z → e y z → x = y) inverseFunctional_iff
  symmetric := characteristic 11 (by decide +kernel)
    (fun e => ∀ x y, e x y → e y x) symmetric_iff
  asymmetric := characteristic 12 (by decide +kernel)
    (fun e => ∀ x y, e x y → ¬ e y x) asymmetric_iff
  reflexive := characteristic 13 (by decide +kernel)
    (fun e => ∀ x, e x x) reflexive_iff
  irreflexive := characteristic 14 (by decide +kernel)
    (fun e => ∀ x, ¬ e x x) irreflexive_iff
  transitive := characteristic 15 (by decide +kernel)
    (fun e => ∀ x y z, e x y → e y z → e x z) transitive_iff
  hasKey := by
    intro c s ps seq
    obtain ⟨rfl,rfl⟩ := only_nil seq
    change model.iext (prop 19) c nil ↔ IC c ∧ _ ∧ _
    rw [prop_edge,key_nil,keyCondition_iff]
    simp
  negativeIndividual := by
    intro z a p b hit
    obtain ⟨s,r,t⟩ := (individual_links z a p b).mp hit
    obtain ⟨u,q,w,v,rfl⟩ := complete s r (.inl t)
    rw [at_source] at s
    rw [at_property] at r
    rw [at_individual] at t
    obtain ⟨_,eq,miss⟩ := t
    rw [s,r,eq,prop_edge]
    exact miss
  negativeIndividualWitness := by
    intro a p b hp miss
    obtain ⟨q,rfl⟩ := (ip p).mp hp
    rw [prop_edge] at miss
    exact ⟨.neg a q b false,(individual_links ..).mpr
      ⟨(at_source ..).mpr rfl,(at_property ..).mpr rfl,(at_individual ..).mpr ⟨rfl,rfl,miss⟩⟩⟩
  negativeValue := by
    intro z a p b hit
    obtain ⟨s,r,t⟩ := (value_links z a p b).mp hit
    obtain ⟨u,q,w,v,rfl⟩ := complete s r (.inr t)
    rw [at_source] at s
    rw [at_property] at r
    rw [at_value] at t
    obtain ⟨_,eq,typed,_,miss⟩ := t
    rw [s,r,eq,prop_edge]
    exact ⟨(classOf 6 _).mpr typed,miss⟩
  negativeValueWitness := by
    intro a p b hp hv miss
    obtain ⟨q,rfl⟩ := typed_property 6 (by decide +kernel) hp
    rw [prop_edge] at miss
    exact ⟨.neg a q b true,(value_links ..).mpr
      ⟨(at_source ..).mpr rfl,(at_property ..).mpr rfl,(at_value ..).mpr
        ⟨rfl,rfl,(classOf 6 _).mp hp,(classOf 2 _).mp hv,miss⟩⟩⟩

#print axioms property_tables
end L4Factoidal.OWL.RdfBased.Model
