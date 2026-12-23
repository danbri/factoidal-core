/-
OWL 2 RDF-Based Semantics (2012), Tables 5.11–5.15.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The only list reading here is the empty sequence at rdf:nil. Chains
therefore test reflexivity and keys test uniqueness of class members.
The negative assertion witnesses cover the expanded domain, including
facet properties and negative assertions at arbitrary depth.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Characteristics
import L4Factoidal.OWL.RdfBased.Model.Expanded.Shapes
import L4Factoidal.OWL.RdfBased.Model.Expanded.TableEdges

namespace L4Factoidal.OWL.RdfBased.Model.Expanded
open L4Factoidal.RDF RL
variable {M : Family} (lit : WfLiteral → U M)
local notation "I" => model M lit

/-! ## Table 5.15. Recognising complete negative assertions -/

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
    (target : edge 21 z b ∨ edge 22 z b) :
    ∃ u q w v, z = .neg u q w v := by
  have missing : ∀ x : Point, rowMask 20 x = 0 ∨ rowMask 23 x = 0 ∨
      (rowMask 21 x = 0 ∧ rowMask 22 x = 0) := by decide +kernel
  apply Classical.byContradiction
  intro ordinary
  have base {r : Pred} (h : Regular r) {y : U M} (e : edge r z y) :
      Rel (lo r) (tag z) (tag y) := by
    apply ((regular h z y).mp e).resolve_right
    cases z <;> first | exact id | exact fun _ => ordinary ⟨_,_,_,_,rfl⟩
  rcases missing (tag z) with s | r | ⟨i,d⟩
  · exact empty_row s (base (by decide) src)
  · exact empty_row r (base (by decide) relation)
  · exact target.elim (fun ht => empty_row i (base (by decide) ht))
      (fun ht => empty_row d (base (by decide) ht))

private theorem individual_links (z a p b : U M) :
    NegativeIndividual I z a p b ↔ edge 20 z a ∧ edge 23 z p ∧ edge 21 z b :=
  and_congr (prop_edge lit 20 z a) (and_congr (prop_edge lit 23 z p) (prop_edge lit 21 z b))

private theorem value_links (z a p b : U M) :
    NegativeValue I z a p b ↔ edge 20 z a ∧ edge 23 z p ∧ edge 22 z b :=
  and_congr (prop_edge lit 20 z a) (and_congr (prop_edge lit 23 z p) (prop_edge lit 22 z b))

/-! ## Table 5.13. The seven characteristic classes -/

private theorem typed_property (c : Kind) (incl : below (ext c) (ext 1) = true)
    {x : U M} (h : icext I x (cls c)) : ∃ p, x = property p :=
  (member_ip x).mp (below_at incl (tag x).val ((classOf lit c x).mp h))

private theorem characteristic (c : Kind) (incl : below (ext c) (ext 1) = true)
    (C : (U M → U M → Prop) → Prop)
    (law : ∀ p, member c (property (M := M) p) ↔ C (rel p)) (z : U M) :
    icext I z (cls c) ↔ icext I z ((I).iIri RDFS.rdfProperty) ∧ C ((I).iext z) := by
  have eq (p : Property) : (I).iext (property p) = rel p :=
    funext fun x => funext fun y => propext (property_edge lit p x y)
  rw [ip]
  constructor
  · intro hz
    obtain ⟨p,rfl⟩ := typed_property lit c incl hz
    refine ⟨⟨p,rfl⟩,?_⟩
    rw [eq]
    exact (law p).mp ((classOf lit c _).mp hz)
  · rintro ⟨⟨p,rfl⟩,test⟩
    rw [eq] at test
    exact (classOf lit c _).mpr ((law p).mpr test)

/-! ## Tables 5.11 and 5.14 at the empty sequence -/

private theorem chain_nil (p : U M) :
    edge 18 p nil ↔ icext I p ((I).iIri RDFS.rdfProperty) ∧ ∀ y, (I).iext p y y := by
  rw [chain_at_nil]
  have ref := characteristic lit 13 (by decide +kernel) (fun e => ∀ x, e x x) reflexive_iff p
  rw [← ref,classOf]
  have shape : ∀ i : Point, Mem (ext 13) i ↔ i = pp 11 ∨ i = pp 13 := by
    unfold Mem
    decide +kernel
  have fixed (k : Pred) (nd : dup (pp k) = false) : tag p = pp k ↔ p = prop k :=
    ⟨fun e => pin e (e.symm ▸ nd),fun e => by rw [e,tag_prop]⟩
  rw [member,shape,fixed 11 (by decide),fixed 13 (by decide)]

theorem property_tables : PropertyTables I where
  chain := by
    intro p s ps seq
    obtain ⟨rfl,rfl⟩ := only_nil lit seq
    change (I).iext (prop 18) p nil ↔ _
    rw [prop_edge,chain_nil lit]
    simp [PropertyPath]
  inverse := pp_pair lit 9 (by decide) (fun p q => ∀ x y, (I).iext p x y ↔ (I).iext q y x)
    (fun p q => (inverse_prop p q).trans (forall_congr' fun x => forall_congr' fun y =>
      iff_congr (property_edge lit p x y).symm (property_edge lit q y x).symm))
  functional := characteristic lit 9 (by decide +kernel)
    (fun e => ∀ x y z, e x y → e x z → y = z) functional_iff
  inverseFunctional := characteristic lit 10 (by decide +kernel)
    (fun e => ∀ x y z, e x z → e y z → x = y) inverseFunctional_iff
  symmetric := characteristic lit 11 (by decide +kernel)
    (fun e => ∀ x y, e x y → e y x) symmetric_iff
  asymmetric := characteristic lit 12 (by decide +kernel)
    (fun e => ∀ x y, e x y → ¬ e y x) asymmetric_iff
  reflexive := characteristic lit 13 (by decide +kernel)
    (fun e => ∀ x, e x x) reflexive_iff
  irreflexive := characteristic lit 14 (by decide +kernel)
    (fun e => ∀ x, ¬ e x x) irreflexive_iff
  transitive := characteristic lit 15 (by decide +kernel)
    (fun e => ∀ x y z, e x y → e y z → e x z) transitive_iff
  hasKey := by
    intro c s ps seq
    obtain ⟨rfl,rfl⟩ := only_nil lit seq
    change (I).iext (prop 19) c nil ↔ icext I c (cls 0) ∧ _ ∧ _
    have nd : (nil : U M) ≠ cls 17 := by intro e; cases e
    rw [prop_edge,key_link,or_iff_left (fun a => nd a.2),and_iff_left (.inl rfl),key_class,
        classOf,keyCondition_iff]
    simp [icext_iff]
  negativeIndividual := by
    intro z a p b hit
    obtain ⟨s,r,t⟩ := (individual_links lit z a p b).mp hit
    obtain ⟨u,q,w,v,rfl⟩ := complete s r (.inl t)
    rw [at_source] at s
    rw [at_property] at r
    rw [at_individual] at t
    obtain ⟨_,eq,miss⟩ := t
    rw [s,r,eq,property_edge]
    exact miss
  negativeIndividualWitness := by
    intro a p b hp miss
    obtain ⟨q,rfl⟩ := (ip lit p).mp hp
    rw [property_edge] at miss
    exact ⟨.neg a q b false,(individual_links lit ..).mpr
      ⟨(at_source ..).mpr rfl,(at_property ..).mpr rfl,(at_individual ..).mpr ⟨rfl,rfl,miss⟩⟩⟩
  negativeValue := by
    intro z a p b hit
    obtain ⟨s,r,t⟩ := (value_links lit z a p b).mp hit
    obtain ⟨u,q,w,v,rfl⟩ := complete s r (.inr t)
    rw [at_source] at s
    rw [at_property] at r
    rw [at_value] at t
    obtain ⟨_,eq,typed,_,miss⟩ := t
    rw [s,r,eq,property_edge]
    exact ⟨(classOf lit 6 _).mpr typed,miss⟩
  negativeValueWitness := by
    intro a p b hp hv miss
    obtain ⟨q,rfl⟩ := typed_property lit 6 (by decide +kernel) hp
    rw [property_edge] at miss
    exact ⟨.neg a q b true,(value_links lit ..).mpr
      ⟨(at_source ..).mpr rfl,(at_property ..).mpr rfl,(at_value ..).mpr
        ⟨rfl,rfl,(classOf lit 6 _).mp hp,(classOf lit 2 _).mp hv,miss⟩⟩⟩

#print axioms property_tables
end L4Factoidal.OWL.RdfBased.Model.Expanded
