/-
Related witnesses for OWL 2 RDF-Based Semantics §§5.3, 5.6 and 5.8.
The identity property has at most one successor. The universal
property has arbitrarily many successors when the nonnegative
integers are embedded. Share one verification of the property
extensions and negative assertions between these choices.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Interpretation
import L4Factoidal.OWL.RdfBased.Model.Expanded.Bounds

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole
open L4Factoidal.RDF RL

/-- The maximum witness uses identity. On the universal property all
finite lower bounds hold everywhere and finite exact counts hold
nowhere. This last distinction controls the source of the restriction
edges. In the qualified model the universal role is restricted to
one class with a single member. Class extensions are unchanged. -/
inductive Layout where
  | maximum | minimum | exactCount | unit | qualified
  deriving DecidableEq

instance (P : Layout → Prop) [DecidablePred P] : Decidable (∀ u, P u) :=
  decidable_of_iff (P .maximum ∧ P .minimum ∧ P .exactCount ∧ P .unit ∧ P .qualified)
    ⟨fun h u => by cases u <;> first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2.1 | exact h.2.2.2.2,
     fun h => ⟨h _,h _,h _,h _,h _⟩⟩

def restrictionClass (u : Layout) : Kind := if u = .exactCount then 5 else 4

structure Numbers (M : Family) where
  one : M.A
  two : M.A
  ne : one ≠ two
  first : M.space xsdNonNegativeInteger one
  second : M.space xsdNonNegativeInteger two
  extra : ∃ a, M.space xsdNonNegativeInteger a ∧ a ≠ one ∧ a ≠ two
  layout : Layout := .maximum
  paired : Bool := false

variable {M : Family} (n : Numbers M)

/-- The domain moves from the singleton containing rdf:nil to the
class of all classes, since the source is owl:Thing or owl:Nothing. -/
def domainMask := (lo 1 ^^^ (1 <<< (17 * width + 33))) ||| (1 <<< (17 * width + 25))

/-- The restriction uses identity in the maximum model and the
universal property in the minimum and exact models. Only identity contributes
the additional functional and inverse-functional range types. -/
def role (u : Layout) : Pred := if u = .maximum ∨ u = .unit then 11 else 13

/-- Property 33 normally links the singleton class to its self-pair
role. In the qualified model it links the universal restriction class
to that singleton class. Both links have class subjects. -/
def qualSource (u : Layout) : Kind := if u = .qualified then 4 else 8
def qualPoint (u : Layout) : Point := if u = .qualified then cc 8 else pp 31
def qualTarget (u : Layout) : U M := .base (qualPoint u)
def qualifierMask (u : Layout) := 1 <<< ((cc (qualSource u)).val * width + (qualPoint u).val)

/-- At index 33 the new target belongs to Class and Thing. Replace the
old bounds contributed by the self-pair role for this layout only. -/
def qualRange : Nat :=
  (lo 2 ^^^ ((2^26 ||| 2^34 ||| 2^35 ||| 2^36 ||| 2^40) <<< ((pp 33).val * width))) |||
    (1 <<< ((pp 33).val * width + 25))

def rangeMask (u : Layout) := if u = .qualified then qualRange ||| ((2^41 ||| 2^44) <<< (17 * width))
  else if u ≠ .maximum ∧ u ≠ .unit then lo 2 ||| ((2^41 ||| 2^44) <<< (17 * width))
  else lo 2 ||| ((2^34 ||| 2^35) <<< (15 * width)) ||| ((2^41 ||| 2^44) <<< (17 * width))

def linkMask (u : Layout) : Nat :=
  1 <<< ((cc (restrictionClass u)).val * width + (pp (role u)).val)

def numberMask (u : Layout) : Nat :=
  (1 <<< ((cc (restrictionClass u)).val * width + 46)) |||
    (if u = .unit then 1 <<< ((cc 5).val * width + 46) else 0)

def fixedPart (u : Layout) (p : Pred) : Nat :=
  if p = 1 then domainMask else if p = 2 then rangeMask u else
  if p = 15 then linkMask u else if p = 17 then numberMask u else
  if p = 33 then qualifierMask u else lo p

def varied (p : Pred) := p = 1 ∨ p = 2 ∨ p = 15 ∨ p = 17 ∨ p = 21 ∨ p = 22 ∨ p = 33
instance (p : Pred) : Decidable (varied p) := by unfold varied; infer_instance

def high (u : Layout) (p : Pred) : Nat :=
  if p = 1 ∨ p = 2 ∨ p = 15 ∨ p = 17 ∨ p = 33 then fixedPart u p else upperBound p

def low (u : Layout) (p : Pred) : Nat :=
  if p = 2 then rangeMask u ^^^ (1 <<< (17 * width + 41)) else
  if p = 17 then 0 else if varied p then fixedPart u p else lowerBound p

/-- Both upper-bound models use the two designated numbers.
The other layouts use the whole nonnegative space. -/
def allowed (a : M.A) : Prop :=
  if n.layout ≠ .maximum ∧ n.layout ≠ .qualified then M.space xsdNonNegativeInteger a else a = n.one ∨ a = n.two

theorem allowed_one : allowed n n.one := by
  rw [allowed]; split
  · exact n.first
  · exact .inl rfl

theorem allowed_two : allowed n n.two := by
  rw [allowed]; split
  · exact n.second
  · exact .inr rfl

theorem allowed_space {a : M.A} (h : allowed n a) : M.space xsdNonNegativeInteger a := by
  rw [allowed] at h
  split at h
  · exact h
  · rcases h with rfl | rfl
    · exact n.first
    · exact n.second

/-- A datatype must contain every selected number to be a range.
Tag 41 alone cannot distinguish datatype extensions. -/
def rangeEdge (x y : U M) := Rel (rangeMask n.layout) (tag x) (tag y) ∧
  (x = prop 17 → ∀ t, y = .dt t → ∀ a, allowed n a → M.space t a)

/- For exact one, only the first value has a source with an
onProperty link. The other values refer to a second class without
that link. This keeps the predicate inverse functional but allows
it to have multiple values at the second class. -/
open scoped Classical in
noncomputable def owner (a : M.A) : Kind :=
  if n.layout = .unit ∧ a ≠ n.one then 5 else restrictionClass n.layout

theorem owner_one : owner n n.one = restrictionClass n.layout := by simp [owner]

def boundEdge (x y : U M) :=
  ∃ a, x = cls (owner n a) ∧ y = .value a ∧ allowed n a

def replaceRow (p : Point) (x y : U M) (otherwise : Prop) : Prop :=
  if p = pp 1 then Rel domainMask (tag x) (tag y) else
  if p = pp 2 then rangeEdge n x y else
  if p = pp 15 then Rel (linkMask n.layout) (tag x) (tag y) else
  if p = pp 17 then boundEdge n x y else
  if p = pp 33 then Rel (qualifierMask n.layout) (tag x) (tag y) else otherwise

/-- Both target predicates use the modified extension, even if
a negative assertion refers to another negative assertion. -/
def target (data : Bool) (x y : U M) : Prop :=
  match x with
  | .neg a q b v => v = data ∧ y = b ∧
      (data = true → member 6 (property (M := M) q) ∧ member 2 b) ∧ ¬
        (if index q = 21 then target false a b else
         if index q = 22 then target true a b else
         replaceRow n (pp (index q)) a b (rel q a b))
  | _ => Rel (lo (if data then 22 else 21)) (tag x) (tag y)
termination_by structural x

def extension (r x y : U M) : Prop :=
  if tag r = pp 21 then target n false x y else
  if tag r = pp 22 then target n true x y else
  replaceRow n (tag r) x y (relation r x y)

def sampled (u : Layout) (j : Point) : Prop :=
  j = cc (restrictionClass u) ∨ (u = .unit ∧ j = cc 5)

instance (u : Layout) (j : Point) : Decidable (sampled u j) := by
  unfold sampled
  infer_instance

def pointNumber (j : Point) := if j = cc (restrictionClass n.layout) then n.one else n.two

def left (i j : Point) : U M :=
  if i = 46 ∧ sampled n.layout j then .value (pointNumber n j) else .base i

@[simp] theorem tag_left (i j : Point) : tag (left n i j) = i := by
  rw [left]; split
  · exact (show i = 46 ∧ sampled n.layout j by assumption).1.symm
  · rfl

theorem selected (x y : U M) :
    extension n (prop 17) x y ↔ ∃ a, x = cls (owner n a) ∧ y = .value a ∧ allowed n a := Iff.rfl

theorem number_inverse {x y z : U M}
    (hx : extension n (prop 17) x z) (hy : extension n (prop 17) y z) : x = y := by
  obtain ⟨a,rfl,rfl,_⟩ := (selected n _ _).mp hx
  obtain ⟨b,rfl,e,_⟩ := (selected n _ _).mp hy
  rw [U.value.inj e]

theorem primary : extension n (prop 17) (cls (restrictionClass n.layout)) (.value n.one) :=
  (selected n _ _).mpr ⟨_,by rw [owner_one],rfl,allowed_one n⟩

theorem unit_iff (mode : n.layout = .unit) (y : U M) :
    extension n (prop 17) (cls 4) y ↔ y = .value n.one := by
  constructor
  · intro hit
    obtain ⟨a,x,rfl,_⟩ := (selected n _ _).mp hit
    by_cases eq : a = n.one
    · rw [eq]
    rw [owner,if_pos ⟨mode,eq⟩] at x
    exact (show cls 4 ≠ (cls 5 : U M) by intro bad; exact (by decide : cc 4 ≠ cc 5) (U.base.inj bad)) x |>.elim
  · rintro rfl
    have first := primary n
    rwa [mode] at first

/-- Invariant.
Says: both maximum layouts select the same pair of data values.
Does not say: these are the only legal bounds in OWL. -/
theorem two_values (x y : U M) (mode : n.layout = .maximum ∨ n.layout = .qualified) :
    extension n (prop 17) x y ↔ x = cls (restrictionClass n.layout) ∧ (y = .value n.one ∨ y = .value n.two) := by
  rw [selected]
  have both : ¬ (n.layout ≠ .maximum ∧ n.layout ≠ .qualified) := fun ne =>
    mode.elim ne.1 ne.2
  have other : n.layout ≠ .unit := by rcases mode with h|h <;> rw [h] <;> decide
  simp only [allowed,owner,if_neg both,other,false_and,if_false]
  constructor
  · rintro ⟨_,s,rfl,rfl | rfl⟩
    · exact ⟨s,.inl rfl⟩
    · exact ⟨s,.inr rfl⟩
  · rintro ⟨rfl,rfl | rfl⟩
    · exact ⟨_,rfl,rfl,.inl rfl⟩
    · exact ⟨_,rfl,rfl,.inr rfl⟩

theorem maximum (x y : U M) (mode : n.layout = .maximum) :
    extension n (prop 17) x y ↔ x = cls (restrictionClass n.layout) ∧ (y = .value n.one ∨ y = .value n.two) :=
  two_values n x y (.inl mode)

/-- Invariant.
Says: the chosen qualifier relation contains exactly the displayed pair.
Does not say: every model interprets owl:onClass as a singleton. -/
theorem qualifier (x y : U M) :
    extension n (prop 33) x y ↔ x = cls (qualSource n.layout) ∧ y = qualTarget n.layout := by
  change Rel (qualifierMask n.layout) (tag x) (tag y) ↔ _
  have pair : ∀ u : Layout, ∀ i j : Point,
      Rel (qualifierMask u) i j ↔ i = cc (qualSource u) ∧ j = qualPoint u := by
    intro u i j
    simp only [Rel,width,qualifierMask,Nat.shiftLeft_eq,Nat.one_mul,
      Nat.testBit_two_pow,decide_eq_true_eq,Fin.ext_iff]
    omega
  have dst : ∀ u, dup (qualPoint u) = false := by decide
  have src : ∀ u, dup (cc (qualSource u)) = false := by decide
  rw [pair]
  exact ⟨fun ⟨a,b⟩ => ⟨pin a (a.symm ▸ src n.layout),
    pin b (b.symm ▸ dst n.layout)⟩,by rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩⟩

theorem link (x y : U M) :
    extension n (prop 15) x y ↔ x = cls (restrictionClass n.layout) ∧ y = prop (role n.layout) := by
  change Rel (linkMask n.layout) (tag x) (tag y) ↔ _
  have pair : ∀ u : Layout, ∀ i j : Point,
      Rel (linkMask u) i j ↔ i = cc (restrictionClass u) ∧ j = pp (role u) := by
    intro u i j
    simp only [Rel,width,linkMask,Nat.shiftLeft_eq,Nat.one_mul,
      Nat.testBit_two_pow,decide_eq_true_eq,Fin.ext_iff]
    omega
  have nd : ∀ u, dup (pp (role u)) = false := by decide
  have src : ∀ u, dup (cc (restrictionClass u)) = false := by decide
  rw [pair]
  exact ⟨fun ⟨a,b⟩ => ⟨pin a (a.symm ▸ src n.layout),
    pin b (b.symm ▸ nd n.layout)⟩,by rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩⟩

theorem outside {q : Property} (h : ¬ varied (index q)) (x y : U M) :
    extension n (property q) x y ↔ rel q x y := by
  have ne (p : Pred) (hp : index q ≠ p) : pp (index q) ≠ pp p :=
    fun eq => hp (pp_injective eq)
  simp only [varied,not_or] at h
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  rw [extension,tag_property,if_neg (ne _ e),if_neg (ne _ f),replaceRow,
    if_neg (ne _ a),if_neg (ne _ b),if_neg (ne _ c),if_neg (ne _ d),if_neg (ne _ g)]
  exact property_edge (fun _ => nil) q x y

theorem typed {r x y : U M} (h : extension n r x y) : IP r := by
  have yes (p : Pred) (e : tag r = pp p) : IP r := (old_ip _).mpr ⟨p,e⟩
  unfold extension replaceRow at h
  repeat' first | split at h | exact yes _ ‹_› | exact edge_ip (fun _ => nil) h

theorem at_target (d : Bool) (a : U M) (q : Property) (b : U M) (v : Bool) (y : U M) :
    target n d (.neg a q b v) y ↔ v = d ∧ y = b ∧
      (d = true → member 6 (property (M := M) q) ∧ member 2 b) ∧
      ¬ extension n (property q) a b := by
  rw [target,extension,tag_property]
  have same : relation (M := M) (property q) a b = rel q a b :=
    propext (property_edge (fun _ => nil) q a b)
  have eq (p : Pred) : pp (index q) = pp p ↔ index q = p :=
    ⟨pp_injective,congrArg pp⟩
  simp only [same,eq]

private theorem tHigh (d : Bool) {x y : U M} (h : target n d x y) :
    Rel (upperBound (if d then 22 else 21)) (tag x) (tag y) := by
  cases x with
  | neg =>
    rw [target] at h
    cases d
    · exact (by unfold Rel; decide +kernel :
        ∀ j : Point, Rel (upperBound 21) 66 j) (tag y)
    · obtain ⟨_,rfl,cond,_⟩ := h
      exact (by unfold Rel Mem; decide +kernel :
        ∀ j : Point, Mem (ext 2) j → Rel (upperBound 22) 66 j) _ (cond rfl).2
  | _ => exact large _ _ _ (below_at (includes _) _ h)

private theorem tLow (d : Bool) {x y : U M}
    (h : Rel (lo (if d then 22 else 21)) (tag x) (tag y)) : target n d x y := by
  cases x with
  | neg => exact (no_ground_links (if d then 22 else 21) (by cases d <;> decide) _ h).elim
  | _ => exact h

private theorem pair (u : Layout) (i j : Point) :
    Rel (numberMask u) i j ↔ sampled u i ∧ j = 46 := by
  have bit (k : Kind) :
      Rel (1 <<< ((cc k).val * width + 46)) i j ↔ i = cc k ∧ j = 46 := by
    simp only [Rel,width,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,
      decide_eq_true_eq,Fin.ext_iff,show (46 : Point).val = 46 from rfl]
    omega
  have add (a b : Nat) : Rel (a ||| b) i j ↔ Rel a i j ∨ Rel b i j := by
    simp only [Rel,Nat.testBit_or,Bool.or_eq_true]
  rw [numberMask,add,bit,sampled]
  by_cases h : u = .unit
  · rw [if_pos h,bit]
    simp only [h,true_and,or_and_right]
  · rw [if_neg h]
    simp [h,show ¬ Rel 0 i j from by simp [Rel]]

private theorem owner_sampled (a : M.A) : sampled n.layout (cc (owner n a)) := by
  rw [owner]
  split
  · exact .inr ⟨(by assumption : n.layout = .unit ∧ a ≠ n.one).1,rfl⟩
  · exact .inl rfl

private theorem high_1 (u : Layout) : high u 1 = domainMask := by cases u <;> rfl
private theorem high_2 (u : Layout) : high u 2 = rangeMask u := by cases u <;> rfl
private theorem high_15 (u : Layout) : high u 15 = linkMask u := by cases u <;> rfl
private theorem high_17 (u : Layout) : high u 17 = numberMask u := by cases u <;> rfl

theorem upper {q : Property} {x y : U M} (h : extension n (property q) x y) :
    Rel (high n.layout (index q)) (tag x) (tag y) := by
  by_cases changed : varied (index q)
  · rw [extension,tag_property] at h
    rcases changed with eq | eq | eq | eq | eq | eq | eq <;> rw [eq] at h ⊢
    · rw [high_1]
      exact h
    · rw [high_2]
      exact (show rangeEdge n x y from h).1
    · rw [high_15]
      exact h
    · rw [high_17]
      obtain ⟨a,rfl,rfl,_⟩ := (show boundEdge n x y from h)
      exact (pair _ _ _).mpr ⟨owner_sampled n a,rfl⟩
    · exact tHigh n false h
    · exact tHigh n true h
    · exact h
  · rw [high,if_neg (by
      simp only [varied,not_or] at changed
      exact not_or.mpr ⟨changed.1,not_or.mpr ⟨changed.2.1,
        not_or.mpr ⟨changed.2.2.1,not_or.mpr ⟨changed.2.2.2.1,changed.2.2.2.2.2.2⟩⟩⟩⟩)]
    exact rel_upper ((outside n changed _ _).mp h)

private theorem low_1 (u : Layout) : low u 1 = domainMask := by cases u <;> rfl
private theorem low_15 (u : Layout) : low u 15 = linkMask u := by cases u <;> rfl
private theorem low_17 (u : Layout) : low u 17 = 0 := by cases u <;> rfl

set_option exponentiation.threshold 1200 in
theorem lower {q : Property} {x y : U M} (notFacet : index q ≠ 14)
    (h : Rel (low n.layout (index q)) (tag x) (tag y)) : extension n (property q) x y := by
  by_cases changed : varied (index q)
  · rw [extension,tag_property]
    rcases changed with eq | eq | eq | eq | eq | eq | eq <;> rw [eq] at h ⊢
    · rw [low_1] at h
      exact h
    · have test (u : Layout) (i j : Point) (hit : Rel (low u 2) i j) :
          Rel (rangeMask u) i j ∧ ¬ (i = 17 ∧ j = 41) := by
        have no : ¬ (i = 17 ∧ j = 41) := by
          rintro ⟨rfl,rfl⟩
          exact (by cases u <;> unfold Rel <;> decide +kernel : ¬ Rel (low u 2) 17 41) hit
        have ne : 17 * width + 41 ≠ i.val * width + j.val := by
          unfold width
          simp only [Fin.ext_iff,show (17 : Point).val = 17 from rfl,
            show (41 : Point).val = 41 from rfl] at no
          omega
        rw [low,if_pos rfl] at hit
        unfold Rel at hit
        rw [Nat.testBit_xor,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hit
        simp only [ne,decide_false,Bool.xor_false] at hit
        exact ⟨hit,no⟩
      have e := test n.layout _ _ h
      change rangeEdge n x y
      exact ⟨e.1,by rintro rfl t rfl; exact (e.2 ⟨rfl,rfl⟩).elim⟩
    · rw [low_15] at h
      exact h
    · rw [low_17] at h
      change (0 : Nat).testBit _ = true at h
      rw [Nat.zero_testBit] at h
      contradiction
    · exact tLow n false h
    · exact tLow n true h
    · exact h
  · rw [outside n changed]
    have e : low n.layout (index q) = lowerBound (index q) := by
      rw [low,if_neg (fun e => changed (.inr (.inl e))),
        if_neg (fun e => changed (.inr (.inr (.inr (.inl e))))),if_neg changed]
    rw [e] at h
    cases q with
    | inl => exact edge_lower h
    | inr => exact (notFacet rfl).elim

/-- Every old relation agrees with the sampled relation on these
pairs. At two transposed positions the sample uses the first
distinguished integer instead of its anonymous representative. -/
private theorem oldPair (q : Property) (i j : Point) :
    rel q (left n i j) (left n j i) ↔ Rel (lo (index q)) i j := by
  cases q with
  | inr f =>
    change facetEdge _ _ _ ↔ _
    have ne : left n i j ≠ .facet f := by unfold left; split <;> nofun
    rw [facetEdge,and_iff_right ne,member,tag_left]
    exact (data_iff i j).symm
  | inl p =>
    have both : ∀ u : Layout, ∀ k : Pred, ∀ a b : Point, (a = 46 ∧ b = cc (restrictionClass u) ∨ b = 46 ∧ a = cc (restrictionClass u)) →
        (Rel (upperBound k) a b → Rel (lo k) a b) ∧
        (Rel (lo k) a b → Rel (lowerBound k) a b) := by
      rintro u k a b (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> revert u k <;> unfold Rel <;> decide +kernel
    have general (a b : Point) (eq : a = 46) (src : sampled n.layout b) :
        (Rel (upperBound p) a b → Rel (lo p) a b) ∧
        (Rel (lo p) a b → Rel (lowerBound p) a b) := by
      rcases src with e | ⟨_,e⟩
      · exact both _ _ _ _ (.inl ⟨eq,e⟩)
      · exact both .exactCount _ _ _ (.inl ⟨eq,e⟩)
    by_cases special : i = 46 ∧ sampled n.layout j ∨ j = 46 ∧ sampled n.layout i
    · have pairBounds : (Rel (upperBound p) i j → Rel (lo p) i j) ∧
          (Rel (lo p) i j → Rel (lowerBound p) i j) := by
        rcases special with ⟨eq,src⟩ | ⟨eq,src⟩
        · exact general _ _ eq src
        · rcases src with e | ⟨_,e⟩
          · exact both _ _ _ _ (.inr ⟨eq,e⟩)
          · exact both .exactCount _ _ _ (.inr ⟨eq,e⟩)
      obtain ⟨up,down⟩ := pairBounds
      constructor
      · intro hit
        have h := edge_upper (p := p) hit
        rw [tag_left,tag_left] at h
        exact up h
      · intro h
        apply edge_lower (p := p)
        rw [tag_left,tag_left]
        exact down h
    · rw [not_or] at special
      simp only [left,if_neg special.1,if_neg special.2]
      exact rel_sample _ _ _

private theorem tSample (d : Bool) (i j : Point) :
    target n d (left n i j) (left n j i) ↔ Rel (lo (if d then 22 else 21)) i j := by
  have same : target n d (left n i j) (left n j i) ↔
      Rel (lo (if d then 22 else 21)) (tag (left n i j)) (tag (left n j i)) := by
    unfold left
    split <;> rfl
  rwa [tag_left,tag_left] at same

private theorem fixedPart_1 (u : Layout) : fixedPart u 1 = domainMask := by cases u <;> rfl
private theorem fixedPart_2 (u : Layout) : fixedPart u 2 = rangeMask u := by cases u <;> rfl
private theorem fixedPart_15 (u : Layout) : fixedPart u 15 = linkMask u := by cases u <;> rfl
private theorem fixedPart_17 (u : Layout) : fixedPart u 17 = numberMask u := by cases u <;> rfl

theorem on_sample (q : Property) (i j : Point) :
    extension n (property q) (left n i j) (left n j i) ↔ Rel (fixedPart n.layout (index q)) i j := by
  by_cases changed : varied (index q)
  · rw [extension,tag_property]
    rcases changed with eq | eq | eq | eq | eq | eq | eq <;> rw [eq]
    · rw [fixedPart_1]
      change Rel domainMask (tag _) (tag _) ↔ _
      rw [tag_left,tag_left]
    · rw [fixedPart_2]
      change rangeEdge n _ _ ↔ _
      rw [rangeEdge,tag_left,tag_left]
      exact and_iff_left (by intro _ t; unfold left; split <;> nofun)
    · rw [fixedPart_15]
      change Rel (linkMask n.layout) (tag _) (tag _) ↔ _
      rw [tag_left,tag_left]
    · rw [fixedPart_17]
      change boundEdge n _ _ ↔ Rel (numberMask n.layout) i j
      rw [pair]
      constructor
      · rintro ⟨a,hx,hy,_⟩
        have src := congrArg tag hx
        have dst := congrArg tag hy
        rw [tag_left] at src dst
        exact ⟨src.symm ▸ owner_sampled n a,dst⟩
      · rintro ⟨src,rfl⟩
        have ne : i ≠ 46 := (by decide : ∀ u : Layout, ∀ k : Point, sampled u k → k ≠ 46)
          n.layout i src
        rw [left,if_neg (fun h => ne h.1),left,if_pos ⟨rfl,src⟩,pointNumber]
        split
        · rename_i e
          exact ⟨n.one,by rw [owner_one,e]; rfl,rfl,allowed_one n⟩
        · rename_i miss
          obtain ⟨mode,e⟩ := src.resolve_left miss
          exact ⟨n.two,by rw [owner,if_pos ⟨mode,n.ne.symm⟩,e]; rfl,rfl,allowed_two n⟩
    · exact tSample n false _ _
    · exact tSample n true _ _
    · change Rel (qualifierMask n.layout) (tag _) (tag _) ↔ _
      rw [tag_left,tag_left]
      rfl
  · rw [outside n changed,oldPair]
    simp only [varied,not_or] at changed
    obtain ⟨a,b,c,d,_,_,g⟩ := changed
    rw [fixedPart,if_neg a,if_neg b,if_neg c,if_neg d,if_neg g]

#print axioms primary
#print axioms unit_iff
#print axioms number_inverse
#print axioms at_target
#print axioms allowed_space
#print axioms selected
#print axioms two_values
#print axioms qualifier
#print axioms maximum
#print axioms link
#print axioms typed
#print axioms on_sample
#print axioms upper
#print axioms lower

end L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole
