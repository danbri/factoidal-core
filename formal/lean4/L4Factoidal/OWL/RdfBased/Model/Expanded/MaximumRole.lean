/-
A witness for OWL 2 RDF-Based Semantics §§5.3, 5.6 and 5.8.
The maximum and qualified maximum predicates have the same two
values in this interpretation. Class membership is preserved. The
domain, range and negative assertions must reflect the new edges.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Interpretation
import L4Factoidal.OWL.RdfBased.Model.Expanded.Bounds

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole
open L4Factoidal.RDF RL

structure Numbers (M : Family) where
  one : M.A
  two : M.A
  ne : one ≠ two
  first : M.space xsdNonNegativeInteger one
  second : M.space xsdNonNegativeInteger two

variable {M : Family} (n : Numbers M)

/-- The domain moves from the singleton containing rdf:nil to the
class of all classes, since the only source is now owl:Thing. -/
def domainMask := (lo 1 ^^^ (1 <<< (17 * 64 + 33))) ||| (1 <<< (17 * 64 + 25))

def rangeMask := lo 2 ||| ((2^34 ||| 2^35) <<< (15 * 64)) |||
  ((2^41 ||| 2^44) <<< (17 * 64))

def linkMask : Nat := 1 <<< (29 * 64 + 11)
def maximumMask : Nat := 1 <<< (29 * 64 + 46)

def fixedPart (p : Pred) : Nat :=
  if p = 1 then domainMask else if p = 2 then rangeMask else
  if p = 15 then linkMask else if p = 17 then maximumMask else lo p

def varied (p : Pred) := p = 1 ∨ p = 2 ∨ p = 15 ∨ p = 17 ∨ p = 21 ∨ p = 22
instance (p : Pred) : Decidable (varied p) := by unfold varied; infer_instance

def high (p : Pred) : Nat :=
  if p = 1 ∨ p = 2 ∨ p = 15 ∨ p = 17 then fixedPart p else upperBound p

def low (p : Pred) : Nat :=
  if p = 2 then rangeMask ^^^ (1 <<< (17 * 64 + 41)) else
  if p = 17 then 0 else if varied p then fixedPart p else lowerBound p

/-- Only a datatype containing both integers is a range of the
modified data property. Tag 41 alone cannot distinguish datatypes. -/
def rangeEdge (x y : U M) := Rel rangeMask (tag x) (tag y) ∧
  (x = prop 17 → ∀ t, y = .dt t → M.space t n.one ∧ M.space t n.two)

def maxEdge (x y : U M) :=
  x = cls 4 ∧ (y = .value n.one ∨ y = .value n.two)

def replaceRow (p : Point) (x y : U M) (otherwise : Prop) : Prop :=
  if p = pp 1 then Rel domainMask (tag x) (tag y) else
  if p = pp 2 then rangeEdge n x y else
  if p = pp 15 then Rel linkMask (tag x) (tag y) else
  if p = pp 17 then maxEdge n x y else otherwise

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

def left (i j : Point) : U M := if i = 46 ∧ j = 29 then .value n.one else .base i

@[simp] theorem tag_left (i j : Point) : tag (left n i j) = i := by
  rw [left]; split
  · exact (show i = 46 ∧ j = 29 by assumption).1.symm
  · rfl

theorem maximum (x y : U M) :
    extension n (prop 17) x y ↔ x = cls 4 ∧ (y = .value n.one ∨ y = .value n.two) := Iff.rfl

theorem link (x y : U M) : extension n (prop 15) x y ↔ x = cls 4 ∧ y = prop 11 := by
  change Rel linkMask (tag x) (tag y) ↔ _
  have pair : ∀ i j : Point, Rel linkMask i j ↔ i = cc 4 ∧ j = pp 11 := by
    unfold Rel
    decide +kernel
  rw [pair]
  exact ⟨fun ⟨a,b⟩ => ⟨pin a (a.symm ▸ (by decide : dup (cc 4) = false)),
    pin b (b.symm ▸ (by decide : dup (pp 11) = false))⟩,by rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩⟩

theorem outside {q : Property} (h : ¬ varied (index q)) (x y : U M) :
    extension n (property q) x y ↔ rel q x y := by
  have ne (p : Pred) (hp : index q ≠ p) : pp (index q) ≠ pp p :=
    fun eq => hp (pp_injective eq)
  simp only [varied,not_or] at h
  obtain ⟨a,b,c,d,e,f⟩ := h
  rw [extension,tag_property,if_neg (ne _ e),if_neg (ne _ f),replaceRow,
    if_neg (ne _ a),if_neg (ne _ b),if_neg (ne _ c),if_neg (ne _ d)]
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
        ∀ j : Point, Rel (upperBound 21) 61 j) (tag y)
    · obtain ⟨_,rfl,cond,_⟩ := h
      exact (by unfold Rel Mem; decide +kernel :
        ∀ j : Point, Mem (ext 2) j → Rel (upperBound 22) 61 j) _ (cond rfl).2
  | _ => exact large _ _ _ (below_at (includes _) _ h)

private theorem tLow (d : Bool) {x y : U M}
    (h : Rel (lo (if d then 22 else 21)) (tag x) (tag y)) : target n d x y := by
  cases x with
  | neg => exact (no_ground_links (if d then 22 else 21) (by cases d <;> decide) _ h).elim
  | _ => exact h

private theorem pair : ∀ i j : Point, Rel maximumMask i j ↔ i = 29 ∧ j = 46 := by
  unfold Rel
  decide +kernel

theorem upper {q : Property} {x y : U M} (h : extension n (property q) x y) :
    Rel (high (index q)) (tag x) (tag y) := by
  by_cases changed : varied (index q)
  · rw [extension,tag_property] at h
    rcases changed with eq | eq | eq | eq | eq | eq <;> rw [eq] at h ⊢
    · exact h
    · exact (show rangeEdge n x y from h).1
    · exact h
    · obtain ⟨rfl,rfl | rfl⟩ := (show maxEdge n x y from h)
      all_goals exact (pair _ _).mpr ⟨rfl,rfl⟩
    · exact tHigh n false h
    · exact tHigh n true h
  · rw [high,if_neg (by
      simp only [varied,not_or] at changed
      exact not_or.mpr ⟨changed.1,not_or.mpr ⟨changed.2.1,
        not_or.mpr ⟨changed.2.2.1,changed.2.2.2.1⟩⟩⟩)]
    exact rel_upper ((outside n changed _ _).mp h)

theorem lower {q : Property} {x y : U M} (notFacet : index q ≠ 14)
    (h : Rel (low (index q)) (tag x) (tag y)) : extension n (property q) x y := by
  by_cases changed : varied (index q)
  · rw [extension,tag_property]
    rcases changed with eq | eq | eq | eq | eq | eq <;> rw [eq] at h ⊢
    · exact h
    · have test : ∀ i j : Point, Rel (low 2) i j → Rel rangeMask i j ∧ ¬ (i = 17 ∧ j = 41) :=
        by unfold Rel; decide +kernel
      have e := test _ _ h
      change rangeEdge n x y
      exact ⟨e.1,by rintro rfl t rfl; exact (e.2 ⟨rfl,rfl⟩).elim⟩
    · exact h
    · exact ((by unfold Rel; decide +kernel : ∀ i j, ¬ Rel (low 17) i j) _ _ h).elim
    · exact tLow n false h
    · exact tLow n true h
  · rw [outside n changed]
    have e : low (index q) = lowerBound (index q) := by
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
    have both : ∀ k : Pred, ∀ a b : Point, (a = 46 ∧ b = 29 ∨ b = 46 ∧ a = 29) →
        (Rel (upperBound k) a b → Rel (lo k) a b) ∧
        (Rel (lo k) a b → Rel (lowerBound k) a b) := by
      rintro k a b (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> revert k <;> unfold Rel <;> decide +kernel
    by_cases special : i = 46 ∧ j = 29 ∨ j = 46 ∧ i = 29
    · obtain ⟨up,down⟩ := both p _ _ special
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

theorem on_sample (q : Property) (i j : Point) :
    extension n (property q) (left n i j) (left n j i) ↔ Rel (fixedPart (index q)) i j := by
  by_cases changed : varied (index q)
  · rw [extension,tag_property]
    rcases changed with eq | eq | eq | eq | eq | eq <;> rw [eq]
    · change Rel domainMask (tag _) (tag _) ↔ _
      rw [tag_left,tag_left]; rfl
    · change rangeEdge n _ _ ↔ _
      rw [rangeEdge,tag_left,tag_left]
      exact and_iff_left (by intro _ t; unfold left; split <;> nofun)
    · change Rel linkMask (tag _) (tag _) ↔ _
      rw [tag_left,tag_left]; rfl
    · change maxEdge n _ _ ↔ Rel maximumMask i j
      rw [pair]
      constructor
      · rintro ⟨a,b⟩
        have e := congrArg tag a
        rw [tag_left] at e
        refine ⟨e,?_⟩
        rcases b with b|b <;> have d := congrArg tag b <;> rw [tag_left] at d <;> exact d
      · rintro ⟨rfl,rfl⟩
        exact ⟨rfl,.inl rfl⟩
    · exact tSample n false _ _
    · exact tSample n true _ _
  · rw [outside n changed,oldPair]
    simp only [varied,not_or] at changed
    obtain ⟨a,b,c,d,_⟩ := changed
    rw [fixedPart,if_neg a,if_neg b,if_neg c,if_neg d]

#print axioms at_target
#print axioms maximum
#print axioms link
#print axioms typed
#print axioms on_sample
#print axioms upper
#print axioms lower

end L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole
