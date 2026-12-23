/-
OWL 2 RDF-Based Semantics (2012), §5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Bounds for the modified relations. A single nonzero integer replaces
point 46 on the pairs where that point participates in a restriction.
The upper bounds hold for all resources. No lower bound is needed
for a modified predicate because its only proper subproperty is empty.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
variable {M : Family} (n : Numbers M)

open RL
set_option maxHeartbeats 800000

def varied (p : Pred) :=
  p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 7 ∨ p = 15 ∨ p = 17 ∨ p = 21 ∨ p = 22 ∨
  p = 32 ∨ p = 33 ∨ p = 34
instance (p : Pred) : Decidable (varied p) := by unfold varied; infer_instance

def fixedPart (p : Pred) : Nat :=
  if p = 0 then lo 0 ^^^ bit 15 35 else
  if p = 1 then domainMask else if p = 2 then rangeMask else
  if p = 7 then disjointMask else if p = 15 then linkMask else
  if p = 17 then bit 30 46 else if p = 32 then allMask else
  if p = 33 then someMask else if p = 34 then bit 29 46 else lo p

def high (p : Pred) : Nat :=
  if varied p ∧ p ≠ 21 ∧ p ≠ 22 then fixedPart p else upperBound p

def low (p : Pred) : Nat := if varied p then 0 else lowerBound p

noncomputable def left (i j : Point) : U M :=
  if i = 46 ∧ (j = 29 ∨ j = 30) then .value n.pos.choose else .base i

/-- Model invariant.
Says: the sample chooses a representative projecting to the original point.
Does not say: representatives are independent of the other endpoint. -/
@[simp] theorem tag_left (i j : Point) : tag (left n i j) = i := by
  rw [left]
  split
  · exact (show i = 46 ∧ (j = 29 ∨ j = 30) by assumption).1.symm
  · rfl

/-- Model invariant.
Says: unmodified predicates keep their extensions.
Does not say: every predicate name keeps its denotation. -/
theorem outside {q : Property} (h : ¬ varied (index q)) (x y : U M) :
    extension n (property q) x y ↔ rel q x y := by
  have same : relation (M := M) (property q) x y = rel q x y :=
    propext (property_edge (fun _ => nil) q x y)
  have eq (p : Pred) : pp (index q) = pp p ↔ index q = p :=
    ⟨pp_injective,congrArg pp⟩
  simp only [varied,not_or] at h
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k⟩ := h
  simp only [extension,replaceRow,tag_property,same,eq,a,b,c,d,e,f,g,h,i,j,k,if_false]

/-- Model invariant.
Says: a generated target edge tests absence in the modified extension.
Does not say: unasserted pairs are necessarily absent. -/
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


private theorem bit_iff (a b i j : Point) :
    Rel (bit a.val b.val) i j ↔ i = a ∧ j = b := by
  simp only [Rel,bit,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,
    decide_eq_true_eq,Fin.ext_iff]
  unfold width
  omega

private theorem typeMask (i j : Point) :
    Rel (fixedPart 0) i j ↔ Rel (lo 0) i j ∧ ¬ (i = 15 ∧ j = 35) := by
  change Rel (lo 0 ^^^ bit (15 : Point).val (35 : Point).val) i j ↔ _
  have pair := bit_iff 15 35 i j
  unfold Rel at pair ⊢
  rw [Nat.testBit_xor]
  by_cases h : i = 15 ∧ j = 35
  · rcases h with ⟨rfl,rfl⟩
    decide +kernel
  · rw [Bool.eq_false_iff.mpr (fun e => h (pair.mp e)),Bool.xor_false]
    exact (and_iff_left h).symm

/-- Model invariant.
Says: every true pair projects to the indicated upper bound.
Does not say: all preimages of an upper bound pair are true. -/
theorem upper {q : Property} {x y : U M} (h : extension n (property q) x y) :
    Rel (high (index q)) (tag x) (tag y) := by
  by_cases changed : varied (index q)
  · rw [extension,tag_property] at h
    rcases changed with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq <;> rw [eq] at h ⊢
    · exact (typeMask _ _).mpr ⟨project_type (show classify x y from h).1,(show classify x y from h).2⟩
    · exact h
    · exact (show rangeEdge n x y from h).1
    · exact h
    · exact h
    · obtain ⟨rfl,_,rfl,_⟩ := (show boundEdge n true x y from h)
      exact (bit_iff 30 46 _ _).mpr ⟨rfl,rfl⟩
    · exact tHigh n false h
    · exact tHigh n true h
    · exact h
    · exact h
    · obtain ⟨rfl,_,rfl,_⟩ := (show boundEdge n false x y from h)
      exact (bit_iff 29 46 _ _).mpr ⟨rfl,rfl⟩
  rw [high,if_neg (fun h => changed h.1)]
  exact rel_upper ((outside n changed _ _).mp h)

/-- Model invariant.
Says: each lower bound pair on a non-facet row lifts to every preimage.
Does not say: all true pairs are detectable by the lower bounds. -/
theorem lower {q : Property} {x y : U M} (notFacet : index q ≠ 14)
    (h : Rel (low (index q)) (tag x) (tag y)) : extension n (property q) x y := by
  rw [low] at h
  split at h
  · simp [Rel] at h
  rw [outside n (by assumption)]
  cases q with
  | inl => exact edge_lower h
  | inr => exact (notFacet rfl).elim

/-- Since the substituted source or object does not have a datatype
as the other endpoint, no representative can lie on a removed pair. -/
private theorem oldPair (q : Property) (i j : Point) :
    rel q (left n i j) (left n j i) ↔ Rel (lo (index q)) i j := by
  cases q with
  | inr f =>
    change facetEdge _ _ _ ↔ _
    have ne : left n i j ≠ .facet f := by unfold left; split <;> nofun
    rw [facetEdge,and_iff_right ne,member,tag_left]
    exact (data_iff i j).symm
  | inl p =>
    by_cases special : i = 46 ∧ (j = 29 ∨ j = 30) ∨ j = 46 ∧ (i = 29 ∨ i = 30)
    · have both : ∀ k : Pred, ∀ a b : Point,
          (a = 46 ∧ (b = 29 ∨ b = 30) ∨ b = 46 ∧ (a = 29 ∨ a = 30)) →
          (Rel (upperBound k) a b → Rel (lo k) a b) ∧
          (Rel (lo k) a b → Rel (lowerBound k) a b) := by
        rintro k a b (⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩) <;> revert k <;> unfold Rel <;> decide +kernel
      obtain ⟨up,down⟩ := both p i j special
      constructor
      · intro hit
        have hh := edge_upper (p := p) hit
        rw [tag_left,tag_left] at hh
        exact up hh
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

private theorem numberSample (b : Bool) (i j : Point) :
    boundEdge n b (left n i j) (left n j i) ↔
      Rel (bit (cc (source b)).val (46 : Point).val) i j := by
  rw [bit_iff]
  constructor
  · rintro ⟨s,_,t,_⟩
    exact ⟨(tag_left n i j).symm.trans (congrArg tag s),
      (tag_left n j i).symm.trans (congrArg tag t)⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨_,pos,_,ne,_⟩ := n.pos.choose_spec
    cases b <;> exact ⟨rfl,_,rfl,pos,fun _ => ne⟩

/-- Model invariant.
Says: the representative pairs realise exactly the finite table.
Does not say: the interpretation has a finite resource domain. -/
theorem on_sample (q : Property) (i j : Point) :
    extension n (property q) (left n i j) (left n j i) ↔ Rel (fixedPart (index q)) i j := by
  by_cases changed : varied (index q)
  · rw [extension,tag_property]
    rcases changed with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq <;> rw [eq]
    · change classify _ _ ↔ _
      rw [classify,typeMask,tag_left,tag_left]
      have sample := oldPair n (.inl 0) i j
      exact and_congr ((type_edge ..).symm.trans sample) Iff.rfl
    · change Rel domainMask (tag _) (tag _) ↔ _
      rw [tag_left,tag_left];rfl
    · change rangeEdge n _ _ ↔ _
      rw [rangeEdge,tag_left,tag_left]
      exact and_iff_left (by intro _ _ _ h; unfold left at h; split at h <;> contradiction)
    · change Rel disjointMask (tag _) (tag _) ↔ _
      rw [tag_left,tag_left];rfl
    · change Rel linkMask (tag _) (tag _) ↔ _
      rw [tag_left,tag_left];rfl
    · exact numberSample n true i j
    · exact tSample n false _ _
    · exact tSample n true _ _
    · change Rel allMask (tag _) (tag _) ↔ _
      rw [tag_left,tag_left];rfl
    · change Rel someMask (tag _) (tag _) ↔ _
      rw [tag_left,tag_left];rfl
    · exact numberSample n false i j
  rw [outside n changed,oldPair]
  simp only [varied,not_or] at changed
  obtain ⟨a,b,c,d,e,f,_,_,g,h,k⟩ := changed
  simp only [fixedPart,a,b,c,d,e,f,g,h,k,if_false]

#print axioms tag_left
#print axioms outside
#print axioms at_target
#print axioms on_sample
#print axioms upper
#print axioms lower

end L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
