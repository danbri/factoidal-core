/-
An alternative witness for OWL 2 RDF-Based Semantics §§4–5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Retain the carrier and every class extension of Expanded. Move the
restriction link from (Thing, topObjectProperty) to a restriction on
bottomObjectProperty. A hasValue restriction on this relation is
empty. A universal restriction on it holds of every individual.
The change also affects range statements and negative assertions,
including nested negative assertions at either endpoint.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Interpretation
import L4Factoidal.OWL.RdfBased.Model.Expanded.Bounds

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRole
open L4Factoidal.RDF RL

variable {M : Family}

/-- Replace the range row of property 15 by the classes containing
the empty property. The other rows retain their original values. -/
def rangeMask : Nat :=
  (lo 2 ^^^ (1 <<< (15 * width + 38))) |||
    ((2^31 ||| 2^32 ||| 2^34 ||| 2^35 ||| 2^37 ||| 2^39) <<< (15 * width))

/-- Two choices of interpretation. Neither is a semantic option of OWL. -/
inductive Mode where
  | value
  | universal
  deriving DecidableEq

def source : Mode → Kind
  | .value => 5
  | .universal => 4

variable (k : Mode)

def linkMask (k : Mode) : Nat := 1 <<< ((cc (source k)).val * width + 24)

def fixedPart (k : Mode) (p : Pred) : Nat :=
  if p = 2 then rangeMask else if p = 15 then linkMask k else lo p

def varied (p : Pred) := p = 2 ∨ p = 15 ∨ p = 21
instance (p : Pred) : Decidable (varied p) := by unfold varied; infer_instance

def high (k : Mode) (p : Pred) : Nat :=
  if p = 2 ∨ p = 15 then fixedPart k p else upperBound p

def low (k : Mode) (p : Pred) : Nat :=
  if varied p then fixedPart k p else lowerBound p

/-- Negative individual targets refer to the modified relation,
including when the assertion property is owl:targetIndividual. -/
def target (k : Mode) : U M → U M → Prop
  | .neg a q b v, y => v = false ∧ y = b ∧ ¬
      (if index q = 21 then target k a b else
       if index q = 2 ∨ index q = 15 then Rel (fixedPart k (index q)) (tag a) (tag b)
       else rel q a b)
  | x, y => Rel (lo 21) (tag x) (tag y)
termination_by structural x => x

def extension (k : Mode) (r x y : U M) : Prop :=
  if tag r = pp 21 then target k x y else
  if tag r = pp 2 then Rel rangeMask (tag x) (tag y) else
  if tag r = pp 15 then Rel (linkMask k) (tag x) (tag y) else relation r x y

theorem outside {q : Property} (h : ¬ varied (index q)) (x y : U M) :
    extension k (property q) x y ↔ rel q x y := by
  have ne (p : Pred) (hp : index q ≠ p) : pp (index q) ≠ pp p :=
    fun eq => hp (pp_injective eq)
  simp only [varied,not_or] at h
  rw [extension,tag_property,if_neg (ne _ h.2.2),if_neg (ne _ h.1),if_neg (ne _ h.2.1)]
  exact property_edge (fun _ => nil) q x y

theorem at_target (a : U M) (q : Property) (b : U M) (v : Bool) (y : U M) :
    target k (.neg a q b v) y ↔ v = false ∧ y = b ∧ ¬ extension k (property q) a b := by
  rw [target]
  by_cases changed : varied (index q)
  · rcases changed with eq | eq | eq <;> rw [extension,tag_property,eq] <;> rfl
  · rw [outside k changed]
    simp only [varied,not_or] at changed
    rw [if_neg changed.2.2,if_neg (not_or.mpr ⟨changed.1,changed.2.1⟩)]

private theorem target_sample (x y : Point) :
    target k (M := M) (.base x) (.base y) ↔ Rel (lo 21) x y := Iff.rfl

theorem on_sample (q : Property) (x y : Point) :
    extension k (M := M) (property q) (.base x) (.base y) ↔ Rel (fixedPart k (index q)) x y := by
  by_cases changed : varied (index q)
  · rw [extension,tag_property]
    rcases changed with eq | eq | eq <;> rw [eq]
    · exact Iff.rfl
    · exact Iff.rfl
    · exact target_sample k x y
  · rw [outside k changed,rel_sample,fixedPart]
    simp only [varied,not_or] at changed
    rw [if_neg changed.1,if_neg changed.2.1]

private theorem target_high {x y : U M} (h : target k x y) :
    Rel (upperBound 21) (tag x) (tag y) := by
  cases x with
  | neg => exact (by unfold Rel; decide +kernel :
      ∀ j : Point, Rel (upperBound 21) 64 j) (tag y)
  | _ => exact large 21 _ _ (below_at (includes 21) _ h)

private theorem target_low {x y : U M} (h : Rel (lo 21) (tag x) (tag y)) :
    target k x y := by
  cases x with
  | neg => exact (no_ground_links 21 (by decide) _ h).elim
  | _ => exact h

theorem upper {q : Property} {x y : U M} (h : extension k (property q) x y) :
    Rel (high k (index q)) (tag x) (tag y) := by
  by_cases changed : varied (index q)
  · rw [extension,tag_property] at h
    rcases changed with eq | eq | eq <;> rw [eq] at h ⊢
    · exact h
    · exact h
    · exact target_high k h
  · rw [high,if_neg (fun h => changed (h.imp_right Or.inl))]
    exact rel_upper ((outside k changed _ _).mp h)

theorem lower {q : Property} {x y : U M} (notFacet : index q ≠ 14)
    (h : Rel (low k (index q)) (tag x) (tag y)) : extension k (property q) x y := by
  by_cases changed : varied (index q)
  · rw [extension,tag_property]
    rcases changed with eq | eq | eq <;> rw [eq] at h ⊢
    · exact h
    · exact h
    · exact target_low k h
  · rw [outside k changed]
    rw [low,if_neg changed] at h
    cases q with
    | inl => exact edge_lower h
    | inr => exact (notFacet rfl).elim

theorem link (x y : U M) : extension k (prop 15) x y ↔ x = cls (source k) ∧ y = prop 24 := by
  change Rel (linkMask k) (tag x) (tag y) ↔ _
  have pair : ∀ i j : Point, Rel (linkMask k) i j ↔ i = cc (source k) ∧ j = pp 24 := by
    unfold Rel
    cases k <;> decide +kernel
  rw [pair]
  exact ⟨fun ⟨a,b⟩ => ⟨pin a (a.symm ▸ (by cases k <;> decide : dup (cc (source k)) = false)),
    pin b (b.symm ▸ (by decide : dup (pp 24) = false))⟩,by rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩⟩

#print axioms at_target
#print axioms on_sample
#print axioms upper
#print axioms lower
#print axioms link
end L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRole
