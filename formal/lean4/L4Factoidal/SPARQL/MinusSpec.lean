/-
SPARQL 1.1 Query Language §§18.3 and 18.5, Minus (21 March 2013).
https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#defn_algMinus

A solution mapping is a finite partial function. A multiset specifies
the multiplicity of every such function. Neither the ordering of rows
nor the order of bindings in one representation enters this definition.
-/
import L4Factoidal.SPARQL.BagSpec

namespace L4Factoidal.SPARQL.BagSpec

/-- The domains share a variable. A variable absent from both domains
does not witness overlap. -/
def Overlap (x y : Mapping) : Prop :=
  ∃ v, x.value v ≠ none ∧ y.value v ≠ none

/-- A single compatible mapping in the right support suffices, provided
it has a variable in common with the candidate from the left. -/
def Excluded (b : Bag) (x : Mapping) : Prop :=
  ∃ y, 0 < b.card y ∧ Compatible x y ∧ Overlap x y

/-- Every occurrence of a retained left mapping survives. -/
def Minus (a b result : Bag) : Prop :=
  ∀ x, (Excluded b x → result.card x = 0) ∧ (¬ Excluded b x → result.card x = a.card x)

namespace Minus
variable {a b c d r s : Bag}

theorem unique (h : Minus a b r) (k : Minus a b s) : r = s := by
  apply Bag.ext
  intro x
  by_cases rm : Excluded b x
  · exact ((h x).1 rm).trans ((k x).1 rm).symm
  · exact ((h x).2 rm).trans ((k x).2 rm).symm

theorem exists_result (a b : Bag) : ∃ r, Minus a b r := by
  classical
  let count := fun x => if Excluded b x then 0 else a.card x
  have finite : ∃ ms : List Mapping, ∀ x, 0 < count x → x ∈ ms := by
    obtain ⟨ms,support⟩ := a.finite
    refine ⟨ms, fun x h => support x ?_⟩
    unfold count at h
    split at h
    · contradiction
    · exact h
  exact ⟨⟨count,finite⟩, fun x => ⟨fun yes => if_pos yes, fun no => if_neg no⟩⟩

/-- Multiplicities on the right are observable only through support. -/
theorem right_support (h : Minus a b r) (same : ∀ y, 0 < b.card y ↔ 0 < c.card y) :
    Minus a c r := by
  have eq (x : Mapping) : Excluded b x ↔ Excluded c x := by simp only [Excluded, same]
  intro x
  rw [← eq]
  exact h x

theorem disjoint_domains (h : Minus a b r)
    (apart : ∀ x y, 0 < a.card x → 0 < b.card y → ¬ Overlap x y) : r = a := by
  apply Bag.ext
  intro x
  by_cases rm : Excluded b x
  · rw [(h x).1 rm]
    obtain ⟨y,hy,_,ov⟩ := rm
    exact (Nat.eq_zero_of_not_pos fun pos => apart x y pos hy ov).symm
  · exact (h x).2 rm

/-- Even A MINUS A preserves every copy of the empty mapping. All
nonempty mappings are removed, since each is compatible with itself. -/
theorem self_empty (h : Minus a a r) (x : Mapping) (empty : ∀ v, x.value v = none) :
    r.card x = a.card x := by
  apply (h x).2
  rintro ⟨_,_,_,v,hv,_⟩
  exact hv (empty v)

theorem self_nonempty (h : Minus a a r) (x : Mapping) {v : String}
    (bound : x.value v ≠ none) : r.card x = 0 := by
  by_cases pos : 0 < a.card x
  · exact (h x).1 ⟨x,pos,fun _ _ _ hf hg => Option.some.inj (hf.symm.trans hg),v,bound,bound⟩
  · by_cases rm : Excluded a x
    · exact (h x).1 rm
    · exact ((h x).2 rm).trans (Nat.eq_zero_of_not_pos pos)

/-- Consecutive MINUS operations can combine their right inputs by
multiset union. The surviving multiplicities still come from a. -/
theorem right_union (hu : Union b c d) (hb : Minus a b r) (hc : Minus r c s) :
    Minus a d s := by
  intro x
  have either : Excluded d x ↔ Excluded b x ∨ Excluded c x := by
    constructor
    · rintro ⟨y,hy,compat,ov⟩
      rw [hu] at hy
      by_cases pos : 0 < b.card y
      · exact .inl ⟨y,pos,compat,ov⟩
      · exact .inr ⟨y,by omega,compat,ov⟩
    · rintro (⟨y,hy,compat,ov⟩ | ⟨y,hy,compat,ov⟩) <;>
        exact ⟨y,by rw [hu]; omega,compat,ov⟩
  rw [either]
  constructor
  · intro rm
    by_cases inC : Excluded c x
    · exact (hc x).1 inC
    · exact ((hc x).2 inC).trans ((hb x).1 (rm.resolve_right inC))
  · intro keep
    exact ((hc x).2 fun k => keep (.inr k)).trans ((hb x).2 fun k => keep (.inl k))

#print axioms unique
#print axioms exists_result
#print axioms right_support
#print axioms disjoint_domains
#print axioms self_empty
#print axioms self_nonempty
#print axioms right_union
end Minus
end L4Factoidal.SPARQL.BagSpec
