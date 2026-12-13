/-
SPARQL 1.1 Query Language, Recommendation 21 March 2013.
https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#defn_algJoin

§§18.3, 18.5. Finite solution mappings and multisets.
The variables are names. The terms are supplied by the shared RDF syntax.
The 1.1 reading presupposes that the input terms are in the 1.1 alphabet.
Neither the algebra evaluator nor its representation of bindings is imported.
-/
import L4Factoidal.RDF.Terms

namespace L4Factoidal.SPARQL.BagSpec

open L4Factoidal.RDF

/-- A solution mapping is a partial function with finite domain.
The finite bound is a proposition, so no choice of order is observable. -/
structure Mapping where
  value : String → Option Term
  finite : ∃ vs : List String, ∀ v, value v ≠ none → v ∈ vs

@[ext] theorem Mapping.ext {x y : Mapping} (h : ∀ v, x.value v = y.value v) : x = y := by
  cases x
  cases y
  congr
  exact funext h

/-- Agreement on the intersection of the domains. -/
def Compatible (x y : Mapping) : Prop :=
  ∀ v a b, x.value v = some a → y.value v = some b → a = b

/-- The graph of the resulting partial function is exactly the union of
the graphs of the inputs. In particular a variable absent from both stays
absent. -/
def Merge (x y z : Mapping) : Prop :=
  ∀ v t, z.value v = some t ↔ x.value v = some t ∨ y.value v = some t

theorem Merge.unique {x y z z' : Mapping} (h : Merge x y z) (h' : Merge x y z') : z = z' := by
  apply Mapping.ext
  intro v
  have same (t : Term) := (h v t).trans (h' v t).symm
  cases hz : z.value v with
  | some t => exact ((same t).mp hz).symm
  | none =>
    cases hz' : z'.value v with
    | none => rfl
    | some t => exact hz.symm.trans ((same t).mpr hz')

/-- Finite support, with the cardinality of each mapping as the only
observable. Zero means absence. -/
structure Bag where
  card : Mapping → Nat
  finite : ∃ ms : List Mapping, ∀ m, 0 < card m → m ∈ ms

@[ext] theorem Bag.ext {a b : Bag} (h : ∀ m, a.card m = b.card m) : a = b := by
  cases a
  cases b
  congr
  exact funext h

/-- The finite sum over a set, using any enumeration of its members
without repetitions. The predicate provides the entire index set. -/
def SumOver {α : Type} (index : α → Prop) (weight : α → Nat) (n : Nat) : Prop :=
  ∃ xs : List α, xs.Nodup ∧ (∀ x, x ∈ xs ↔ index x) ∧ n = (xs.map weight).sum

private theorem perm_sum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons, Nat.add_left_comm]
  | trans _ _ ih ih' => exact ih.trans ih'

theorem SumOver.unique {α : Type} {index : α → Prop} {weight : α → Nat} {n k : Nat}
    (h : SumOver index weight n) (h' : SumOver index weight k) : n = k := by
  obtain ⟨xs, nx, hx, rfl⟩ := h
  obtain ⟨ys, ny, hy, rfl⟩ := h'
  have perm := (List.perm_ext_iff_of_nodup nx ny).mpr fun x => (hx x).trans (hy x).symm
  exact perm_sum (perm.map weight)

/-- §18.5 Join. For each output μ, sum the product of cardinalities over
all distinct compatible input pairs whose merge is μ. Distinct pairs can
contribute to the same output. -/
def Join (a b result : Bag) : Prop :=
  ∀ μ, SumOver
    (fun p : Mapping × Mapping =>
      0 < a.card p.1 ∧ 0 < b.card p.2 ∧ Compatible p.1 p.2 ∧ Merge p.1 p.2 μ)
    (fun p => a.card p.1 * b.card p.2)
    (result.card μ)

theorem Join.unique {a b c d : Bag} (h : Join a b c) (k : Join a b d) : c = d :=
  Bag.ext fun m => (h m).unique (k m)

/-- Swapping the two inputs preserves the output bag. Each contributing
pair swaps its coordinates and retains its weight. -/
theorem Join.comm {a b c : Bag} (h : Join a b c) : Join b a c := by
  intro μ
  obtain ⟨ps, nd, mem, card⟩ := h μ
  refine ⟨ps.map Prod.swap, ?_, ?_, ?_⟩
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply (List.nodup_iff_pairwise_ne.mp nd).imp
    intro p q ne eq
    exact ne (by simpa using congrArg Prod.swap eq)
  · intro p
    have swapped : p ∈ ps.map Prod.swap ↔ p.swap ∈ ps := by
      constructor
      · intro hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        simpa using hq
      · exact fun hp => List.mem_map.mpr ⟨p.swap, hp, by simp⟩
    rw [swapped, mem]
    constructor <;> rintro ⟨hx, hy, hc, hm⟩ <;>
      exact ⟨hy, hx, fun v s t hs ht => (hc v t s ht hs).symm,
        fun v t => (hm v t).trans or_comm⟩
  · rw [card, List.map_map]
    apply congrArg List.sum
    exact List.map_congr_left fun _ _ => Nat.mul_comm _ _

/-- Multiset union adds the input cardinalities. -/
def Union (a b result : Bag) : Prop :=
  ∀ μ, result.card μ = a.card μ + b.card μ

#print axioms Mapping.ext
#print axioms Bag.ext
#print axioms Merge.unique
#print axioms Join.unique
#print axioms Join.comm

end L4Factoidal.SPARQL.BagSpec
