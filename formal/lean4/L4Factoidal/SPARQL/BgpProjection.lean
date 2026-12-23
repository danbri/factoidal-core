/-
SPARQL 1.1 §18.3.1 and 1.2 draft §§18.3.2.2 and 18.4.1.
https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#BGPsparql
https://www.w3.org/TR/2026/WD-sparql12-query-20261222/#replaceBlankNodes

One basic graph pattern, before solution modifiers. Compare its
1.1 multiplicities with projection of the extended 1.2 mappings.
-/
import L4Factoidal.SPARQL.BgpExtension
import L4Factoidal.SPARQL.BgpRange
import L4Factoidal.RDF.FreshScope

namespace L4Factoidal.SPARQL.BgpSpec.Replacement
open L4Factoidal.RDF BagSpec Semantics

/-- A single choice for the whole query, including names used only
in expressions, projection and other graph patterns. This requires
the caller to supply a bound covering every source variable. -/
theorem exists_fresh (names : String → Prop)
    (bound : ∃ xs : List String, ∀ v, names v → v ∈ xs) :
    ∃ f, (∀ x y : BNodeId, f x = f y → x = y) ∧
      (∀ b, ¬ names (f b)) ∧
      ∀ ps : PatternSet, (∀ p ∈ ps, ∀ v, p.usesVar v → names v) → Fresh f ps := by
  obtain ⟨f,hf,h⟩ := exists_fresh_bnodes names bound
  exact ⟨f,hf,h,fun _ covers => ⟨hf,fun x p hp var => h x (covers p hp _ var)⟩⟩

/-- Keep every visible variable. The choice of fresh names leaves
all original variables outside its image. -/
def Projects (fresh : BNodeId → String) (ν μ : Mapping) : Prop :=
  (∀ b, μ.value (fresh b) = none) ∧
  ∀ v, (∀ b, fresh b ≠ v) → ν.value v = μ.value v

/-- Sum over distinct extended solutions with their full
multiplicities. In this application each contributing weight is one. -/
def Projection (fresh : BNodeId → String) (extended visible : Bag) : Prop :=
  ∀ μ, SumOver (fun ν => 0 < extended.card ν ∧ Projects fresh ν μ)
    extended.card (visible.card μ)

variable {fresh : BNodeId → String} {ps : PatternSet} {g : GraphDen}
    {visible extended : Bag}

private theorem absent (hf : Fresh fresh ps) {μ : Mapping} {σ : Assignment}
    (h : Witness ps g μ σ) (b : BNodeId) : μ.value (fresh b) = none := by
  cases eq : μ.value (fresh b) with
  | none => rfl
  | some t =>
    obtain ⟨p,hp,v⟩ := (h.1 _).mp (by simp [eq] : (μ.value (fresh b)).isSome = true)
    exact (hf.2 b p hp v).elim

/-- Each hidden assignment gives exactly one extended row and
conversely. Equality holds for every visible mapping, including those
which cannot occur. No particular order or encoding of names is used. -/
theorem projection (hf : Fresh fresh ps)
    (finite : ∃ xs : List Pattern, ∀ p ∈ ps, p ∈ xs)
    (old : Answers ps g visible) (draft : Answers (translate fresh ps) g extended) :
    Projection fresh extended visible := by
  intro μ
  let index (ν : Mapping) := 0 < extended.card ν ∧ Projects fresh ν μ
  let extract (ν : Mapping) : Assignment := fun b => ν.value (fresh b)
  have joined (ν : Mapping) (ok : index ν) : Extends fresh μ (extract ν) ν :=
    ⟨fun _ => rfl,ok.2.2⟩
  have unit (ν : Mapping) (ok : index ν) :
      Witness (translate fresh ps) g ν (fun _ => none) ∧ extended.card ν = 1 := by
    rcases draft.blank_free (blank_free fresh ps) ν with h | bad
    · exact h
    · exact (Nat.ne_of_gt ok.1 bad.2).elim
  obtain ⟨sup,bound⟩ := extended.finite
  obtain ⟨_,vs,nd,mem,_⟩ := SumOver.exists_sum (index := index) extended.card
    ⟨sup,fun ν h => bound ν h.1⟩
  refine ⟨vs,nd,mem,(old μ).unique ⟨vs.map extract,?_,?_,?_⟩⟩
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp nd)
    intro x y hx hy ne same
    have tx := joined x ((mem x).mp hx)
    have ty := joined y ((mem y).mp hy)
    rw [same] at tx
    exact ne (tx.unique ty)
  · intro σ
    constructor
    · intro member
      obtain ⟨ν,hν,rfl⟩ := List.mem_map.mp member
      have ok := (mem ν).mp hν
      exact (witness_iff hf ok.2.1 (joined ν ok)).mp (unit ν ok).1
    · intro h
      obtain ⟨ν,ext⟩ := extend hf finite h
      have clear := absent hf h
      have yes := (witness_iff hf clear ext).mpr h
      have pos := (draft.card_pos_iff ν).mpr ⟨_,yes⟩
      exact List.mem_map.mpr ⟨ν,(mem ν).mpr ⟨pos,clear,ext.2⟩,funext ext.1⟩
  · rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun ν h => (unit ν ((mem ν).mp h)).2)

#print axioms exists_fresh
#print axioms projection
end L4Factoidal.SPARQL.BgpSpec.Replacement
