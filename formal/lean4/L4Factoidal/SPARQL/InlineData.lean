/-
VALUES in SPARQL Query §10.2. The translation to a multiset is in the
InlineData clause of Translate Graph Patterns.
1.1 Recommendation §§18.2.2.6, 18.5
https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#data-block
1.2 Working Draft §§18.3.2.7, 18.6, 19.7
https://www.w3.org/TR/2026/WD-sparql12-query-20261222/#data-block

Inputs are already parsed, with terms from the selected edition's
DataBlockValue grammar. Distinct variables and exact row widths are
explicit conditions here. The 1.2 draft spells them out in §19.7.
For 1.1 we make no claim about malformed inputs. A single-variable
block has one column, including when some cells are UNDEF.
-/
import L4Factoidal.SPARQL.BagSpec

namespace L4Factoidal.SPARQL.BagSpec

open L4Factoidal.RDF
open scoped Classical

/-- For a block of the right shape, the graph of the partial function
consists of exactly the defined cells paired with their column names.
An UNDEF cell occupies its column and contributes no binding. -/
def RowDenotes (vars : List String) (row : List (Option Term)) (μ : Mapping) : Prop :=
  ∀ v t, μ.value v = some t ↔ (v, some t) ∈ vars.zip row

theorem RowDenotes.unique {vars row} {μ ν : Mapping}
    (h : RowDenotes vars row μ) (k : RowDenotes vars row ν) : μ = ν := by
  apply Mapping.ext
  intro v
  have same (t : Term) := (h v t).trans (k v t).symm
  cases hμ : μ.value v with
  | some t => exact ((same t).mp hμ).symm
  | none =>
    cases hν : ν.value v with
    | none => rfl
    | some t => exact hμ.symm.trans ((same t).mpr hν)

theorem RowDenotes.exists (vars : List String) (row : List (Option Term))
    (nd : vars.Nodup) (width : row.length = vars.length) :
    ∃ μ, RowDenotes vars row μ := by
  induction vars generalizing row with
  | nil =>
    exact ⟨⟨fun _ => none, [], by simp⟩, by simp [RowDenotes]⟩
  | cons x xs ih =>
    cases row with
    | nil => simp at width
    | cons cell cells =>
      obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nd
      obtain ⟨μ, h⟩ := ih cells nd (Nat.succ.inj width)
      obtain ⟨vs, cover⟩ := μ.finite
      refine ⟨⟨fun v => if v = x then cell else μ.value v, x :: vs, ?_⟩, ?_⟩
      · intro v bound
        by_cases eq : v = x
        · exact List.mem_cons.mpr (.inl eq)
        · exact List.mem_cons_of_mem _ (cover v (by simpa [eq] using bound))
      · intro v t
        by_cases eq : v = x
        · subst v
          have absent : (x, some t) ∉ xs.zip cells := fun h => fresh (List.of_mem_zip h).1
          simp [absent, eq_comm]
        · simp [eq, h v t]

/-- Count row positions whose partial function is μ. Equal rows each
contribute one occurrence. No ordering is imposed on the result. -/
def InlineData (vars : List String) (rows : List (List (Option Term))) (a : Bag) : Prop :=
  vars.Nodup ∧ (∀ r ∈ rows, r.length = vars.length) ∧
  ∀ μ, a.card μ = rows.countP (fun row => decide (RowDenotes vars row μ))

theorem InlineData.unique {vars rows} {a b : Bag}
    (h : InlineData vars rows a) (k : InlineData vars rows b) : a = b :=
  Bag.ext fun μ => (h.2.2 μ).trans (k.2.2 μ).symm

theorem InlineData.exists (vars : List String) (rows : List (List (Option Term)))
    (nd : vars.Nodup) (width : ∀ r ∈ rows, r.length = vars.length) :
    ∃ a, InlineData vars rows a := by
  let card := fun μ => rows.countP (fun row => decide (RowDenotes vars row μ))
  refine ⟨⟨card, ?_⟩, nd, width, fun _ => rfl⟩
  have witness (r : {r // r ∈ rows}) := RowDenotes.exists vars r.val nd (width _ r.property)
  refine ⟨rows.attach.map (fun r => (witness r).choose), ?_⟩
  intro μ pos
  obtain ⟨r, mem, hit⟩ := List.countP_pos_iff.mp pos
  refine List.mem_map.mpr ⟨⟨r, mem⟩, List.mem_attach _ _, ?_⟩
  exact (witness ⟨r, mem⟩).choose_spec.unique (of_decide_eq_true hit)

theorem InlineData.perm {vars rows rows' a} (h : InlineData vars rows a)
    (p : List.Perm rows rows') : InlineData vars rows' a :=
  ⟨h.1, fun r hr => h.2.1 r (p.mem_iff.mpr hr),
    fun μ => (h.2.2 μ).trans (p.countP_eq _)⟩

#print axioms RowDenotes.unique
#print axioms RowDenotes.exists
#print axioms InlineData.unique
#print axioms InlineData.exists
#print axioms InlineData.perm

end L4Factoidal.SPARQL.BagSpec
