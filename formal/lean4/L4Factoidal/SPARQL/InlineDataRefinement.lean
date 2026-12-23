/-
Client of the SPARQL InlineData specification. The evaluator prepends
bindings as it visits columns. We prove it never shadows a key on
well-formed input and counts every occurrence of a row.
-/
import L4Factoidal.SPARQL.BagRefinement
import L4Factoidal.SPARQL.InlineData

namespace L4Factoidal.SPARQL.BagRefinement

open L4Factoidal.RDF
open BagSpec
open scoped Classical

private theorem zipBindings_correct (vars : List String) (row : List (Option Term))
    (nd : vars.Nodup) (width : row.length = vars.length)
    (acc : Binding) (ok : (acc.map Prod.fst).Nodup)
    (fresh : ∀ v ∈ vars, v ∉ acc.map Prod.fst) :
    ((zipBindings vars row acc).map Prod.fst).Nodup ∧
    ∀ v t, AlgebraSpec.sval v (zipBindings vars row acc) = some t ↔
      AlgebraSpec.sval v acc = some t ∨ (v, some t) ∈ vars.zip row := by
  induction vars generalizing row acc with
  | nil => exact ⟨ok, by simp [zipBindings]⟩
  | cons x xs ih =>
    cases row with
    | nil => simp at width
    | cons cell cells =>
      obtain ⟨hx, nd⟩ := List.nodup_cons.mp nd
      have tail := fun v hv => fresh v (List.mem_cons_of_mem x hv)
      have miss := fresh x List.mem_cons_self
      cases cell with
      | none =>
        obtain ⟨good, h⟩ := ih cells nd (Nat.succ.inj width) acc ok tail
        exact ⟨good, fun v t => by simp [zipBindings, h v t]⟩
      | some u =>
        have disj : ∀ v ∈ xs, v ∉ (acc.bind x u).map Prod.fst := by
          intro v hv
          have ne : v ≠ x := fun eq => hx (eq ▸ hv)
          simp [Binding.bind, ne, tail v hv]
        obtain ⟨good, h⟩ := ih cells nd (Nat.succ.inj width) (acc.bind x u)
          (List.nodup_cons.mpr ⟨miss, ok⟩) disj
        refine ⟨good, fun v t => ?_⟩
        rw [zipBindings, h]
        by_cases eq : v = x
        · subst v
          rw [AlgebraSpec.sval_none_outside_dom x acc miss]
          simp [Binding.bind, AlgebraSpec.sval, eq_comm]
        · simp [Binding.bind, AlgebraSpec.sval, List.lookup, beq_eq_false_iff_ne.mpr eq, eq]

theorem values_row (vars : List String) (row : List (Option Term))
    (nd : vars.Nodup) (width : row.length = vars.length) :
    AlgebraSpec.smapWf (zipBindings vars row Binding.empty) = true ∧
    RowDenotes vars row (mapping (zipBindings vars row Binding.empty)) := by
  obtain ⟨good, h⟩ := zipBindings_correct vars row nd width Binding.empty .nil (by simp [Binding.empty])
  refine ⟨(smapWf_iff _).mpr good, fun v t => ?_⟩
  exact (h v t).trans (or_iff_right (by simp [AlgebraSpec.sval, Binding.empty]))

theorem values_ok (vars : List String) (rows : List (List (Option Term)))
    (nd : vars.Nodup) (width : ∀ r ∈ rows, r.length = vars.length) :
    RowsOK (evalValues vars rows) := by
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  exact (values_row vars r nd (width r hr)).1

theorem values_spec (vars : List String) (rows : List (List (Option Term)))
    (nd : vars.Nodup) (width : ∀ r ∈ rows, r.length = vars.length) :
    InlineData vars rows (bag (evalValues vars rows)) := by
  refine ⟨nd, width, fun μ => ?_⟩
  change ((evalValues vars rows).map mapping).count μ = _
  rw [evalValues, List.count_eq_countP, List.countP_map, List.countP_map]
  apply List.countP_congr
  intro r hr
  have h := (values_row vars r nd (width r hr)).2
  simp only [Function.comp_apply, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun eq => eq ▸ h, h.unique⟩

#print axioms values_row
#print axioms values_ok
#print axioms values_spec

end L4Factoidal.SPARQL.BagRefinement
