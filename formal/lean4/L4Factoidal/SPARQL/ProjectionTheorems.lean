/- The projected header is query metadata, independent of the graph and
evaluation environment. This fixes the old output-derived header without
changing solution mappings or their evaluation. Scope follows §18.2.1. -/
import L4Factoidal.SPARQL.Query
import L4Factoidal.SPARQL.AlgebraSpec

namespace L4Factoidal.SPARQL

open L4Factoidal.RDF

theorem evalSelect_header (env : EvalEnv) (dataset : Dataset) (query : Query) :
    (evalSelect env dataset query).1 = query.projectedVars := by
  cases query with
  | mk form dataset pattern group having modifier values base => cases form <;> rfl

theorem evalSelect_header_independent (query : Query) (env₁ env₂ : EvalEnv)
    (dataset₁ dataset₂ : Dataset) :
    (evalSelect env₁ dataset₁ query).1 = (evalSelect env₂ dataset₂ query).1 := by
  rw [evalSelect_header, evalSelect_header]

theorem projectedVars_explicit (items : List SelectItem) (dataset : List DatasetClause)
    (pattern : QueryPattern) (group : Option (List GroupCondition)) (having : List Expr)
    (modifier : SolutionModifier) (values : Option (List Binding)) (base : Option String) :
    (Query.mk (.select (.vars items)) dataset pattern group having modifier values base).projectedVars =
      selectItemVars items := rfl

private theorem eraseDups_nodup (names : List String) : names.eraseDups.Nodup := by
  match names with
  | [] => simp
  | name :: rest =>
      rw [List.eraseDups_cons, List.nodup_cons]
      constructor
      · simp
      · exact eraseDups_nodup (rest.filter fun other => !other == name)
termination_by names.length
decreasing_by
  have := List.length_filter_le (fun other => !other == name) rest
  simp only [List.length_cons]
  omega

theorem projectedVars_star_nodup (dataset : List DatasetClause) (pattern : QueryPattern)
    (group : Option (List GroupCondition)) (having : List Expr) (modifier : SolutionModifier)
    (values : Option (List Binding)) (base : Option String) :
    (Query.mk (.select .all) dataset pattern group having modifier values base).projectedVars.Nodup := by
  exact eraseDups_nodup _

#print axioms evalSelect_header_independent
#print axioms projectedVars_star_nodup

/-! ## Project in the sequence, bag and set semantics

The supplied sequence is the one after ordering, so each proof applies
to any ordering of ties. The finaliser theorem identifies the projection
stage before DISTINCT, REDUCED or slicing. -/

open AlgebraSpec (IsProj ProjectSeq projectCardSpec Occurs InProject sval mult)

/-- Restrict exactly once, preserving absence for unbound projected names. -/
theorem sval_projectBinding (pv : List VarName) (m : Binding) (v : VarName) :
    sval v (projectBinding pv m) = if v ∈ pv then sval v m else none := by
  induction m with
  | nil => simp [sval, projectBinding]
  | cons pair ms ih =>
    obtain ⟨w, t⟩ := pair
    unfold sval at *
    by_cases hw : v = w
    · subst w
      by_cases hv : v ∈ pv <;> simp [projectBinding, List.lookup, hv, ih] at *
    · have hne : (v == w) = false := beq_eq_false_iff_ne.mpr hw
      by_cases h : w ∈ pv <;> simp [projectBinding, List.lookup, hne, h, ih]

theorem projectBinding_spec (pv : List VarName) (m : Binding) :
    IsProj pv m (projectBinding pv m) :=
  ⟨fun v hv => by rw [sval_projectBinding, if_pos hv],
   fun v hv => by rw [sval_projectBinding, if_neg hv]⟩

theorem projectSolutions_seq (pv : List VarName) (rows : SolutionSeq) :
    ProjectSeq pv rows (projectSolutions pv rows) := by
  induction rows with
  | nil => exact .nil
  | cons m ms ih => exact .cons (projectBinding_spec pv m) ih

theorem projectSolutions_card (pv : List VarName) (rows : SolutionSeq) :
    projectCardSpec pv rows (projectSolutions pv rows) :=
  (projectSolutions_seq pv rows).card

theorem projectSolutions_set (pv : List VarName) (rows : SolutionSeq) (m : Binding) :
    Occurs m (projectSolutions pv rows) ↔ InProject pv rows m :=
  (projectSolutions_seq pv rows).occurs m

theorem finishSelectRows_project (order : Option (Binding → Binding → Int))
    (pv : List VarName) (rows : SolutionSeq) :
    ProjectSeq pv (match order with
      | none => rows
      | some cmp => sortSolutionsFast cmp rows)
      (finishSelectRows order (projectBinding pv) false false none none rows) := by
  cases order <;> exact projectSolutions_seq pv _

section Regression

private def a : Binding := [("x", .iri ⟨"urn:a", rfl⟩)]
private def b : Binding := [("x", .iri ⟨"urn:b", rfl⟩)]

/-- The former support-and-length test accepted this redistribution. -/
theorem project_rejects_wrong_counts :
    ¬ projectCardSpec ["x"] [a, a, b] [a, b, b] := by
  intro wrong
  have eq := (wrong a).trans (projectSolutions_card ["x"] [a, a, b] a).symm
  exact absurd eq (by decide)

/-- Equal bags in the wrong order still violate the sequence requirement. -/
theorem project_rejects_wrong_order :
    ¬ ProjectSeq ["x"] [a, b] [b, a] := by
  intro h
  cases h with
  | cons head _ => exact absurd (head.1 "x" (by simp)) (by decide)

-- Two distinct rows coalesce, and the third occurrence is unbound.
#guard projectSolutions ["x"] [a ++ [("y", .bnode "p")],
    ("y", .bnode "q") :: a, [("y", .bnode "p")]] == [a, a, []]
#guard mult [] (projectSolutions [] [a, b, a]) == 3

end Regression

#print axioms projectBinding_spec
#print axioms projectSolutions_seq
#print axioms projectSolutions_card
#print axioms projectSolutions_set
#print axioms finishSelectRows_project
#print axioms project_rejects_wrong_counts
#print axioms project_rejects_wrong_order

end L4Factoidal.SPARQL
