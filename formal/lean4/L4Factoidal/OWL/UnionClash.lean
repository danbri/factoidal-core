/-
A sufficient inconsistency check for OWL 2 Direct Semantics.
Tables 4, 5 and 10 of the second edition (11 December 2012).
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

An asserted class can require membership in several unions. For a
single arbitrary object in that class, each union must have a true
operand and disjoint classes cannot both hold. The finite search is
over these constraints, with no bound on the interpretation's domain.
-/
import L4Factoidal.OWL.DirectModels
import L4Factoidal.OWL.DisjointClauses

namespace L4Factoidal.OWL.UnionClash
open L4Factoidal.RDF Struct

private def asserted : Axiom → Option WfIri
  | .classAssertion _ (.cls root) _ => some root
  | _ => none

private def nameOf : ClassExpr → Option WfIri
  | .cls i => some i
  | _ => none

/-- An unsupported operand can satisfy its union, so discard the
whole constraint in that case. -/
private def clause (root : WfIri) : Axiom → Option (List WfIri)
  | .subClassOf _ (.cls c) (.union cs) =>
    if root = c ∧ cs.all (fun d => (nameOf d).isSome) then some (cs.filterMap nameOf) else none
  | _ => none

private def pair : Axiom → Option (WfIri × WfIri)
  | .disjointClasses _ [.cls a,.cls b] => if a ≠ b then some (a,b) else none
  | _ => none

/-- Only split on pairs whose two names occur in the selected clauses. -/
private def relevant (clauses : List (List WfIri)) (p : WfIri × WfIri) : Bool :=
  clauses.any (·.contains p.1) && clauses.any (·.contains p.2)

private def clash (xs : List Axiom) (root : WfIri) : Bool :=
  let clauses := xs.filterMap (clause root)
  DisjointClauses.bounded clauses ((xs.filterMap pair).filter (relevant clauses))

/-- The input presents an axiom closure. Failure to exhibit a
contradiction leaves satisfiability open. -/
def check (xs : List Axiom) : Bool :=
  (xs.filterMap asserted).eraseDups.any (clash xs)

theorem check_congr {xs ys : List Axiom} (same : ∀ a, a ∈ xs ↔ a ∈ ys) :
    check xs = check ys := by
  have eq : clash xs = clash ys := by
    funext root
    apply DisjointClauses.bounded_congr
    · intro cs
      simp only [List.mem_filterMap, same]
    · intro p
      simp only [List.mem_filter, relevant, Bool.and_eq_true, List.any_eq_true,
        List.mem_filterMap, same]
  apply Bool.eq_iff_iff.mpr
  simp only [check, eq, List.any_eq_true, List.mem_eraseDups, List.mem_filterMap, same]

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {xs : List Axiom}
    (sat : I.Satisfies fun a => a ∈ xs) {root : WfIri}

include sat

private theorem nonempty (mem : root ∈ xs.filterMap asserted) :
    ∃ x, I.expr (.cls root) x := by
  obtain ⟨a,ha,hit⟩ := List.mem_filterMap.mp mem
  unfold asserted at hit
  split at hit <;> cases hit
  exact ⟨_,sat _ ha⟩

private theorem satisfies_clause {x : Obj} (inside : I.expr (.cls root) x)
    (cs : List WfIri) (mem : cs ∈ xs.filterMap (clause root)) :
    ∃ c ∈ cs, I.expr (.cls c) x := by
  obtain ⟨a,ha,hit⟩ := List.mem_filterMap.mp mem
  unfold clause at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  rename_i operands ok
  obtain ⟨rfl,all⟩ := ok
  cases hit
  have member : I.expr (.union operands) x := sat _ ha x inside
  rw [DS.Interpretation.expr] at member
  obtain ⟨d,hd,dx⟩ := member
  have named := List.all_eq_true.mp all d hd
  cases d <;> simp [nameOf] at named
  exact ⟨_,List.mem_filterMap.mpr ⟨_,hd,rfl⟩,dx⟩

private theorem satisfies_pair (x : Obj) (p : WfIri × WfIri) (mem : p ∈ xs.filterMap pair) :
    I.expr (.cls p.1) x → I.expr (.cls p.2) x → False := by
  obtain ⟨ax,ha,hit⟩ := List.mem_filterMap.mp mem
  unfold pair at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  rename_i a b different
  cases hit
  have ne : Structural.classId (.cls a) ≠ Structural.classId (.cls b) := by
    intro eq
    exact different (Structural.ClassHead.cls.inj ((Structural.classId_eq_iff _ _).mp eq).1)
  exact fun first second => sat _ ha _ (by simp) _ (by simp) ne x ⟨first,second⟩

omit sat in
theorem sound (v : DS.Vocabulary D) {xs : List Axiom} (h : check xs = true) :
    ¬ DS.Satisfiable v (fun a => a ∈ xs) := by
  intro model
  obtain ⟨U,W,J,holds⟩ := (DS.satisfiable_iff_satisfied v _).mp model
  obtain ⟨root,mem,hit⟩ := List.any_eq_true.mp h
  obtain ⟨x,inside⟩ := nonempty holds (List.mem_eraseDups.mp mem)
  exact DisjointClauses.bounded_sound hit (fun c => J.expr (.cls c) x)
    (satisfies_clause holds inside)
    (fun p hp => satisfies_pair holds x p (List.mem_filter.mp hp).1)

#print axioms check_congr
#print axioms sound

end L4Factoidal.OWL.UnionClash
