/-
OWL 2 Direct Semantics, second edition, §2.2.3, Table 4.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Evaluation of object class expressions and data existence tests on a
proposed interpretation. Data properties at a point are empty or full,
even if the data domain is infinite. No count beyond existence follows.
The coverage test is independent of the proposed extensions. A class
with an unsupported subexpression is outside this test even when a
Boolean connective or empty property could mask that subexpression.
-/
import L4Factoidal.OWL.FiniteInterpretation
import L4Factoidal.OWL.DirectDataExistence

namespace L4Factoidal.OWL.Finite.Model
open L4Factoidal.RDF Struct

variable {n : Nat} {V : Type} {D : DS.DatatypeMap V} (m : Model n) (v : DS.Vocabulary D)

def covers : ClassExpr → Bool
  | .cls _ | .oneOf _ | .hasValue .. | .hasSelf _ => true
  | .intersection cs | .union cs => cs.attach.all fun d => covers d.val
  | .complement c | .someValuesFrom _ c | .allValuesFrom _ c => covers c
  | .minCard _ _ c | .maxCard _ _ c | .exactCard _ _ c => c.attach.all fun d => covers d.val
  | .dataMinCard k _ r => decide (k = 0 ∨ k = 1 ∧ r.isNone = true)
  | .dataMaxCard k _ r | .dataExactCard k _ r => decide (k = 0 ∧ r.isNone = true)
  | .dataHasValue .. => true
  | _ => false
termination_by c => sizeOf c
decreasing_by
  all_goals first
    | decreasing_tactic
    | have := List.sizeOf_lt_of_mem d.property; simp_wf; omega
    | simp [d.property]; omega

/-- Each qualifying object is counted once, regardless of how many
individuals or assertions refer to it. -/
private def fillers (x : Point n) (p : ObjPropExpr) (test : Point n → Bool) :=
  (points n).filter fun y => m.op p x y && test y

/-- The result is meaningful only for expressions admitted by `covers`. -/
def expr : ClassExpr → Point n → Bool
  | .cls c, x => m.cls c x
  | .intersection cs, x => cs.attach.all fun d => expr d.val x
  | .union cs, x => cs.attach.any fun d => expr d.val x
  | .complement c, x => !expr c x
  | .oneOf is, x => is.any fun a => m.ind a == x
  | .someValuesFrom p c, x => somePoint fun y => m.op p x y && expr c y
  | .allValuesFrom p c, x => every fun y => !(m.op p x y) || expr c y
  | .hasValue p a, x => m.op p x (m.ind a)
  | .hasSelf p, x => m.op p x x
  | .minCard k p c, x =>
    decide (k ≤ (m.fillers x p fun y => c.attach.all fun d => expr d.val y).length)
  | .maxCard k p c, x =>
    decide ((m.fillers x p fun y => c.attach.all fun d => expr d.val y).length ≤ k)
  | .exactCard k p c, x =>
    (m.fillers x p fun y => c.attach.all fun d => expr d.val y).length == k
  | .dataMinCard k p _, x => k == 0 || m.data p x
  | .dataMaxCard _ p _, x | .dataExactCard _ p _, x => !m.data p x
  | .dataHasValue p _, x => m.data p x
  | _, _ => false
termination_by c _ => sizeOf c
decreasing_by
  all_goals first
    | decreasing_tactic
    | have := List.sizeOf_lt_of_mem d.property; simp_wf; omega
    | simp [d.property]; omega

private theorem all_option (o : Option ClassExpr) (test : ClassExpr → Bool) :
    (o.attach.all fun x => test x.val) = true ↔ ∀ d ∈ o, test d = true := by
  cases o <;> simp

private theorem count_iff (x : Point n) (p : ObjPropExpr) (c : Option ClassExpr)
    (ih : ∀ y d, d ∈ c → (m.expr d y = true ↔ (m.interpret v).expr d y)) (k : Nat) :
    Direct.AtLeast k (fun y => (m.interpret v).op p x y ∧ ∀ d ∈ c, (m.interpret v).expr d y) ↔
      k ≤ (m.fillers x p fun y => c.attach.all fun d => m.expr d.val y).length := by
  apply Direct.atLeast_iff_length _ ((points_nodup n).filter _)
  intro y
  simp only [List.mem_filter, mem_points, true_and, Bool.and_eq_true, m.op_iff v]
  rw [all_option c (fun d => m.expr d y)]
  exact and_congr_right fun _ => forall_congr' fun d => forall_congr' fun h => ih y d h

private theorem data_iff (x : Point n) (p : WfIri) :
    m.data p x = true ↔ (m.interpret v).expr (.dataMinCard 1 p none) x := by
  rw [(m.interpret v).dataMinOne]
  constructor
  · intro h
    exact ⟨none,h,by simp⟩
  · rintro ⟨_,h,_⟩
    exact h

theorem expr_iff {c : ClassExpr} (ok : covers c = true) (x : Point n) :
    m.expr c x = true ↔ (m.interpret v).expr c x := by
  induction c, x using DS.Interpretation.expr.induct (m.interpret v) with
  | case1 c x =>
    rw [expr, DS.Interpretation.expr]
    exact m.cls_iff v c x
  | case2 cs x ih =>
    simp only [covers, List.all_eq_true, List.mem_attach, forall_const, Subtype.forall] at ok
    simp only [expr, DS.Interpretation.expr, List.all_eq_true, List.mem_attach,
      forall_const, Subtype.forall]
    exact forall_congr' fun d => forall_congr' fun h => ih d h (ok d h)
  | case3 cs x ih =>
    simp only [covers, List.all_eq_true, List.mem_attach, forall_const, Subtype.forall] at ok
    simp only [expr, DS.Interpretation.expr, List.any_eq_true, List.mem_attach,
      true_and, Subtype.exists]
    exact exists_congr fun d => exists_congr fun h => ih d h (ok d h)
  | case4 c x ih =>
    rw [covers] at ok
    simp only [expr, DS.Interpretation.expr, Bool.not_eq_true', ← ih ok]
    simp
  | case5 is x =>
    simp [expr, DS.Interpretation.expr]
  | case6 p c x ih =>
    rw [covers] at ok
    simp only [expr, DS.Interpretation.expr, somePoint_iff, Bool.and_eq_true, m.op_iff v]
    exact exists_congr fun y => and_congr_right fun _ => ih y ok
  | case7 p c x ih =>
    rw [covers] at ok
    simp only [expr, DS.Interpretation.expr, every_iff]
    refine forall_congr' fun y => ?_
    rw [← m.op_iff v, ← ih y ok]
    cases m.op p x y <;> simp
  | case8 p a x | case9 p x =>
    simp only [expr, DS.Interpretation.expr, ind_eq, m.op_iff v]
  | case10 k p c x ih | case11 k p c x ih | case12 k p c x ih =>
    rw [covers, all_option] at ok
    have count := m.count_iff v x p c (fun y d h => ih y d h (ok d h))
    simp only [expr, DS.Interpretation.expr, count, decide_eq_true_eq, beq_iff_eq] <;> omega
  | case15 p l x => rw [expr, DS.Interpretation.expr]; rfl
  | case16 k p r x =>
    simp only [covers, decide_eq_true_eq, Option.isNone_iff_eq_none] at ok
    rcases ok with rfl | ⟨rfl,rfl⟩
    · exact iff_of_true (by rw [expr]; rfl) ((m.interpret v).dataMinZero ..)
    · rw [expr]; exact m.data_iff v x p
  | case17 k p r x | case18 k p r x =>
    simp only [covers, decide_eq_true_eq, Option.isNone_iff_eq_none] at ok
    obtain ⟨rfl,rfl⟩ := ok
    simp only [expr, Bool.not_eq_true', ← Bool.not_eq_true, m.data_iff v,
      (m.interpret v).dataExactlyZero, (m.interpret v).dataMaxZero]
  | _ => simp [covers] at ok

#print axioms expr_iff
end L4Factoidal.OWL.Finite.Model
