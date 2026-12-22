/-
OWL 2 Direct Semantics §§2.3.7 and 2.4 (2012).
Check every axiom against one interpretation with a common assignment.
Failure of a proposed interpretation is never an inconsistency result.
-/
import L4Factoidal.OWL.FiniteClasses
import L4Factoidal.OWL.FiniteRelations

namespace L4Factoidal.OWL.Finite.Model
open L4Factoidal.RDF Struct

variable {n : Nat} {V : Type} {D : DS.DatatypeMap V} (m : Model n) (v : DS.Vocabulary D)

/-- Table 9. NAMED is the whole object domain of these candidates.
A shared data value exists exactly when both extensions are full. -/
private def key (c : ClassExpr) (ps : List ObjPropExpr) (ds : List WfIri) :=
  every fun x => every fun y =>
    decide (m.expr c x = true → m.expr c y = true →
      (ps.all fun p => somePoint fun z => m.op p x z && m.op p y z) = true →
      (ds.all fun d => m.data d x && m.data d y) = true → x = y)

private theorem key_iff {c : ClassExpr} (ok : covers c = true)
    (ps : List ObjPropExpr) (ds : List WfIri) :
    m.key c ps ds = true ↔ (m.interpret v).key c ps ds := by
  have named (x) : (m.interpret v).isNamed x ↔ True := Iff.rfl
  have both (x y) (d : WfIri) :
      (∃ w, (m.interpret v).dp d x w ∧ (m.interpret v).dp d y w) ↔
      m.data d x = true ∧ m.data d y = true :=
    ⟨fun ⟨_,h⟩ => h,fun h => ⟨none,h⟩⟩
  simp only [key,every_iff,decide_eq_true_eq,DS.Interpretation.key, m.expr_iff v ok,
    List.all_eq_true,somePoint_iff,Bool.and_eq_true,m.op_iff v,named,both,
    and_true,true_implies]

private def additional : Axiom → Option Bool
  | .hasKey _ c ps ds => if covers c then some (m.key c ps ds) else none
  | .dataPropertyAssertion _ p a _ => some (m.data p (m.ind a))
  | .negativeDataPropertyAssertion _ p a _ => some (!m.data p (m.ind a))
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => some true
  | _ => none

private theorem additional_iff {a : Axiom} {b : Bool} (ok : m.additional a = some b) :
    b = true ↔ (m.interpret v).holds a := by
  unfold additional at ok
  split at ok
  · split at ok
    · rename_i admitted
      cases ok
      exact m.key_iff v admitted _ _
    · contradiction
  · cases ok
    rw [DS.Interpretation.holds,ind_eq]
    rfl
  · cases ok
    rw [DS.Interpretation.holds,ind_eq]
    change (!_) = true ↔ ¬ (_ = true)
    simp
  all_goals first | contradiction | cases ok; exact iff_of_true rfl trivial

/-- Both Boolean answers concern this exact interpretation. None
means that the client could not evaluate this axiom. -/
def eval (a : Axiom) : Option Bool :=
  m.classes a <|> m.relations a <|> m.additional a

theorem eval_iff {a : Axiom} {b : Bool} (ok : m.eval a = some b) :
    b = true ↔ (m.interpret v).holds a := by
  unfold eval at ok
  cases hc : m.classes a with
  | some t =>
    rw [hc] at ok
    have eq : t = b := Option.some.inj ok
    subst t
    exact m.classes_iff v hc
  | none =>
    rw [hc] at ok
    cases hr : m.relations a with
    | some t =>
      rw [hr] at ok
      have eq : t = b := Option.some.inj ok
      subst t
      exact m.relations_iff v hr
    | none =>
      rw [hr] at ok
      exact m.additional_iff v ok

def accepts (xs : List Axiom) := xs.all fun a => m.eval a == some true

theorem accepts_iff {xs : List Axiom} :
    m.accepts xs = true ↔ ∀ a ∈ xs, m.eval a = some true := by
  simp [accepts]

theorem accepts_congr {xs ys : List Axiom} (same : ∀ a, a ∈ xs ↔ a ∈ ys) :
    m.accepts xs = m.accepts ys := by
  rw [Bool.eq_iff_iff,accepts_iff,accepts_iff]
  simp only [same]

theorem satisfies {xs : List Axiom} (ok : m.accepts xs = true) :
    (m.interpret v).Satisfies (fun a => a ∈ xs) :=
  fun a ha => (m.eval_iff v ((m.accepts_iff.mp ok) a ha)).mp rfl

theorem satisfiable {xs : List Axiom} (ok : m.accepts xs = true) :
    DS.Satisfiable v (fun a => a ∈ xs) :=
  ⟨_,_,m.interpret v,(m.interpret v).satisfies_model (m.satisfies v ok)⟩

#print axioms eval_iff
#print axioms accepts_congr
#print axioms satisfiable
end L4Factoidal.OWL.Finite.Model
