/-
OWL 2 Direct Semantics (2012), §2.2.3, Table 4.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
OWL 2 RDF-Based Semantics (2012), §5.6, Table 5.6.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Cardinalities count distinct fillers. The target domain may contain
additional resources provided the qualifying fillers form exactly the
image of the source fillers.
-/
import L4Factoidal.OWL.DirectExpressions
import L4Factoidal.OWL.RdfBased.SemanticTables

namespace L4Factoidal.OWL.Correspondence
open RdfBased.RestrictionTables

def Image {α β : Type} (e : α → β) (P : α → Prop) (Q : β → Prop) : Prop :=
  ∀ z, Q z ↔ ∃ y, P y ∧ e y = z

/-- Cardinality preservation.
Says: an injective map onto the qualifying target fillers preserves
minimum, maximum and exact bounds, including zero and infinite sets.
Does not say: the map must cover the entire target domain. -/
theorem Image.holds {α β : Type} {e : α → β} {P : α → Prop} {Q : β → Prop}
    (h : Image e P Q) (inj : ∀ x y, e x = e y → x = y) (b : Bound) (n : Nat) :
    b.holds n P ↔ b.holds n Q := by
  have threshold (k : Nat) : Direct.AtLeast k P ↔ Direct.AtLeast k Q := by
    constructor
    · rintro ⟨g,distinct,mem⟩
      exact ⟨fun j => e (g j),fun j m eq => distinct j m (inj _ _ eq),
        fun j => (h _).mpr ⟨g j,mem j,rfl⟩⟩
    · rintro ⟨g,distinct,mem⟩
      have pre (j : Fin k) := (h (g j)).mp (mem j)
      refine ⟨fun j => Classical.choose (pre j),?_,fun j => (Classical.choose_spec (pre j)).1⟩
      intro j m eq
      exact distinct j m ((Classical.choose_spec (pre j)).2.symm.trans
        ((congrArg e eq).trans (Classical.choose_spec (pre m)).2))
  cases b with
  | minimum => exact threshold n
  | maximum => exact not_congr (threshold (n+1))
  | exactly => exact and_congr (threshold n) (not_congr (threshold (n+1)))

/-- An absent qualifier selects the unqualified object restriction. -/
def counted (b : Bound) (n : Nat) (r : Struct.ObjPropExpr)
    (c : Option Struct.ClassExpr) : Struct.ClassExpr :=
  match b with
  | .minimum => .minCard n r c
  | .maximum => .maxCard n r c
  | .exactly => .exactCard n r c

/-- Direct truth condition.
Says: all six object cardinality forms use the same bound predicate
on role successors that satisfy the optional class expression.
Does not say: a corresponding RDF restriction node exists. -/
theorem counted_iff {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    (I : DS.Interpretation v Obj Data) (b : Bound) (n : Nat) (r : Struct.ObjPropExpr)
    (c : Option Struct.ClassExpr) (x : Obj) :
    I.expr (counted b n r c) x ↔ b.holds n (fun y => I.op r x y ∧ ∀ d ∈ c, I.expr d y) := by
  cases b <;> simp only [counted, DS.Interpretation.expr, Bound.holds]

#print axioms Image.holds
#print axioms counted_iff
end L4Factoidal.OWL.Correspondence
