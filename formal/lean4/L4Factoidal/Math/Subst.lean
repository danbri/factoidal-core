/-
L4Factoidal.Math.Subst — symbolic substitution over a Content MathML
expression.

Port of `formal/fstar/Math.Subst.fst`. The building block the rest of
the CAS layer (`Diff`, `Simplify`, `Series`) rests on: replace every
occurrence of a symbol by an expression. Structural, total, no fuel —
the recursion is on the strict subterm ordering.
-/
import L4Factoidal.MathML.Core

namespace L4Factoidal.Math

open L4Factoidal.MathML

mutual

/-- `subst x v e` is `e` with every `sym x` replaced by `v`. -/
def subst (x : String) (v : Expr) : Expr → Expr
  | .int n     => .int n
  | .rat n d   => .rat n d
  | .bool b    => .bool b
  | .sym name  => if name == x then v else .sym name
  | .app fn as => .app fn (substList x v as)
  -- A matrix or vector LITERAL substitutes entry by entry: its
  -- entries are expressions and may name the symbol.
  | .vec xs    => .vec (substList x v xs)
  | .mat rws   => .mat (rws.map (substList x v))

def substList (x : String) (v : Expr) : List Expr → List Expr
  | []      => []
  | h :: t  => subst x v h :: substList x v t

end

/-- Map the existing row operation in order, without a pending call for each row. -/
def substRows (x : String) (v : Expr) (rows : List (List Expr)) : List (List Expr) :=
  rows.map (substList x v)

/-- The original empty-row-list equation. -/
theorem substRows_nil (x : String) (v : Expr) : substRows x v [] = [] := rfl

/-- The original nonempty-row-list equation, including empty and duplicate rows. -/
theorem substRows_cons (x : String) (v : Expr) (row : List Expr) (rest : List (List Expr)) :
    substRows x v (row :: rest) = substList x v row :: substRows x v rest := rfl

/-- Exact ordered traversal refinement; not a bound on the row operation itself. -/
theorem substRows_eq_foldr (x : String) (v : Expr) (rows : List (List Expr)) :
    substRows x v rows = rows.foldr (fun row acc => substList x v row :: acc) [] := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp only [substRows_cons, List.foldr_cons, ih]

#print axioms substRows_nil
#print axioms substRows_cons
#print axioms substRows_eq_foldr

#guard (match subst "x" (.int 7) (.mat [[.sym "x"], [], [.sym "x", .int 2]]) with
  | .mat [[.int 7], [], [.int 7, .int 2]] => true
  | _ => false)


end L4Factoidal.Math
