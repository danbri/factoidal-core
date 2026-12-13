/-
L4Factoidal.Math.Expand — distribute products and small powers over sums, then normalise.

`simplify` (`Math/Simplify.lean`) merges like terms but never distributes a product over a sum,
so `m (v0 - g t)^2 / 2 + m g (h0 + v0 t - g t^2 / 2)` keeps its `t` terms. `expand` writes every
product of sums as a sum of products (and `a^n`, `n` a literal from 0 to `maxPow`, as the product
of `n` copies), turns `minus` into a sum with the coefficient -1, and a division by a non-zero
number literal into a product with its reciprocal; then `simplify` merges like terms, and the
`t` terms of the example cancel.

Issue https://github.com/danbri/factoidal-core/issues/1593 (equation page: the thrown ball).

Does not say: that the result is a canonical form of the polynomial ring (`simplify`'s term order is
its key order), or anything about `divide` by a non-literal, a power with a symbolic or negative
exponent, or a function application: those stay as they are, with their arguments expanded.
-/
import L4Factoidal.Math.Simplify

namespace L4Factoidal.Math

open L4Factoidal.MathML

/-- The largest literal exponent that `expand` multiplies out. -/
def maxPow : Int := 12

/-- The summands of an expression: the arguments of a `plus`, else the expression itself. -/
def summandsOf : Expr → List Expr
  | .app "plus" as => as
  | e              => [e]

/-- Every product of one summand of `xs` with one summand of `ys`. -/
def mulSums (xs ys : List Expr) : List Expr :=
  xs.flatMap (fun x => ys.map (fun y => simplify (.app "times" [x, y])))

/-- The summands of the product of the sums in the list. Traverse factors
right to left, preserving the original nesting of simplification without
retaining a pending call for each factor. -/
def prodSums (xs : List (List Expr)) : List Expr :=
  xs.reverse.foldl (fun acc s => mulSums s acc) [.int 1]

/-- Equivalence (one step).
Says: the actual factor traversal retains the original right-fold equation.
Does not say: that distribution is associative or has bounded output size. -/
theorem prodSums_cons (s : List Expr) (rest : List (List Expr)) :
    prodSums (s :: rest) = mulSums s (prodSums rest) := by
  simp [prodSums, List.reverse_cons, List.foldl_append]

/-- Refinement.
Says: the actual traversal equals the ordered right fold for every factor list.
Does not say: polynomial normalisation is complete, or output fits in memory. -/
theorem prodSums_eq_foldr (xs : List (List Expr)) :
    prodSums xs = xs.foldr mulSums [.int 1] := by
  induction xs with
  | nil => rfl
  | cons s rest ih =>
    simp only [prodSums_cons, List.foldr_cons, ih]

#print axioms prodSums_cons
#print axioms prodSums_eq_foldr

#guard (prodSums []).length == 1
#guard (prodSums [[], [.sym "x"]]).isEmpty
#guard (prodSums [[.sym "x"], []]).isEmpty

/-- `e` times -1, normalised. -/
def negTerm (e : Expr) : Expr := simplify (.app "times" [.int (-1), e])

/-- One pass of distribution, children first. The result is normalised by `expand`. -/
def expandE : Expr → Expr
  | .app "plus" as => simplify (.app "plus" (as.map expandE))
  | .app "times" as => simplify (.app "plus" (prodSums ((as.map expandE).map summandsOf)))
  | .app "minus" [a] => simplify (.app "plus" ((summandsOf (expandE a)).map negTerm))
  | .app "minus" [a, b] =>
      simplify (.app "plus" (summandsOf (expandE a) ++ (summandsOf (expandE b)).map negTerm))
  | .app "divide" [a, b] =>
      match simplify b with
      | .int d   => if d == 0 then .app "divide" [expandE a, .int d]
                    else simplify (.app "plus" ((summandsOf (expandE a)).map
                      (fun t => simplify (.app "times" [.rat 1 d, t]))))
      | .rat p q => if p == 0 then .app "divide" [expandE a, .rat p q]
                    else simplify (.app "plus" ((summandsOf (expandE a)).map
                      (fun t => simplify (.app "times" [.rat q p, t]))))
      | b'       => .app "divide" [expandE a, b']
  | .app "power" [a, .int n] =>
      if 0 ≤ n && n ≤ maxPow then
        simplify (.app "plus" (prodSums (List.replicate n.toNat (summandsOf (expandE a)))))
      else .app "power" [expandE a, .int n]
  | .app fn as => .app fn (as.map expandE)
  | .vec xs    => .vec (xs.map expandE)
  | .mat rws   => .mat (rws.map (fun row => row.map expandE))
  | e          => e

termination_by e => sizeOf e
decreasing_by
  all_goals
    simp_wf
    first
    | omega
    | (rename_i h1 h2; have := List.sizeOf_lt_of_mem h1; have := List.sizeOf_lt_of_mem h2; omega)
    | (rename_i h1; have := List.sizeOf_lt_of_mem h1; omega)

/-- Expand arguments in their original order. -/
def expandL (es : List Expr) : List Expr := es.map expandE

/-- Equivalence.
Says: the empty argument list has its original result.
Does not say: that every expression has a bounded expansion size. -/
theorem expandL_nil : expandL [] = [] := rfl

/-- Equivalence.
Says: the actual argument traversal retains the original cons equation.
Does not say: that the expansion of an individual argument is stack bounded. -/
theorem expandL_cons (e : Expr) (es : List Expr) :
    expandL (e :: es) = expandE e :: expandL es := rfl

/-- Linkage.
Says: vector expansion uses the actual ordered argument traversal.
Does not say: that polynomial normalisation is complete. -/
theorem expandE_vec_list (es : List Expr) :
    expandE (.vec es) = .vec (expandL es) := by
  simp only [expandE, expandL]

#print axioms expandL_nil
#print axioms expandL_cons
#print axioms expandE_vec_list

/-- Map the existing row operation in order, without a pending call for each row. -/
def expandRows (rows : List (List Expr)) : List (List Expr) :=
  rows.map (expandL)

/-- The original empty-row-list equation. -/
theorem expandRows_nil : expandRows [] = [] := rfl

/-- The original nonempty-row-list equation, including empty and duplicate rows. -/
theorem expandRows_cons (row : List Expr) (rest : List (List Expr)) :
    expandRows (row :: rest) = expandL row :: expandRows rest := rfl

/-- Exact ordered traversal refinement; not a bound on the row operation itself. -/
theorem expandRows_eq_foldr (rows : List (List Expr)) :
    expandRows rows = rows.foldr (fun row acc => expandL row :: acc) [] := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp only [expandRows_cons, List.foldr_cons, ih]

#print axioms expandRows_nil
#print axioms expandRows_cons
#print axioms expandRows_eq_foldr

/-- Linkage.
Says: the actual matrix constructor uses the ordered row traversal.
Does not say: that the matrix is rectangular or that expansion has bounded output size. -/
theorem expandE_mat_rows (rows : List (List Expr)) :
    expandE (.mat rows) = .mat (expandRows rows) := by
  simp only [expandE, expandRows, expandL]

#print axioms expandE_mat_rows

#guard (match expandE (.vec [.sym "z", .int 2, .sym "z"]) with
  | .vec [.sym "z", .int 2, .sym "z"] => true
  | _ => false)
#guard (match expandE (.mat [[], [.int 2, .int 1], [], [.int 2, .int 1]]) with
  | .mat [[], [.int 2, .int 1], [], [.int 2, .int 1]] => true
  | _ => false)
#guard (expandL (List.replicate 4096 (.int 1))).length == 4096

#guard (match expandE (.mat [[.int 7], [], [.sym "x", .int 7]]) with
  | .mat [[.int 7], [], [.sym "x", .int 7]] => true
  | _ => false)


/-- Distribute, then normalise. -/
def expand (e : Expr) : Expr := simplify (expandE e)

-- (x + 1)^2 = x^2 + 2x + 1
#guard exprKey (expand (.app "power" [.app "plus" [.sym "x", .int 1], .int 2])) ==
  exprKey (simplify (.app "plus" [.app "power" [.sym "x", .int 2], .app "times" [.int 2, .sym "x"], .int 1]))
-- (a + b)(a - b) = a^2 - b^2
#guard exprKey (expand (.app "times" [.app "plus" [.sym "a", .sym "b"], .app "minus" [.sym "a", .sym "b"]])) ==
  exprKey (simplify (.app "plus" [.app "power" [.sym "a", .int 2], .app "times" [.int (-1), .app "power" [.sym "b", .int 2]]]))
-- (2x) / 4 = x / 2
#guard exprKey (expand (.app "divide" [.app "times" [.int 2, .sym "x"], .int 4])) ==
  exprKey (simplify (.app "times" [.rat 1 2, .sym "x"]))

end L4Factoidal.Math
