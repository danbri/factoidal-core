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

mutual

/-- One pass of distribution, children first. The result is normalised by `expand`. -/
def expandE : Expr → Expr
  | .app "plus" as => simplify (.app "plus" (expandL as))
  | .app "times" as => simplify (.app "plus" (prodSums ((expandL as).map summandsOf)))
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
  | .app fn as => .app fn (expandL as)
  | .vec xs    => .vec (expandL xs)
  | .mat rws   => .mat (rws.map expandL)
  | e          => e

def expandL : List Expr → List Expr
  | []     => []
  | h :: t => expandE h :: expandL t

end

/-! The specification above recurses through both expression nesting and list
length. The compiled traversal keeps those pending operations in explicit lists.
It preserves the special division rule: simplify the denominator, without
recursively distributing it. Matrix row boundaries are kept, including empty
and duplicate rows. The measure is proof-only, not an execution fuel limit. -/

private inductive ExpandValue where
  | expr (e : Expr)
  | exprs (es : List Expr)
  | rows (rs : List (List Expr))

private inductive ExpandFinish where
  | plus
  | times
  | neg
  | sub
  | divide (denominator : Expr)
  | power (exponent : Int)
  | app (fn : String)
  | vec
  | mat
  | cons
  | rowCons

private inductive ExpandJob where
  | visit (e : Expr)
  | list (es : List Expr)
  | rows (rs : List (List Expr))
  | finish (op : ExpandFinish)

private noncomputable def expandJobWeight : ExpandJob → Nat
  | .visit e => 4 * sizeOf e + 2
  | .list es => 4 * sizeOf es + 2
  | .rows rs => 4 * sizeOf rs + 2
  | .finish _ => 1

private noncomputable def expandWeight : List ExpandJob → Nat
  | [] => 0
  | j :: js => expandJobWeight j + expandWeight js

/-- Kind: termination measure.
Says: removing one job strictly reduces pending weight.
Does not say: that the job's algebraic operation has bounded output. -/
private theorem expandWeight_drop (j : ExpandJob) (todo : List ExpandJob) :
    expandWeight todo < expandWeight (j :: todo) := by
  cases j <;> simp [expandWeight, expandJobWeight] <;> omega

private def expandFinish : ExpandFinish → List ExpandValue → Option (List ExpandValue)
  | .plus, .exprs es :: vals =>
      some (.expr (simplify (.app "plus" es)) :: vals)
  | .times, .exprs es :: vals =>
      some (.expr (simplify (.app "plus" (prodSums (es.map summandsOf)))) :: vals)
  | .neg, .expr a :: vals =>
      some (.expr (simplify (.app "plus" ((summandsOf a).map negTerm))) :: vals)
  | .sub, .expr b :: .expr a :: vals =>
      some (.expr (simplify (.app "plus" (summandsOf a ++ (summandsOf b).map negTerm))) :: vals)
  | .divide b, .expr a :: vals =>
      let result := match b with
        | .int d => if d == 0 then .app "divide" [a, .int d]
                    else simplify (.app "plus" ((summandsOf a).map
                      (fun t => simplify (.app "times" [.rat 1 d, t]))))
        | .rat p q => if p == 0 then .app "divide" [a, .rat p q]
                      else simplify (.app "plus" ((summandsOf a).map
                        (fun t => simplify (.app "times" [.rat q p, t]))))
        | b' => .app "divide" [a, b']
      some (.expr result :: vals)
  | .power n, .expr a :: vals =>
      let result := if 0 ≤ n && n ≤ maxPow then
          simplify (.app "plus" (prodSums (List.replicate n.toNat (summandsOf a))))
        else .app "power" [a, .int n]
      some (.expr result :: vals)
  | .app fn, .exprs es :: vals => some (.expr (.app fn es) :: vals)
  | .vec, .exprs es :: vals => some (.expr (.vec es) :: vals)
  | .mat, .rows rs :: vals => some (.expr (.mat rs) :: vals)
  | .cons, .exprs es :: .expr e :: vals => some (.exprs (e :: es) :: vals)
  | .rowCons, .rows rs :: .exprs es :: vals => some (.rows (es :: rs) :: vals)
  | _, _ => none

private def expandWork : List ExpandJob → List ExpandValue → Option (List ExpandValue)
  | [], vals => some vals
  | .visit (.app "plus" es) :: todo, vals =>
      expandWork (.list es :: .finish .plus :: todo) vals
  | .visit (.app "times" es) :: todo, vals =>
      expandWork (.list es :: .finish .times :: todo) vals
  | .visit (.app "minus" [a]) :: todo, vals =>
      expandWork (.visit a :: .finish .neg :: todo) vals
  | .visit (.app "minus" [a, b]) :: todo, vals =>
      expandWork (.visit a :: .visit b :: .finish .sub :: todo) vals
  | .visit (.app "divide" [a, b]) :: todo, vals =>
      let denominator := simplify b
      expandWork (.visit a :: .finish (.divide denominator) :: todo) vals
  | .visit (.app "power" [a, .int n]) :: todo, vals =>
      expandWork (.visit a :: .finish (.power n) :: todo) vals
  | .visit (.app fn es) :: todo, vals =>
      expandWork (.list es :: .finish (.app fn) :: todo) vals
  | .visit (.vec es) :: todo, vals =>
      expandWork (.list es :: .finish .vec :: todo) vals
  | .visit (.mat rs) :: todo, vals =>
      expandWork (.rows rs :: .finish .mat :: todo) vals
  | .visit e :: todo, vals => expandWork todo (.expr e :: vals)
  | .list [] :: todo, vals => expandWork todo (.exprs [] :: vals)
  | .list (e :: es) :: todo, vals =>
      expandWork (.visit e :: .list es :: .finish .cons :: todo) vals
  | .rows [] :: todo, vals => expandWork todo (.rows [] :: vals)
  | .rows (row :: rs) :: todo, vals =>
      expandWork (.list row :: .rows rs :: .finish .rowCons :: todo) vals
  | .finish op :: todo, vals =>
      match expandFinish op vals with
      | none => none
      | some next => expandWork todo next
termination_by todo _ => expandWeight todo
decreasing_by
  all_goals
    simp_wf
    simp [expandWeight, expandJobWeight] <;> omega

/-- A specification for arbitrary job and value stacks. Only the original
recursive specification interprets visits here; this definition is proof-only. -/
private noncomputable def expandSpec :
    List ExpandJob → List ExpandValue → Option (List ExpandValue)
  | [], vals => some vals
  | .visit e :: todo, vals => expandSpec todo (.expr (expandE e) :: vals)
  | .list es :: todo, vals => expandSpec todo (.exprs (expandL es) :: vals)
  | .rows rs :: todo, vals => expandSpec todo (.rows (rs.map expandL) :: vals)
  | .finish op :: todo, vals =>
      match expandFinish op vals with
      | none => none
      | some next => expandSpec todo next

/-- Kind: executable refinement.
Says: the single pending-job loop equals the recursive specification for all
pending jobs and values, including the same refusal on an invalid value stack.
Does not say: that distribution has bounded output size or that native compiler
replacement and stack use have been measured. -/
private theorem expandWork_eq (todo : List ExpandJob) (vals : List ExpandValue) :
    expandWork todo vals = expandSpec todo vals := by
  induction todo, vals using expandWork.induct <;>
    simp_all only [expandWork, expandSpec, expandFinish, expandE, expandL,
      List.map_nil, List.map_cons]
  assumption

/-- The compiled expression traversal. The fallback is unreachable by
`expandWork_eq`; it supplies the public function's total return type. -/
def expandEFast (e : Expr) : Expr :=
  match expandWork [.visit e] [] with
  | some [.expr result] => result
  | _ => e

/-- The compiled ordered list traversal; it has no native recursion per entry. -/
def expandLFast (es : List Expr) : List Expr :=
  match expandWork [.list es] [] with
  | some [.exprs result] => result
  | _ => es

/-- Kind: compiler refinement.
Says: the compiled expression traversal returns exactly the original expression.
Does not say: that the current algebraic rules are complete or that expansion
has bounded output size. -/
@[csimp] theorem expandE_eq_work : @expandE = @expandEFast := by
  funext e
  unfold expandEFast
  rw [expandWork_eq]
  simp [expandSpec]

/-- Kind: compiler refinement.
Says: the compiled list traversal preserves every entry and its order.
Does not say: that expression expansion has bounded output size. -/
@[csimp] theorem expandL_eq_work : @expandL = @expandLFast := by
  funext es
  unfold expandLFast
  rw [expandWork_eq]
  simp [expandSpec]

#print axioms expandWeight_drop
#print axioms expandWork_eq
#print axioms expandE_eq_work
#print axioms expandL_eq_work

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
