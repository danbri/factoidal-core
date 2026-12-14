/-
L4Factoidal.Math.Solve — equations of degree 1 and 2 in one variable, and numeric approximation.

`solveIn x lhs rhs` expands `lhs - rhs` (`Math/Expand.lean`) and reads it as a polynomial in `x`
with coefficients free of `x`:

- degree 1, `b x + c = 0`: the answer `-c / b`;
- degree 2, `a x^2 + b x + c = 0`: the discriminant `D = b^2 - 4 a c` (expanded). When `D` is a
  number: a negative `D` is refused ("no real solution"); a `D` that is the square of a rational
  gives the exact rational answers; any other `D` gives `(-b ± √D) / (2a)`. When `D` has symbols,
  the two answers are `(-b ± √D) / (2a)` in that form.
- degree 0, a degree above 2, or a term that is not a polynomial in `x` (`sin x`, `1/x`, `x^y`):
  refused, with the reason.

`solveRat x lhs rhs` gives the exact rational answers of an equation whose only symbol is `x`;
each one is checked by exact evaluation. Theorem `solveRat_sound`: every answer of `solveRat`
satisfies the equation: `lhs - rhs` evaluates to exactly 0 at `x = r`.

`approx env e`: the value of `e` as a double (`Float`), with `root`, `sin`, `cos`, `tan`, `exp`,
`ln` and non-integer powers, which the exact evaluator `MathML.eval` refuses. It is an
approximation for drawing, never an exact value.

Issue https://github.com/danbri/factoidal-core/issues/1593 (equation page: the thrown ball).

Does not say: that the symbolic answers `(-b ± √D) / (2a)` satisfy the equation (that needs the
rule `(√D)^2 = D`, which `simplify` does not have), that the case analysis of the symbolic
coefficients is complete (a coefficient with symbols may be 0 for some of their values), or
anything about the error of `approx`.
-/
import L4Factoidal.Math.Expand

namespace L4Factoidal.Math

open L4Factoidal.MathML

mutual

/-- Does the symbol `x` occur in the expression? -/
def occurs (x : String) : Expr → Bool
  | .sym s     => s == x
  | .app _ as  => occursL x as
  | .vec xs    => occursL x xs
  | .mat rws   => occursRows x rws
  | _          => false

def occursL (x : String) : List Expr → Bool
  | []     => false
  | h :: t => occurs x h || occursL x t

def occursRows (x : String) : List (List Expr) → Bool
  | []      => false
  | r :: rs => occursL x r || occursRows x rs

end

/-- Kind: termination bound.
Says: appending two pending lists costs at most their combined size measures.
Does not say: that native list allocation has a particular cost. -/
private theorem occursSizeAppend (as bs : List Expr) :
    sizeOf (as ++ bs) ≤ sizeOf as + sizeOf bs := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp [List.cons_append] <;> omega

/-- Kind: termination bound.
Says: flattening matrix rows does not increase the size measure.
Does not say: that flattening takes constant space. -/
private theorem occursSizeFlatten (rows : List (List Expr)) :
    sizeOf rows.flatten ≤ sizeOf rows := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have h := occursSizeAppend row rows.flatten
    simp [List.flatten_cons] <;> omega

/-- A single pending-expression loop; a successful symbol match ends it.
The well-founded measure is a proof obligation, not a runtime fuel cap. -/
def occursWork (x : String) : List Expr → Bool
  | [] => false
  | .sym s :: rest => s == x || occursWork x rest
  | .app _ args :: rest => occursWork x (args ++ rest)
  | .vec args :: rest => occursWork x (args ++ rest)
  | .mat rows :: rest => occursWork x (rows.flatten ++ rest)
  | .int _ :: rest => occursWork x rest
  | .rat _ _ :: rest => occursWork x rest
  | .bool _ :: rest => occursWork x rest
termination_by todo => sizeOf todo
decreasing_by
  all_goals
    (simp_wf <;> first
      | omega
      | (apply Nat.lt_of_le_of_lt (occursSizeAppend _ _) <;> omega)
      | (apply Nat.lt_of_le_of_lt (occursSizeAppend _ _) <;>
         apply Nat.lt_of_le_of_lt (Nat.add_le_add_right (occursSizeFlatten _) _) <;>
         omega))

/-- Kind: equivalence.
Says: the original list traversal distributes over concatenation.
Does not say: anything about the compiled stack. -/
private theorem occursL_append (x : String) (as bs : List Expr) :
    occursL x (as ++ bs) = (occursL x as || occursL x bs) := by
  induction as with
  | nil => simp [occursL]
  | cons a as ih =>
    simp only [List.cons_append, occursL, ih] <;>
      cases occurs x a <;> cases occursL x as <;> cases occursL x bs <;> rfl

/-- Kind: equivalence.
Says: flattening rows preserves the original occurrence verdict.
Does not say: anything about the matrix's shape. -/
private theorem occursL_flatten (x : String) (rows : List (List Expr)) :
    occursL x rows.flatten = occursRows x rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [List.flatten_cons, occursL_append, occursRows, ih]

/-- Kind: refinement.
Says: the pending-list loop gives the original occurrence result on every list.
Does not say: the compiled loop has a particular resource profile. -/
theorem occursWork_eq (x : String) : ∀ todo : List Expr,
    occursWork x todo = occursL x todo
  | [] => by simp only [occursWork, occursL]
  | .sym s :: rest => by
      simp only [occursWork, occursL, occurs, occursWork_eq x rest]
  | .app fn args :: rest => by
      simp only [occursWork, occursL, occurs, occursWork_eq x (args ++ rest), occursL_append]
  | .vec args :: rest => by
      simp only [occursWork, occursL, occurs, occursWork_eq x (args ++ rest), occursL_append]
  | .mat rows :: rest => by
      simp only [occursWork, occursL, occurs, occursWork_eq x (rows.flatten ++ rest),
        occursL_append, occursL_flatten]
  | .int n :: rest => by
      simp only [occursWork, occursL, occurs, occursWork_eq x rest, Bool.false_or]
  | .rat n d :: rest => by
      simp only [occursWork, occursL, occurs, occursWork_eq x rest, Bool.false_or]
  | .bool b :: rest => by
      simp only [occursWork, occursL, occurs, occursWork_eq x rest, Bool.false_or]
termination_by todo => sizeOf todo
decreasing_by
  all_goals
    (simp_wf <;> first
      | omega
      | (apply Nat.lt_of_le_of_lt (occursSizeAppend _ _) <;> omega)
      | (apply Nat.lt_of_le_of_lt (occursSizeAppend _ _) <;>
         apply Nat.lt_of_le_of_lt (Nat.add_le_add_right (occursSizeFlatten _) _) <;>
         omega))

def occursFast (x : String) (e : Expr) : Bool := occursWork x [e]

def occursRowsFast (x : String) (rows : List (List Expr)) : Bool :=
  occursWork x rows.flatten

/-- Kind: compiler refinement.
Says: the public expression search can use the single loop.
Does not say: that the compiler applied the replacement in every caller. -/
@[csimp] theorem occurs_eq_work : @occurs = @occursFast := by
  funext x e
  simpa only [occursFast, occursL, Bool.or_false] using (occursWork_eq x [e]).symm

/-- Kind: compiler refinement.
Says: the public list search can use the single loop.
Does not say: that native stack use has been measured. -/
@[csimp] theorem occursL_eq_work : @occursL = @occursWork := by
  funext x todo
  exact (occursWork_eq x todo).symm

/-- Kind: compiler refinement.
Says: the public row search can use the single loop.
Does not say: that native allocation has been measured. -/
@[csimp] theorem occursRows_eq_work : @occursRows = @occursRowsFast := by
  funext x rows
  simpa only [occursRowsFast, occursL_flatten] using (occursWork_eq x rows.flatten).symm

#print axioms occursSizeAppend
#print axioms occursSizeFlatten
#print axioms occursL_append
#print axioms occursL_flatten
#print axioms occursWork_eq
#print axioms occurs_eq_work
#print axioms occursL_eq_work
#print axioms occursRows_eq_work

#guard occurs "x" (.mat [[], [.vec [.int 0, .sym "x"]], [.sym "y"]])
#guard !(occurs "x" (.app "x" [.int 0, .rat 1 0, .bool true, .mat [[], [.sym "y"]]]))
#guard occursL "x" [.int 0, .mat [[], [.sym "x", .sym "x"]]]
#guard !(occursRows "x" [[], [.sym "y"], []])
#guard occursRows "x" (List.replicate 4096 [] ++ [[.sym "x"]])
#guard !(occursL "x" (List.replicate 4096 (.int 0)))

/-- The degree in `x` of one factor of a product, or `none` when it is not a power of `x` with a
    non-negative integer exponent and still mentions `x`. Degree 0: the factor is free of `x`. -/
def factorDeg (x : String) : Expr → Option Nat
  | .sym s => if s == x then some 1 else some 0
  | .app "power" [.sym s, .int n] =>
      if s == x then (if n ≥ 0 then some n.toNat else none) else some 0
  | e => if occurs x e then none else some 0

/-- One summand as (degree in `x`, coefficient), or `none`. -/
def termDeg (x : String) (t : Expr) : Option (Nat × Expr) :=
  let fs := match t with
    | .app "times" fs => fs
    | e               => [e]
  match fs.mapM (factorDeg x) with
  | none => none
  | some degs =>
      let coeff := simplify (.app "times" ((fs.zip degs).filterMap (fun (f, d) => if d == 0 then some f else none)))
      some (degs.foldl (· + ·) 0, coeff)

/-- The coefficients `[c0, c1, c2, ...]` of `e` as a polynomial in `x`, after `expand`. -/
def coeffsIn (x : String) (e : Expr) : Option (List Expr) := do
  let terms ← (summandsOf (expand e)).mapM (termDeg x)
  let deg := terms.foldl (fun m (d, _) => max m d) 0
  pure ((List.range (deg + 1)).map (fun k =>
    simplify (.app "plus" (terms.filterMap (fun (d, c) => if d == k then some c else none)))))

/-- The negation of an expression, normalised. -/
def negE (e : Expr) : Expr := expand (.app "times" [.int (-1), e])

/-- Is the leading numeric coefficient of a normalised expression negative? -/
def negLead (e : Expr) : Bool :=
  match splitCoeff e with
  | (some (n, _), _) => n < 0
  | _                => false

/-- `num / den`, with both negated when `den` has a negative coefficient (`v0 / g`, not
    `(-v0) / (-g)`), normalised. -/
def quotient (num den : Expr) : Expr :=
  let num := simplify num
  let den := simplify den
  if negLead den then expand (.app "divide" [negE num, negE den])
  else expand (.app "divide" [num, den])

/-- The two answers `(-b ± √D) / (2a)`. -/
def quadraticRoots (a b d : Expr) : List Expr :=
  let twoA := simplify (.app "times" [.int 2, a])
  [ quotient (.app "plus" [negE b, .app "root" [d]]) twoA,
    quotient (.app "minus" [negE b, .app "root" [d]]) twoA ]

/-- The answers of `lhs = rhs` for `x`, or the reason for a refusal. -/
def solveIn (x : String) (lhs rhs : Expr) : Except String (List Expr) :=
  match coeffsIn x (.app "minus" [lhs, rhs]) with
  | none => .error s!"not a polynomial in {x}"
  | some cs =>
    match cs with
    | [c0] =>
        if isZeroLit (simplify c0) then .error "every value is a solution" else .error s!"{x} does not occur"
    | [c0, c1] => .ok [quotient (negE c0) c1]
    | [c0, c1, c2] =>
        let d := expand (.app "minus" [.app "power" [c1, .int 2], .app "times" [.int 4, c2, c0]])
        match litValue d with
        | some v =>
            if v.1 < 0 then .error "no real solution"
            else match exactRootRat 2 v with
              | some r =>
                  let twoA := simplify (.app "times" [.int 2, c2])
                  let r1 := expand (.app "divide" [.app "plus" [negE c1, valueToLit r], twoA])
                  let r2 := expand (.app "divide" [.app "minus" [negE c1, valueToLit r], twoA])
                  .ok (if exprKey r1 == exprKey r2 then [r1] else [r1, r2])
              | none => .ok (quadraticRoots c2 c1 d)
        | none => .ok (quadraticRoots c2 c1 d)
    | _ => .error s!"degree {cs.length - 1} in {x}: only degree 1 and 2 are solved"

/-! ## Exact rational answers, checked -/

/-- The exact value of `e` at `x = r`, when `x` is its only symbol. -/
def evalAt (x : String) (e : Expr) (r : Int × Int) : Option (Int × Int) :=
  match eval (fun s => if s == x then some r else none) e with
  | some (.num v) => some v
  | _             => none

/-- The candidates: the rational answers that `solveIn` gives, as numbers. -/
def candidates (x : String) (lhs rhs : Expr) : List (Int × Int) :=
  match solveIn x lhs rhs with
  | .ok rs => rs.filterMap litValue
  | .error _ => []

/-- The exact rational answers of `lhs = rhs`, each checked by exact evaluation. -/
def solveRat (x : String) (lhs rhs : Expr) : List (Int × Int) :=
  (candidates x lhs rhs).filter (fun r => evalAt x (.app "minus" [lhs, rhs]) r == some (0, 1))

/-- Says: each answer `r` of `solveRat` satisfies the equation: `lhs - rhs` evaluates exactly to 0
    at `x = r`.
    Does not say: that `solveRat` finds every rational answer, or anything about irrational ones. -/
theorem solveRat_sound (x : String) (lhs rhs : Expr) (r : Int × Int)
    (h : r ∈ solveRat x lhs rhs) : evalAt x (.app "minus" [lhs, rhs]) r = some (0, 1) := by
  unfold solveRat at h
  have := (List.mem_filter.1 h).2
  simpa using this

#print axioms solveRat_sound

/-! ## Numeric approximation -/

/-- Apply the existing Float operation to an ordered list of evaluated arguments.
A refused argument refuses the whole application. -/
def approxApply (fn : String) (values : Option (List Float)) : Option Float :=
  match values with
  | none => none
  | some vs =>
    if fn == "plus" then some (vs.foldl (· + ·) 0)
    else if fn == "times" then some (vs.foldl (· * ·) 1)
    else match fn, vs with
      | "minus", [a]       => some (-a)
      | "minus", a :: t    => some (t.foldl (· - ·) a)
      | "divide", [a, b]   => if b == 0 then none else some (a / b)
      | "power", [a, b]    => some (Float.pow a b)
      | "root", [a]        => if a < 0 then none else some (Float.sqrt a)
      | "root", [n, a]     => if a < 0 || n == 0 then none else some (Float.pow a (1 / n))
      | "sin", [a]         => some (Float.sin a)
      | "cos", [a]         => some (Float.cos a)
      | "tan", [a]         => some (Float.tan a)
      | "exp", [a]         => some (Float.exp a)
      | "ln", [a]          => if a ≤ 0 then none else some (Float.log a)
      | "abs", [a]         => some (Float.abs a)
      | _, _               => none

/-- The value of `e` as a double, under the values `env` of its symbols. -/
def approx (env : String → Option Float) : Expr → Option Float
  | .int n   => some (Float.ofInt n)
  | .rat n d => if d == 0 then none else some (Float.ofInt n / Float.ofInt d)
  | .sym s   => env s
  | .bool _  => none
  | .vec _   => none
  | .mat _   => none
  | .app fn as =>
      approxApply fn (as.mapM (approx env))
decreasing_by
  all_goals
    simp_wf
    first
    | omega
    | (rename_i h; have := List.sizeOf_lt_of_mem h; omega)

/-- Evaluate arguments in order; the first refusal ends the traversal. -/
def approxL (env : String → Option Float) (as : List Expr) : Option (List Float) :=
  as.mapM (approx env)

/-- Equivalence (empty list).
Says: the actual argument traversal accepts the empty list.
Does not say: that an application of every operator accepts zero arguments. -/
theorem approxL_nil (env : String → Option Float) : approxL env [] = some [] := rfl

/-- Equivalence (one list step).
Says: the actual argument traversal has the original cons equation.
Does not say: that evaluation of one argument is constant-space or exact arithmetic. -/
theorem approxL_cons (env : String → Option Float) (e : Expr) (es : List Expr) :
    approxL env (e :: es) =
      (match approx env e, approxL env es with
       | some v, some vs => some (v :: vs)
       | _, _ => none) := by
  unfold approxL
  simp only [List.mapM_cons]
  cases approx env e <;> cases es.mapM (approx env) <;> rfl

/-- Linkage.
Says: applications use the actual ordered argument traversal and dispatcher.
Does not say: anything about numerical error or stack bounds in child evaluation. -/
theorem approx_app_ordered (env : String → Option Float) (fn : String) (as : List Expr) :
    approx env (.app fn as) = approxApply fn (approxL env as) := by
  simp only [approx, approxL]

#print axioms approxL_nil
#print axioms approxL_cons
#print axioms approx_app_ordered

#guard approxL (fun _ => none) [] == some []
#guard approxL (fun _ => none) [.int 3, .int 1, .int 3] == some [3, 1, 3]
#guard (approxL (fun _ => none) [.int 3, .sym "missing", .int 1]).isNone
#guard approx (fun _ => none) (.app "minus" [.int 10, .int 3, .int 2]) == some 5
#guard (approx (fun _ => none) (.app "plus" (List.replicate 4096 (.int 1)))) == some 4096
#guard (approx (fun _ => none) (.app "plus" [.int 1, .rat 1 0])).isNone

-- 2x - 6 = 0: x = 3, checked
#guard solveRat "x" (.app "minus" [.app "times" [.int 2, .sym "x"], .int 6]) (.int 0) == [(3, 1)]
-- x^2 = 4: x = 2 and x = -2, checked
#guard (solveRat "x" (.app "power" [.sym "x", .int 2]) (.int 4)).length == 2
-- x^2 = 2: no rational answer; the symbolic answers have a square root
#guard solveRat "x" (.app "power" [.sym "x", .int 2]) (.int 2) == []
#guard (match solveIn "x" (.app "power" [.sym "x", .int 2]) (.int 2) with
  | .ok [_, _] => true | _ => false)
-- x^2 = -1: refused
#guard (match solveIn "x" (.app "power" [.sym "x", .int 2]) (.int (-1)) with
  | .error e => e == "no real solution" | _ => false)
-- sin x = 0: refused
#guard (match solveIn "x" (.app "sin" [.sym "x"]) (.int 0) with
  | .error e => e == "not a polynomial in x" | _ => false)
-- √2 ≈ 1.41421
#guard (match approx (fun _ => none) (.app "root" [.int 2]) with
  | some v => (v - 1.41421356).abs < 1e-6 | none => false)

end L4Factoidal.Math
