/-
L4Factoidal.Math.Diff — symbolic differentiation.

Port of `formal/fstar/Math.Diff.fst`. Total and structural — the
recursion is on the strict subterm ordering, no fuel.

## Soundness over coverage

A construct with no rule is returned WRAPPED in an explicit
`diff_unsupported` marker rather than given a guessed derivative.
`MathML.eval` has no rule for that function name, so it evaluates to
nothing: a missing rule can never masquerade as a wrong answer. That
is the whole design of this module, and it is why the marker is a
node in the result rather than a silent identity.

Rules, with respect to a symbol `x`:

  * constants and every other symbol → `0`; `x` itself → `1`;
  * `plus` (n-ary) → the sum of the derivatives;
  * `minus` (unary and binary) → negation and difference;
  * `times` (n-ary) → the FULL product rule;
  * `divide` → the quotient rule;
  * `power` → the power rule for a LITERAL exponent, and the general
    `f^g` logarithmic derivative otherwise;
  * `root` with one argument (square root), and with a positive
    integer degree;
  * `sin`, `cos`, `exp`, `ln`, `tan` → the chain rule.
-/
import L4Factoidal.Math.Simplify

namespace L4Factoidal.Math

open L4Factoidal.MathML

def eAdd (a b : Expr) : Expr := .app "plus" [a, b]
def eMul (a b : Expr) : Expr := .app "times" [a, b]
def ePow (a b : Expr) : Expr := .app "power" [a, b]
def eNeg (a : Expr) : Expr := .app "minus" [a]

/-- The explicit "no rule" marker. A function name `eval` does not
    know, so it reports the result undefined rather than producing a
    number. -/
def diffUnknown (e : Expr) : Expr := .app "diff_unsupported" [e]

/-- Kind: termination.
Says: a row selected from a matrix is strictly smaller than that matrix.
Does not say: that symbolic differentiation has a fixed resource bound. -/
private theorem rowSize_lt (row : List Expr) (rows : List (List Expr))
    (h : row ∈ rows) : sizeOf row < sizeOf (.mat rows : Expr) := by
  have hs : sizeOf row < sizeOf rows := by
    induction rows with
    | nil => simp at h
    | cons r rs ih =>
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · simp <;> omega
      · have ht := ih h
        simp <;> omega
  simp <;> omega

mutual

def diff (x : String) : Expr → Expr
  | .int _   => .int 0
  | .rat _ _ => .int 0
  | .bool _  => .int 0
  | .sym n   => if n == x then .int 1 else .int 0
  -- Differentiating a matrix or vector ENTRYWISE is the standard
  -- reading, and it is the only one this module can state without
  -- deciding what the term denotes. The shape is preserved.
  | .vec xs  => .vec (diffList x xs)
  | .mat rws => .mat (rws.attach.map (fun (row : {r : List Expr // r ∈ rws}) =>
      have hrow : sizeOf row.val < 1 + sizeOf rws := by
        simpa using rowSize_lt row.val rws row.property
      diffList x row.val))
  | .app "plus" args => .app "plus" (diffList x args)
  | .app "minus" args =>
      (match args with
       | [a]    => eNeg (diff x a)
       | [a, b] => .app "minus" [diff x a, diff x b]
       | _      => diffUnknown (.app "minus" args))
  | .app "times" args => .app "plus" (diffProd x [] args)
  | .app "divide" args =>
      (match args with
       -- (a'b - a b') / b^2
       | [a, b] => .app "divide"
           [ .app "minus" [eMul (diff x a) b, eMul a (diff x b)], ePow b (.int 2) ]
       | _ => diffUnknown (.app "divide" args))
  | .app "power" args =>
      (match args with
       | [a, b] =>
         (match b with
          -- The power rule for a CONSTANT literal exponent:
          -- d(a^n) = n * a^(n-1) * a'. Valid for every base.
          | .int n   => eMul (eMul (.int n) (ePow a (.int (n - 1)))) (diff x a)
          | .rat p q => eMul (eMul (.rat p q) (ePow a (.rat (p - q) q))) (diff x a)
          -- The general f^g = f^g * (g' ln f + g f'/f), sound where
          -- f is positive.
          | exponent =>
              let fg := ePow a exponent
              eMul fg (eAdd (eMul (diff x exponent) (.app "ln" [a]))
                            (eMul exponent (.app "divide" [diff x a, a]))))
       | _ => diffUnknown (.app "power" args))
  | .app "root" args =>
      (match args with
       -- sqrt a : a' / (2 sqrt a)
       | [a] => .app "divide" [diff x a, eMul (.int 2) (.app "root" [a])]
       | [.int k, a] =>
           if k > 0
           -- the k-th root is a^(1/k): (1/k) a^((1-k)/k) a'
           then eMul (eMul (.rat 1 k) (ePow a (.rat (1 - k) k))) (diff x a)
           else diffUnknown (.app "root" args)
       | _ => diffUnknown (.app "root" args))
  | .app "sin" args =>
      (match args with
       | [a] => eMul (.app "cos" [a]) (diff x a)
       | _   => diffUnknown (.app "sin" args))
  | .app "cos" args =>
      (match args with
       | [a] => eMul (eNeg (.app "sin" [a])) (diff x a)
       | _   => diffUnknown (.app "cos" args))
  | .app "exp" args =>
      (match args with
       | [a] => eMul (.app "exp" [a]) (diff x a)
       | _   => diffUnknown (.app "exp" args))
  | .app "ln" args =>
      (match args with
       | [a] => .app "divide" [diff x a, a]
       | _   => diffUnknown (.app "ln" args))
  | .app "tan" args =>
      (match args with
       | [a] => .app "divide" [diff x a, ePow (.app "cos" [a]) (.int 2)]
       | _   => diffUnknown (.app "tan" args))
  | .app fn args => diffUnknown (.app fn args)
termination_by e => sizeOf e
decreasing_by
  all_goals first
  | (simp_wf; assumption)
  | decreasing_tactic

def diffList (x : String) : List Expr → List Expr
  | []     => []
  | h :: t => diff x h :: diffList x t
termination_by xs => sizeOf xs

/-- The product rule for an n-ary product: the sum over `i` of the
    product with the `i`-th factor differentiated. `pre` accumulates
    the factors already passed, undifferentiated. -/
def diffProd (x : String) (pre : List Expr) : List Expr → List Expr
  | []       => []
  | a :: rest =>
      .app "times" (pre ++ (diff x a :: rest)) :: diffProd x (pre ++ [a]) rest
termination_by rest => sizeOf rest

end

/-- Tail-call over the remaining rows. The accumulator is in reverse order.
    This helper is outside the derivative's mutual recursion group: the
    matrix arm uses the ordered library map with row membership witnesses. -/
def diffRowsRev (x : String) (acc : List (List Expr)) : List (List Expr) → List (List Expr)
  | []      => acc.reverse
  | r :: rs => diffRowsRev x (diffList x r :: acc) rs

/-- Differentiate each row of a matrix in order. -/
def diffRows (x : String) (rows : List (List Expr)) : List (List Expr) :=
  diffRowsRev x [] rows

/-- Kind: refinement.
Says: the accumulator traversal preserves the reversed prefix and ordered row derivatives.
Does not say: that individual expression derivatives are constant-space or mathematically complete. -/
theorem diffRowsRev_eq (x : String) (acc rows : List (List Expr)) :
    diffRowsRev x acc rows = acc.reverse ++ rows.map (diffList x) := by
  induction rows generalizing acc with
  | nil => simp [diffRowsRev]
  | cons row rest ih =>
    simp [diffRowsRev, ih, List.reverse_cons, List.append_assoc]

/-- Kind: equivalence (empty list).
Says: the public traversal has the original empty-list equation.
Does not say: differentiation is complete. -/
theorem diffRows_nil (x : String) : diffRows x [] = [] := by
  simp [diffRows, diffRowsRev_eq]

/-- Kind: equivalence (one step).
Says: the public traversal preserves the original ordered cons equation.
Does not say: that the row operation has bounded stack use. -/
theorem diffRows_cons (x : String) (row : List Expr) (rest : List (List Expr)) :
    diffRows x (row :: rest) = diffList x row :: diffRows x rest := by
  simp [diffRows, diffRowsRev_eq]

/-- Kind: refinement.
Says: the traversal equals the original right-fold equations for every row list.
Does not say: the derivative rules are mathematically complete. -/
theorem diffRows_eq_foldr (x : String) (rows : List (List Expr)) :
    diffRows x rows = rows.foldr (fun row acc => diffList x row :: acc) [] := by
  induction rows with
  | nil => exact diffRows_nil x
  | cons row rest ih =>
    simp only [diffRows_cons, List.foldr_cons, ih]

/-- Kind: linkage.
Says: the matrix case of the actual derivative uses the same ordered traversal.
Does not say: the compiler emits a particular stack or memory profile. -/
theorem diff_mat_rows (x : String) (rows : List (List Expr)) :
    diff x (.mat rows) = .mat (diffRows x rows) := by
  simp only [diff, List.attach_map_val, diffRows, diffRowsRev_eq, List.reverse_nil, List.nil_append]

#print axioms rowSize_lt
#print axioms diffRowsRev_eq
#print axioms diffRows_nil
#print axioms diffRows_cons
#print axioms diffRows_eq_foldr
#print axioms diff_mat_rows

#guard (match diff "x" (.mat [[.sym "x", .int 7], [], [.sym "y"], [.sym "x", .int 7]]) with
  | .mat [[.int 1, .int 0], [], [.int 0], [.int 1, .int 0]] => true
  | _ => false)
#guard (match diff "x" (.mat [[.app "unrecognised" [.sym "x"]]]) with
  | .mat [[.app "diff_unsupported" [.app "unrecognised" [.sym "x"]]]] => true
  | _ => false)
#guard (diffRows "x" (List.replicate 4096 [.sym "x"])).length == 4096

#guard (match diff "x" (.mat [[.mat [[.sym "x"], []]], []]) with
  | .mat [[.mat [[.int 1], []]], []] => true
  | _ => false)

/-- The derivative, normalised. -/
def diffSimplified (x : String) (e : Expr) : Expr := simplify (diff x e)

end L4Factoidal.Math
