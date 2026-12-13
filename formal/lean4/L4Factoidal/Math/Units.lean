/-
L4Factoidal.Math.Units — a dimension check for TOAN expressions.

Each symbol has a dimension: a vector of exponents over the seven SI base units, in the order
m, kg, s, A, K, mol, cd (SI Brochure, 9th edition, section 2.3.3). `dimOf` gives the dimension
of an expression, or refuses (`none`):

- a number is dimensionless; a symbol has the dimension it is declared with, and an undeclared
  symbol is refused;
- the arguments of `plus` and `minus` must have one dimension, which is the result;
- `times` adds the exponents, `divide` subtracts them, `power` with an integer literal `n`
  multiplies them by `n`, and a square `root` halves them when they are all even;
- any other function (`sin`, `exp`, `ln`, ...) needs dimensionless arguments and gives a
  dimensionless result.

Theorem `dimOf_plus_one_dimension`: when a sum is accepted with dimension `d`, every summand is
accepted with dimension `d`.

Issue https://github.com/danbri/factoidal-core/issues/1593 (equation page: the thrown ball).

Does not say: that a formula is physically right, or anything about units with a scale (km, g,
h), or about quantities of one dimension and different kinds (torque and energy).
-/
import L4Factoidal.MathML.Core

namespace L4Factoidal.Math.Units

open L4Factoidal.MathML

/-- Exponents over m, kg, s, A, K, mol, cd. -/
abbrev Dim := List Int

/-- The SI base unit symbols, in the order of a `Dim`. -/
def baseUnits : List String := ["m", "kg", "s", "A", "K", "mol", "cd"]

/-- The dimension of a pure number. -/
def one : Dim := [0, 0, 0, 0, 0, 0, 0]

def dimAdd (a b : Dim) : Dim := List.zipWith (· + ·) a b
def dimSub (a b : Dim) : Dim := List.zipWith (· - ·) a b
def dimScale (n : Int) (a : Dim) : Dim := a.map (n * ·)

/-- Half of each exponent, when all are even. -/
def dimHalf (a : Dim) : Option Dim :=
  if a.all (fun k => k % 2 == 0) then some (a.map (· / 2)) else none

/-- The one dimension of all the list's dimensions, or `none` when they differ or there are none. -/
def sameDim : Option (List Dim) → Option Dim
  | some (d :: ds) => if ds.all (· == d) then some d else none
  | _              => none

/-- The dimension of an expression, under the declared dimensions `u` of its symbols. -/
def dimOf (u : String → Option Dim) : Expr → Option Dim
  | .int _   => some one
  | .rat _ _ => some one
  | .bool _  => none
  | .sym s   => u s
  | .vec _   => none
  | .mat _   => none
  | .app fn as =>
      if fn == "plus" || fn == "minus" then sameDim (as.mapM (dimOf u))
      else if fn == "times" then (as.mapM (dimOf u)).map (fun ds => ds.foldl dimAdd one)
      else if fn == "divide" then
        match as.mapM (dimOf u) with
        | some [a, b] => some (dimSub a b)
        | _           => none
      else if fn == "power" then
        match as, as.mapM (dimOf u) with
        | [_, .int n], some [a, _] => some (dimScale n a)
        | _, some [a, b]           => if a == one && b == one then some one else none
        | _, _                     => none
      else if fn == "root" then
        match as.mapM (dimOf u) with
        | some [a] => dimHalf a
        | _        => none
      else
        match as.mapM (dimOf u) with
        | some ds => if ds.all (· == one) then some one else none
        | none    => none
decreasing_by
  all_goals
    simp_wf
    first
    | omega
    | (rename_i h; have := List.sizeOf_lt_of_mem h; omega)

/-- The dimensions of a list of expressions, or `none` when one is refused. -/
def dimsOf (u : String → Option Dim) (as : List Expr) : Option (List Dim) :=
  as.mapM (dimOf u)

/-- Equivalence (empty list).
Says: the actual traversal accepts an empty argument list.
Does not say: that each operator accepts zero arguments. -/
theorem dimsOf_nil (u : String → Option Dim) : dimsOf u [] = some [] := rfl

/-- Equivalence (one list step).
Says: dimensions are retained in order and any refused argument refuses the list.
Does not say: that declared dimensions are correct. -/
theorem dimsOf_cons (u : String → Option Dim) (e : Expr) (es : List Expr) :
    dimsOf u (e :: es) =
      (match dimOf u e, dimsOf u es with
       | some d, some ds => some (d :: ds)
       | _, _ => none) := by
  unfold dimsOf
  simp only [List.mapM_cons]
  cases dimOf u e <;> cases es.mapM (dimOf u) <;> rfl

#print axioms dimsOf_nil
#print axioms dimsOf_cons

theorem dimsOf_mem (u : String → Option Dim) :
    ∀ (as : List Expr) (ds : List Dim), dimsOf u as = some ds →
      ∀ a ∈ as, ∃ d, dimOf u a = some d ∧ d ∈ ds
  | [], _, _, a, ha => by simp at ha
  | x :: xs, ds, h, a, ha => by
      rw [dimsOf_cons] at h
      cases hx : dimOf u x with
      | none => simp [hx] at h
      | some d =>
        cases hxs : dimsOf u xs with
        | none => simp [hx, hxs] at h
        | some ds' =>
          simp [hx, hxs] at h
          subst h
          rcases List.mem_cons.1 ha with rfl | ha'
          · exact ⟨d, hx, by simp⟩
          · obtain ⟨d2, h2, h3⟩ := dimsOf_mem u xs ds' hxs a ha'
            exact ⟨d2, h2, by simp [h3]⟩

/-- Says: when a sum is accepted with dimension `d`, every summand has dimension `d`.
    Does not say: that the declared dimensions of the symbols are right. -/
theorem dimOf_plus_one_dimension (u : String → Option Dim) (as : List Expr) (d : Dim)
    (h : dimOf u (.app "plus" as) = some d) : ∀ a ∈ as, dimOf u a = some d := by
  intro a ha
  have h' : sameDim (dimsOf u as) = some d := by
    unfold dimOf at h; simpa [dimsOf] using h
  cases hds : dimsOf u as with
  | none => simp [hds, sameDim] at h'
  | some ds =>
    rw [hds] at h'
    match ds, h' with
    | d0 :: rest, h' =>
      simp only [sameDim] at h'
      split at h'
      · rename_i hall
        injection h' with h0
        subst h0
        obtain ⟨d2, h2, h3⟩ := dimsOf_mem u as _ hds a ha
        rcases List.mem_cons.1 h3 with rfl | hr
        · exact h2
        · have := List.all_eq_true.1 hall d2 hr
          simp at this
          rw [h2, this]
      · simp at h'

#print axioms dimOf_plus_one_dimension
#print axioms dimsOf_mem

/-! ## Reading and writing units -/

/-- One factor `m`, `s^-2` or `kg^2`: its dimension. -/
def factorDim (tok : String) : Option Dim :=
  let (base, pow) := match tok.splitOn "^" with
    | [b]    => (b, some (1 : Int))
    | [b, n] => (b, n.toInt?)
    | _      => ("", none)
  match pow, baseUnits.idxOf? base with
  | some n, some i => some ((List.range 7).map (fun j => if j == i then n else 0))
  | _, _           => none

/-- A product of factors separated by spaces (`kg m^2 s^-2`); `1` or the empty string is
    dimensionless. -/
def parseUnits (s : String) : Option Dim :=
  let toks := (s.splitOn " ").filter (fun t => !t.isEmpty && t != "1")
  toks.foldlM (fun acc t => (factorDim t).map (dimAdd acc)) one

/-- The units of a dimension, as `parseUnits` reads them; `1` when dimensionless. -/
def showUnits (d : Dim) : String :=
  let parts := (baseUnits.zip d).filterMap (fun (b, n) =>
    if n == 0 then none else if n == 1 then some b else some (b ++ "^" ++ toString n))
  if parts.isEmpty then "1" else String.intercalate " " parts

/-- Declarations `name=units;name=units` (for example `v0=m s^-1;g=m s^-2`). -/
def parseDecls (s : String) : Option (List (String × Dim)) :=
  ((s.splitOn ";").filter (fun t => !t.trimAscii.toString.isEmpty)).mapM (fun item =>
    match item.splitOn "=" with
    | [n, u] => (parseUnits u.trimAscii.toString).map (fun d => (n.trimAscii.toString, d))
    | _      => none)

#guard (parseUnits "kg m^2 s^-2").map showUnits == some "m^2 kg s^-2"
#guard parseUnits "furlong" == none
#guard (parseUnits "1") == some one

-- energy: (1/2) m v^2 + m g h, with m in kg, v in m/s, g in m/s^2, h in m
private def u0 : String → Option Dim := fun s =>
  ((parseDecls "m=kg;v=m s^-1;g=m s^-2;h=m").bind (fun l => l.lookup s))
#guard (dimOf u0 (.app "plus" [.app "times" [.rat 1 2, .sym "m", .app "power" [.sym "v", .int 2]],
  .app "times" [.sym "m", .sym "g", .sym "h"]])).map showUnits == some "m^2 kg s^-2"
-- energy plus a speed is refused
#guard dimOf u0 (.app "plus" [.app "times" [.sym "m", .sym "g", .sym "h"], .sym "v"]) == none

#guard dimsOf (fun _ => none) [] == some []
#guard dimsOf u0 [.sym "m", .sym "h", .sym "m"] == some [[0,1,0,0,0,0,0], [1,0,0,0,0,0,0], [0,1,0,0,0,0,0]]
#guard (dimsOf u0 [.sym "m", .sym "missing", .sym "h"]).isNone
#guard dimOf u0 (.app "times" (List.replicate 4096 (.int 1))) == some one
#guard dimsOf (fun _ => some [2,3]) [.sym "x", .int 1] == some [[2,3], one]

end L4Factoidal.Math.Units
