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

/-! ## Compiled dimension traversal

The recursive specification above remains unchanged. The compiled path uses
pending visits and finish operations, not the native call stack. Each finish
consumes exactly the results of its own arguments, in their original order.
The job weight is used only in proofs; it is not an executable fuel limit.
-/

private inductive DimJob where
  | visit (e : Expr)
  | finish (fn : String) (args : List Expr)

private noncomputable def dimJobWeight : DimJob → Nat
  | .visit e => 2 * sizeOf e + 1
  | .finish _ _ => 1

private noncomputable def dimWeight : List DimJob → Nat
  | [] => 0
  | j :: js => dimJobWeight j + dimWeight js

/-- Kind: termination measure.
Says: pending job weight is additive under append.
Does not say: how much memory append allocates. -/
private theorem dimWeight_append (a b : List DimJob) :
    dimWeight (a ++ b) = dimWeight a + dimWeight b := by
  induction a with
  | nil => simp [dimWeight]
  | cons j js ih => simp [dimWeight, ih, Nat.add_assoc]

/-- Kind: termination measure.
Says: visits of the children weigh no more than twice the list size.
Does not say: how much native memory is used. -/
private theorem dimWeight_map_le (args : List Expr) :
    dimWeight (args.map DimJob.visit) ≤ 2 * sizeOf args := by
  induction args with
  | nil => simp [dimWeight]
  | cons a args ih =>
    simp [dimWeight, dimJobWeight] <;> omega

/-- Kind: termination measure.
Says: replacing a visit by its arguments and a finish reduces the weight.
Does not say: that the native stack bound has been measured. -/
private theorem dimWeight_expand (fn : String) (args : List Expr) (todo : List DimJob) :
    dimWeight (args.map DimJob.visit ++ .finish fn args :: todo) <
      dimWeight (.visit (.app fn args) :: todo) := by
  rw [dimWeight_append]
  have h := dimWeight_map_le args
  simp [dimWeight, dimJobWeight] <;> omega

/-- Kind: termination measure.
Says: removing any pending job strictly reduces the weight.
Does not say: anything about the cost of its operation. -/
private theorem dimWeight_drop (j : DimJob) (todo : List DimJob) :
    dimWeight todo < dimWeight (j :: todo) := by
  cases j <;> simp [dimWeight, dimJobWeight] <;> omega

private def dimApply (fn : String) (args : List Expr) (ds : Option (List Dim)) : Option Dim :=
  if fn == "plus" || fn == "minus" then sameDim ds
  else if fn == "times" then ds.map (fun dims => dims.foldl dimAdd one)
  else if fn == "divide" then
    match ds with
    | some [a, b] => some (dimSub a b)
    | _ => none
  else if fn == "power" then
    match args, ds with
    | [_, .int n], some [a, _] => some (dimScale n a)
    | _, some [a, b] => if a == one && b == one then some one else none
    | _, _ => none
  else if fn == "root" then
    match ds with
    | some [a] => dimHalf a
    | _ => none
  else
    match ds with
    | some dims => if dims.all (· == one) then some one else none
    | none => none

private def dimLeaf (u : String → Option Dim) : Expr → Option Dim
  | .int _ => some one
  | .rat _ _ => some one
  | .sym s => u s
  | _ => none

private def dimFinish (fn : String) (args : List Expr) (vals : List Dim) :
    Option (List Dim) :=
  (dimApply fn args (some (vals.take args.length).reverse)).map
    (fun d => d :: vals.drop args.length)

private def dimWork (u : String → Option Dim) :
    List DimJob → List Dim → Option (List Dim)
  | [], vals => some vals
  | .visit (.app fn args) :: todo, vals =>
      dimWork u (args.map DimJob.visit ++ .finish fn args :: todo) vals
  | .visit e :: todo, vals =>
      match dimLeaf u e with
      | none => none
      | some d => dimWork u todo (d :: vals)
  | .finish fn args :: todo, vals =>
      match dimFinish fn args vals with
      | none => none
      | some ds => dimWork u todo ds
termination_by todo _ => dimWeight todo
decreasing_by
  all_goals
    first
    | exact dimWeight_expand _ _ _
    | exact dimWeight_drop _ _
    | (simp_wf <;> first | exact dimWeight_expand _ _ _ | exact dimWeight_drop _ _)

/-- A specification for arbitrary pending jobs, using the original expression
evaluator for each visit. It is not used in the compiled entry point. -/
private noncomputable def dimSpec (u : String → Option Dim) :
    List DimJob → List Dim → Option (List Dim)
  | [], vals => some vals
  | .visit e :: todo, vals =>
      match dimOf u e with
      | none => none
      | some d => dimSpec u todo (d :: vals)
  | .finish fn args :: todo, vals =>
      match dimFinish fn args vals with
      | none => none
      | some ds => dimSpec u todo ds

/-- Kind: dispatcher equivalence.
Says: the original application uses the same ordered argument dimensions.
Does not say: that the mathematical rules cover every unit convention. -/
private theorem dimOf_app_eq (u : String → Option Dim) (fn : String) (args : List Expr) :
    dimOf u (.app fn args) = dimApply fn args (args.mapM (dimOf u)) := by
  conv =>
    lhs
    unfold dimOf
  rfl

/-- Kind: refusal.
Says: a refused argument list cannot give a dimension through any operator.
Does not say: that a successful argument list always gives a dimension. -/
private theorem dimApply_none (fn : String) (args : List Expr) :
    dimApply fn args none = none := by
  delta dimApply
  cases args with
  | nil => simp [sameDim]
  | cons a as =>
    cases as with
    | nil => simp [sameDim]
    | cons b bs => cases bs <;> cases b <;> simp [sameDim]

/-- Kind: result shape.
Says: a successful argument traversal yields one dimension per argument.
Does not say: that a dimension is always a seven-component vector. -/
private theorem dimMapLength (u : String → Option Dim) (args : List Expr) (ds : List Dim)
    (h : args.mapM (dimOf u) = some ds) : ds.length = args.length := by
  induction args generalizing ds with
  | nil => simp at h; subst ds; rfl
  | cons e es ih =>
    simp only [List.mapM_cons] at h
    cases he : dimOf u e with
    | none => simp [he] at h
    | some d =>
      cases hs : es.mapM (dimOf u) with
      | none => simp [he, hs] at h
      | some tail =>
        simp [he, hs] at h
        subst ds
        simp [ih _ hs]

/-- Kind: list boundary.
Says: taking and dropping the prefix length recover the two original lists.
Does not say: anything about allocation. -/
private theorem dimTakeDrop (pre suf : List Dim) :
    (pre ++ suf).take pre.length = pre ∧
      (pre ++ suf).drop pre.length = suf := by
  induction pre with
  | nil => simp
  | cons d ds ih => simp [ih.1, ih.2]

/-- Kind: ordered result equivalence.
Says: finishing an application consumes exactly its own reversed results.
Does not say: that the arbitrary stack is reachable from a public call. -/
private theorem dimFinish_exact (fn : String) (args : List Expr) (ds vals : List Dim)
    (h : ds.length = args.length) :
    dimFinish fn args (ds.reverse ++ vals) =
      (dimApply fn args (some ds)).map (fun d => d :: vals) := by
  have hl : args.length = ds.reverse.length := by simpa using h.symm
  unfold dimFinish
  rw [hl, (dimTakeDrop ds.reverse vals).1, (dimTakeDrop ds.reverse vals).2] <;> simp

/-- Kind: ordered traversal equivalence.
Says: visiting an argument list in order pushes its reversed results, or refuses.
Does not say: that visiting an arbitrary list uses bounded heap memory. -/
private theorem dimSpec_visits (u : String → Option Dim) (args : List Expr)
    (todo : List DimJob) (vals : List Dim) :
    dimSpec u (args.map DimJob.visit ++ todo) vals =
      match args.mapM (dimOf u) with
      | none => none
      | some ds => dimSpec u todo (ds.reverse ++ vals) := by
  induction args generalizing vals with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.cons_append, dimSpec, List.mapM_cons]
    cases he : dimOf u e with
    | none => simp [he]
    | some d =>
      simp only [he]
      rw [ih]
      cases hs : es.mapM (dimOf u) <;>
        simp [hs, List.reverse_cons, List.append_assoc]

/-- Kind: executable refinement.
Says: the pending-job loop equals the specification for every job and result stack.
Does not say: that the compiler applied the replacement or that runtime bounds
have been measured. -/
private theorem dimWork_eq (u : String → Option Dim) :
    ∀ (todo : List DimJob) (vals : List Dim), dimWork u todo vals = dimSpec u todo vals
  | [], vals => by simp [dimWork, dimSpec]
  | .visit (.app fn args) :: todo, vals => by
      simp only [dimWork, dimWork_eq u (args.map DimJob.visit ++ .finish fn args :: todo) vals,
        dimSpec_visits, dimSpec, dimOf_app_eq]
      cases h : args.mapM (dimOf u) with
      | none => simp [h, dimApply_none]
      | some ds =>
        simp only [h, dimFinish_exact fn args ds vals (dimMapLength u args ds h)]
        cases ha : dimApply fn args (some ds) <;> simp [ha]
  | .visit (.int n) :: todo, vals => by
      simp only [dimWork, dimLeaf, dimSpec, dimOf, dimWork_eq u todo (one :: vals)]
  | .visit (.rat n d) :: todo, vals => by
      simp only [dimWork, dimLeaf, dimSpec, dimOf, dimWork_eq u todo (one :: vals)]
  | .visit (.sym s) :: todo, vals => by
      simp only [dimWork, dimLeaf, dimSpec, dimOf]
      cases h : u s with
      | none => simp [h]
      | some d => simpa [h] using dimWork_eq u todo (d :: vals)
  | .visit (.bool b) :: todo, vals => by simp [dimWork, dimLeaf, dimSpec, dimOf]
  | .visit (.vec xs) :: todo, vals => by simp [dimWork, dimLeaf, dimSpec, dimOf]
  | .visit (.mat rows) :: todo, vals => by simp [dimWork, dimLeaf, dimSpec, dimOf]
  | .finish fn args :: todo, vals => by
      simp only [dimWork, dimSpec]
      cases h : dimFinish fn args vals with
      | none => simp [h]
      | some ds => simpa [h] using dimWork_eq u todo ds
termination_by todo _ => dimWeight todo
decreasing_by
  all_goals
    first
    | exact dimWeight_expand _ _ _
    | exact dimWeight_drop _ _
    | (simp_wf <;> first | exact dimWeight_expand _ _ _ | exact dimWeight_drop _ _)

/-- The compiled dimension evaluator with an explicit result stack. -/
def dimOfFast (u : String → Option Dim) (e : Expr) : Option Dim :=
  (dimWork u [.visit e] []).bind List.head?

/-- Kind: compiler refinement.
Says: the compiled entry point has exactly the original dimension or refusal.
Does not say: that the emitted binary uses the replacement, or that it is faster. -/
@[csimp] theorem dimOf_eq_fast : @dimOf = @dimOfFast := by
  funext u e
  unfold dimOfFast
  rw [dimWork_eq]
  cases h : dimOf u e <;> simp [dimSpec, h]

#print axioms dimWeight_append
#print axioms dimWeight_map_le
#print axioms dimWeight_expand
#print axioms dimWeight_drop
#print axioms dimOf_app_eq
#print axioms dimApply_none
#print axioms dimMapLength
#print axioms dimTakeDrop
#print axioms dimFinish_exact
#print axioms dimSpec_visits
#print axioms dimWork_eq
#print axioms dimOf_eq_fast

#guard dimOfFast (fun _ => none) (.app "times" []) == some one
#guard dimOfFast (fun _ => none) (.app "plus" []) == none
#guard dimOfFast (fun s => if s == "x" then some [2, 4] else some [1, 0])
    (.app "divide" [.sym "x", .sym "y"]) == some [1, 4]
#guard dimOfFast (fun _ => some [2, -4])
    (.app "power" [.sym "x", .int (-2)]) == some [-4, 8]
#guard dimOfFast (fun _ => none) (.app "times" [.int 0, .sym "missing"]) == none
#guard dimOfFast (fun _ => none) (.app "times" (List.replicate 4096 (.int 1))) == some one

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
