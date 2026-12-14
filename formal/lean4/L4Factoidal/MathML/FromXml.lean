/-
L4Factoidal.MathML.FromXml — Content MathML markup into the `Expr`
`Core.lean` evaluates.

Spec: MathML 3.0 (2nd Ed.) Chapter 4, Content Markup.

The XML is read by the project's own verified parser
(`L4Factoidal.XML.Parser`), not by a hand-rolled tag scanner. That
matters for the same reason it matters everywhere else in this tree:
entity references, CDATA, comments and attribute normalisation are the
parser's job, and a second, looser reader of the same syntax is a
second set of bugs.

## What a `<cn>` holds

Three forms, and they are not interchangeable:

  * default / `type="integer"` — a decimal integer;
  * `type="real"` — a decimal, possibly in E-notation, read as an
    EXACT rational (`3.14` is `157/50`, never a float);
  * `type="rational"` — two numbers separated by `<sep/>`.

A `<cn>` this module cannot read yields `none`, which the evaluator
reports as an undefined value rather than a zero.
-/
import L4Factoidal.MathML.Core
import L4Factoidal.MathML.Symbols
import L4Factoidal.XML.NamespaceView

namespace L4Factoidal.MathML

open L4Factoidal.XML

/-- Helpers consume the namespace-resolved vocabulary projection, not raw XML.
Foreign names retain their namespace marker and must never be prefix-stripped. -/
def localName (tag : String) : String := tag

def mathmlNamespace : String := "http://www.w3.org/1998/Math/MathML"

/-- The element children of a node, in order. Text between elements is
    dropped here — in Content markup it is either whitespace or the
    character data of a leaf, which the leaf readers take
    themselves. -/
def elementChildren : Node → List Node
  | .element _ _ cs => cs.filter (fun c => match c with
      | .element _ _ _ => true
      | _              => false)
  | _ => []

/-- All character data directly under a node, concatenated. -/
def textOf : Node → String
  | .element _ _ cs => cs.foldl (fun acc c => match c with
      | .text t  => acc ++ t
      | .cdata t => acc ++ t
      | _        => acc) ""
  | .text t  => t
  | .cdata t => t
  | _        => ""

/-- The pieces a `<cn type="rational">` separates with `<sep/>`. -/
def sepParts : Node → List String
  | .element _ _ cs =>
      (cs.foldl (fun (acc, cur) c => match c with
        | .element t _ _ => if localName t == "sep" then (acc ++ [cur], "") else (acc, cur)
        | .text t        => (acc, cur ++ t)
        | .cdata t       => (acc, cur ++ t)
        | _              => (acc, cur)) ([], "")).1
        ++ [(cs.foldl (fun (acc, cur) c => match c with
              | .element t _ _ => if localName t == "sep" then (acc ++ [cur], "") else (acc, cur)
              | .text t        => (acc, cur ++ t)
              | .cdata t       => (acc, cur ++ t)
              | _              => (acc, cur)) ([], "")).2]
  | _ => []


def attrOf (name : String) : Node → Option String
  | .element _ attrs _ => (attrs.find? (fun a => localName a.name == name)).map (·.value)
  | _ => none

private def trim (s : String) : String :=
  String.ofList ((s.toList.dropWhile (·.isWhitespace)).reverse.dropWhile (·.isWhitespace)).reverse

/-- Read a decimal numeral, with an optional fraction and an optional
    exponent, as an EXACT rational. `1.5e2` is `150`, not a float that
    happens to print that way. -/
def decimalToRat (s : String) : Option (Int × Int) :=
  let s := trim s
  let (mant, expPart) :=
    match s.toList.findIdx? (fun c => c == 'e' || c == 'E') with
    | some i => (String.ofList (s.toList.take i), String.ofList (s.toList.drop (i + 1)))
    | none   => (s, "")
  let exp : Int := if expPart == "" then 0 else (expPart.toInt?).getD 0
  if expPart != "" && (expPart.toInt?).isNone then none
  else
    let neg := mant.startsWith "-"
    let body := if neg || mant.startsWith "+" then String.ofList (mant.toList.drop 1) else mant
    let (ip, fp) := match body.splitOn "." with
      | [a]    => (a, "")
      | [a, b] => (a, b)
      | _      => (body, "")
    if ip == "" && fp == "" then none
    else if !(ip ++ fp).toList.all Char.isDigit then none
    else
      let digits := (ip ++ fp).toInt?.getD 0
      let scale : Int := exp - (fp.length : Int)
      let v : Int × Int :=
        if scale ≥ 0 then (digits * (10 : Int) ^ scale.toNat, 1)
        else (digits, (10 : Int) ^ scale.natAbs)
      some (normRat (if neg then -v.1 else v.1) v.2)

/-- Read one Content MathML node. `fuel` bounds the nesting; a
    document deeper than that is refused rather than looped over. -/
def exprOfFuel : Nat → Node → Option Expr
  | 0, _ => none
  | fuel + 1, n =>
  match n with
  | .element tag _ _ =>
      let ln := localName tag
      if ln == "math" || ln == "semantics" then
        match (elementChildren n).head? with
        | some c => exprOfFuel fuel c
        | none   => none
      else if ln == "cn" then
        match (attrOf "type" n).getD "integer" with
        | "rational" =>
            (match sepParts n with
             | [a, b] =>
                 match (trim a).toInt?, (trim b).toInt? with
                 | some x, some y => if y == 0 then none else some (.rat x y)
                 | _, _ => none
             | _ => none)
        | _ =>
            -- `integer` and `real` share a reader: an integer IS a
            -- decimal with no fraction, and reading them apart would
            -- reject `type="integer"` written as `42.0`.
            (decimalToRat (textOf n)).map (fun r =>
              if r.2 == 1 then Expr.int r.1 else Expr.rat r.1 r.2)
      -- §4.4.10.2 `<matrix>` is a list of `<matrixrow>`s; §4.4.10.1
      -- `<vector>` is a flat list. A `<matrix>` whose children are
      -- not all `<matrixrow>` is not read, rather than being read as
      -- a one-row matrix of whatever was there.
      else if ln == "matrix" then
        (let rws := (elementChildren n).map (fun r =>
           match r with
           | .element t _ _ =>
               if localName t == "matrixrow"
               then (elementChildren r).mapM (exprOfFuel fuel)
               else none
           | _ => none)
         (rws.mapM id).map Expr.mat)
      else if ln == "vector" then
        ((elementChildren n).mapM (exprOfFuel fuel)).map Expr.vec
      else if ln == "ci" then some (.sym (trim (textOf n)))
      -- MathML 3 section 4.2.3.1: a strict `csymbol` names a symbol of a content dictionary. Not
      -- applied, it is a truth value or `app "csymbol" [sym key]` (see `MathML/Strict.lean`); a
      -- symbol outside the table of `Symbols.lean` is not read.
      else if ln == "csymbol" then
        (match attrOf "cd" n with
         | some cd =>
             let name := trim (textOf n)
             if cd == "logic1" && name == "true" then some (.bool true)
             else if cd == "logic1" && name == "false" then some (.bool false)
             else (keyOf cd name).map (fun k => Expr.app "csymbol" [.sym k])
         | none => none)
      else if ln == "true" then some (.bool true)
      else if ln == "false" then some (.bool false)
      else if ln == "apply" then
        (match elementChildren n with
         | op :: rest =>
             -- The head: an operator element gives its name as the key; a `csymbol` with `cd` gives
             -- the key of that symbol; a `ci`, or a `csymbol` with no `cd`, gives its text as an
             -- identifier, and is refused when that text is a key of the table (it would be read
             -- as the operator).
             let ident (t : String) : Option String := if (symbolOf t).isNone then some t else none
             let fn? : Option String := match op with
               | .element t _ _ =>
                   let l := localName t
                   if l == "csymbol" then
                     (match attrOf "cd" op with
                      | some cd => keyOf cd (trim (textOf op))
                      | none    => ident (trim (textOf op)))
                   else if l == "ci" then ident (trim (textOf op))
                   else some l
               | _ => some ""
             -- `<degree>` wraps `root`'s index; it is passed as the
             -- FIRST argument, which is the shape `Core.eval` reads.
             let args := rest.map (fun c =>
               match c with
               | .element t _ _ =>
                   if localName t == "degree" then
                     match (elementChildren c).head? with
                     | some d => exprOfFuel fuel d
                     | none   => none
                   else exprOfFuel fuel c
               | _ => none)
             match fn?, args.mapM id with
             | some fn, some as => some (.app fn as)
             | _, _             => none
         | [] => none)
      else none
  | _ => none

/-! ## Stack-bounded expression reading

`exprOfFuel` remains the equations above. Its compiled replacement interprets
one layer at a time, with pending work and intermediate values on heap lists.
Matrix rows and `degree` wrappers retain the specification's fuel policy.
The costs and denotations below occur only in proofs; execution does not scan
a subtree to calculate a termination measure.
-/

private inductive ExprReadAction where
  | result (value : Option Expr)
  | child (node : Node)
  | vector (nodes : List Node)
  | matrix (rows : List Node)
  | application (fn : Option String) (args : List Node)

private def exprReadAction (n : Node) : ExprReadAction :=
  match n with
  | .element tag _ _ =>
      let ln := localName tag
      if ln == "math" || ln == "semantics" then
        match (elementChildren n).head? with
        | some c => .child c
        | none => .result none
      else if ln == "cn" then
        .result (match (attrOf "type" n).getD "integer" with
          | "rational" =>
              match sepParts n with
              | [a, b] =>
                  match (trim a).toInt?, (trim b).toInt? with
                  | some x, some y => if y == 0 then none else some (.rat x y)
                  | _, _ => none
              | _ => none
          | _ =>
              (decimalToRat (textOf n)).map (fun r =>
                if r.2 == 1 then Expr.int r.1 else Expr.rat r.1 r.2))
      else if ln == "matrix" then .matrix (elementChildren n)
      else if ln == "vector" then .vector (elementChildren n)
      else if ln == "ci" then .result (some (.sym (trim (textOf n))))
      else if ln == "csymbol" then
        .result (match attrOf "cd" n with
          | some cd =>
              let name := trim (textOf n)
              if cd == "logic1" && name == "true" then some (.bool true)
              else if cd == "logic1" && name == "false" then some (.bool false)
              else (keyOf cd name).map (fun k => Expr.app "csymbol" [.sym k])
          | none => none)
      else if ln == "true" then .result (some (.bool true))
      else if ln == "false" then .result (some (.bool false))
      else if ln == "apply" then
        match elementChildren n with
        | op :: rest =>
            let ident (t : String) : Option String :=
              if (symbolOf t).isNone then some t else none
            let fn? : Option String := match op with
              | .element t _ _ =>
                  let l := localName t
                  if l == "csymbol" then
                    match attrOf "cd" op with
                    | some cd => keyOf cd (trim (textOf op))
                    | none => ident (trim (textOf op))
                  else if l == "ci" then ident (trim (textOf op))
                  else some l
              | _ => some ""
            .application fn? rest
        | [] => .result none
      else .result none
  | _ => .result none

private def exprReadArg (degree : Bool) (n : Node) : Option Node :=
  if degree then
    match n with
    | .element t _ _ =>
        if localName t == "degree" then (elementChildren n).head? else some n
    | _ => none
  else some n

private def exprReadRow (n : Node) : Option (List Node) :=
  match n with
  | .element t _ _ =>
      if localName t == "matrixrow" then some (elementChildren n) else none
  | _ => none

private noncomputable def exprReadNodesSpec (fuel : Nat) (degree : Bool)
    (ns : List Node) : Option (List Expr) :=
  if degree then
    (ns.map (fun c =>
      match c with
      | .element t _ _ =>
          if localName t == "degree" then
            match (elementChildren c).head? with
            | some d => exprOfFuel fuel d
            | none => none
          else exprOfFuel fuel c
      | _ => none)).mapM id
  else ns.mapM (exprOfFuel fuel)

private noncomputable def exprReadRowsSpec (fuel : Nat)
    (rows : List Node) : Option (List (List Expr)) :=
  (rows.map (fun r =>
    match r with
    | .element t _ _ =>
        if localName t == "matrixrow"
        then (elementChildren r).mapM (exprOfFuel fuel)
        else none
    | _ => none)).mapM id

private noncomputable def exprReadActionSpec (fuel : Nat) : ExprReadAction → Option Expr
  | .result value => value
  | .child node => exprOfFuel fuel node
  | .vector nodes => (exprReadNodesSpec fuel false nodes).map Expr.vec
  | .matrix rows => (exprReadRowsSpec fuel rows).map Expr.mat
  | .application fn? args =>
      match fn?, exprReadNodesSpec fuel true args with
      | some fn, some es => some (.app fn es)
      | _, _ => none

/-- Kind: Refinement. Says: one-layer scheduling has the exact reader result.
Does not say: every XML node is accepted or every symbol is defined. -/
private theorem exprReadAction_spec (fuel : Nat) (n : Node) :
    exprReadActionSpec fuel (exprReadAction n) = exprOfFuel (fuel + 1) n := by
  cases n <;> simp only [exprReadAction, exprOfFuel]
  all_goals first | rfl | skip
  case element tag attrs children =>
    by_cases h0 : (localName tag == "math" || localName tag == "semantics") = true
    · simp only [h0, ↓reduceIte]
      cases (elementChildren (.element tag attrs children)).head? <;> rfl
    · simp only [h0]
      by_cases h1 : (localName tag == "cn") = true
      · simp only [h1, ↓reduceIte] <;> rfl
      · simp only [h1]
        by_cases h2 : (localName tag == "matrix") = true
        · simp only [h2, ↓reduceIte] <;> rfl
        · simp only [h2]
          by_cases h3 : (localName tag == "vector") = true
          · simp only [h3, ↓reduceIte] <;> rfl
          · simp only [h3]
            by_cases h4 : (localName tag == "ci") = true
            · simp only [h4, ↓reduceIte] <;> rfl
            · simp only [h4]
              by_cases h5 : (localName tag == "csymbol") = true
              · simp only [h5, ↓reduceIte] <;> rfl
              · simp only [h5]
                by_cases h6 : (localName tag == "true") = true
                · simp only [h6, ↓reduceIte] <;> rfl
                · simp only [h6]
                  by_cases h7 : (localName tag == "false") = true
                  · simp only [h7, ↓reduceIte] <;> rfl
                  · simp only [h7]
                    by_cases h8 : (localName tag == "apply") = true
                    · simp only [h8, ↓reduceIte]
                      cases elementChildren (.element tag attrs children) <;> rfl
                    · simp only [h8] <;> rfl

/-- Kind: Refinement. Says: selecting an optional degree child and sequencing
the results is the original argument reader. Does not say: degree is a node
constructor accepted outside an application. -/
private theorem exprReadNodesSpec_eq (fuel : Nat) (degree : Bool) (nodes : List Node) :
    exprReadNodesSpec fuel degree nodes =
      nodes.mapM (fun n => (exprReadArg degree n).bind (exprOfFuel fuel)) := by
  cases degree with
  | false => rfl
  | true =>
    simp only [exprReadNodesSpec, ↓reduceIte, List.mapM_map,
      Function.comp_def, id_eq]
    apply congrArg (fun f : Node → Option Expr => nodes.mapM f)
    funext node
    cases node <;> simp only [exprReadArg, ↓reduceIte]
    all_goals first | rfl | skip
    split
    · split <;> simp_all
    · rfl

/-- Kind: Refinement. Says: validating a row before reading its cells gives the
original matrix reader. Does not say: accepted rows have equal lengths. -/
private theorem exprReadRowsSpec_eq (fuel : Nat) (rows : List Node) :
    exprReadRowsSpec fuel rows =
      rows.mapM (fun row => (exprReadRow row).bind (exprReadNodesSpec fuel false)) := by
  simp only [exprReadRowsSpec, List.mapM_map, Function.comp_def, id_eq]
  apply congrArg (fun f : Node → Option (List Expr) => rows.mapM f)
  funext row
  cases row <;> simp only [exprReadRow]
  all_goals first | rfl | (split <;> rfl)

/-- Kind: Invariant. Says: a list read exposes its head then its tail in order.
Does not say: siblings spend one another's fuel. -/
private theorem exprReadNodesSpec_cons (fuel : Nat) (degree : Bool)
    (node : Node) (nodes : List Node) :
    exprReadNodesSpec fuel degree (node :: nodes) =
      (exprReadArg degree node).bind (fun child =>
        (exprOfFuel fuel child).bind (fun e =>
          (exprReadNodesSpec fuel degree nodes).map (fun es => e :: es))) := by
  simp [exprReadNodesSpec_eq, List.mapM_cons, Option.bind_assoc,
    Option.map_eq_bind, Function.comp_def]

/-- Kind: Invariant. Says: a matrix read exposes one validated row then the rest.
Does not say: the row wrapper spends additional expression fuel. -/
private theorem exprReadRowsSpec_cons (fuel : Nat) (row : Node) (rows : List Node) :
    exprReadRowsSpec fuel (row :: rows) =
      (exprReadRow row).bind (fun nodes =>
        (exprReadNodesSpec fuel false nodes).bind (fun es =>
          (exprReadRowsSpec fuel rows).map (fun rs => es :: rs))) := by
  simp [exprReadRowsSpec_eq, List.mapM_cons, Option.bind_assoc,
    Option.map_eq_bind, Function.comp_def]

private inductive ExprReadTask where
  | read (fuel : Nat) (node : Node)
  | nodes (fuel : Nat) (degree : Bool) (nodes : List Node)
  | rows (fuel : Nat) (rows : List Node)
  | consExpr
  | consRow
  | vector
  | application (fn : String)
  | matrix

private inductive ExprReadValue where
  | expr (value : Expr)
  | exprs (values : List Expr)
  | rows (values : List (List Expr))

private inductive ExprReadStep where
  | done (result : Option (List ExprReadValue))
  | next (tasks : List ExprReadTask) (values : List ExprReadValue)

private def exprReadStep (tasks : List ExprReadTask)
    (values : List ExprReadValue) : ExprReadStep :=
  match tasks with
  | [] => .done (some values)
  | task :: tasks =>
      match task with
      | .read 0 _ => .done none
      | .read (fuel + 1) node =>
          match exprReadAction node with
          | .result none => .done none
          | .result (some e) => .next tasks (.expr e :: values)
          | .child child => .next (.read fuel child :: tasks) values
          | .vector nodes => .next (.nodes fuel false nodes :: .vector :: tasks) values
          | .matrix rows => .next (.rows fuel rows :: .matrix :: tasks) values
          | .application none _ => .done none
          | .application (some fn) args =>
              .next (.nodes fuel true args :: .application fn :: tasks) values
      | .nodes _ _ [] => .next tasks (.exprs [] :: values)
      | .nodes fuel degree (node :: nodes) =>
          match exprReadArg degree node with
          | none => .done none
          | some child =>
              .next (.read fuel child :: .nodes fuel degree nodes :: .consExpr :: tasks) values
      | .rows _ [] => .next tasks (.rows [] :: values)
      | .rows fuel (row :: rows) =>
          match exprReadRow row with
          | none => .done none
          | some nodes =>
              .next (.nodes fuel false nodes :: .rows fuel rows :: .consRow :: tasks) values
      | .consExpr =>
          match values with
          | .exprs es :: .expr e :: values => .next tasks (.exprs (e :: es) :: values)
          | _ => .done none
      | .consRow =>
          match values with
          | .rows rows :: .exprs row :: values => .next tasks (.rows (row :: rows) :: values)
          | _ => .done none
      | .vector =>
          match values with
          | .exprs es :: values => .next tasks (.expr (.vec es) :: values)
          | _ => .done none
      | .application fn =>
          match values with
          | .exprs es :: values => .next tasks (.expr (.app fn es) :: values)
          | _ => .done none
      | .matrix =>
          match values with
          | .rows rows :: values => .next tasks (.expr (.mat rows) :: values)
          | _ => .done none

private noncomputable def exprReadNodesCost (cost : Node → Nat) (degree : Bool) :
    List Node → Nat
  | [] => 1
  | node :: nodes =>
      match exprReadArg degree node with
      | none => 1
      | some child => cost child + exprReadNodesCost cost degree nodes + 2

private noncomputable def exprReadRowsCost (cost : Node → Nat) : List Node → Nat
  | [] => 1
  | row :: rows =>
      match exprReadRow row with
      | none => 1
      | some nodes => exprReadNodesCost cost false nodes + exprReadRowsCost cost rows + 2

private noncomputable def exprReadCost : Nat → Node → Nat
  | 0, _ => 1
  | fuel + 1, node =>
      match exprReadAction node with
      | .result _ => 1
      | .child child => exprReadCost fuel child + 1
      | .vector nodes => exprReadNodesCost (exprReadCost fuel) false nodes + 2
      | .matrix rows => exprReadRowsCost (exprReadCost fuel) rows + 2
      | .application none _ => 1
      | .application (some _) args => exprReadNodesCost (exprReadCost fuel) true args + 2

private noncomputable def exprReadTaskCost : ExprReadTask → Nat
  | .read fuel node => exprReadCost fuel node
  | .nodes fuel degree nodes => exprReadNodesCost (exprReadCost fuel) degree nodes
  | .rows fuel rows => exprReadRowsCost (exprReadCost fuel) rows
  | _ => 1

private noncomputable def exprReadTasksCost : List ExprReadTask → Nat
  | [] => 0
  | task :: tasks => exprReadTaskCost task + exprReadTasksCost tasks

/-- Kind: Invariant. Says: each scheduled transition strictly reduces its
proof-only work bound. Does not say: the bound is calculated during execution. -/
private theorem exprReadStep_decreases (tasks : List ExprReadTask)
    (values : List ExprReadValue) (nextTasks : List ExprReadTask)
    (nextValues : List ExprReadValue)
    (h : exprReadStep tasks values = .next nextTasks nextValues) :
    exprReadTasksCost nextTasks < exprReadTasksCost tasks := by
  cases tasks with
  | nil => simp [exprReadStep] at h
  | cons task tasks =>
    cases task with
    | read fuel node =>
      cases fuel with
      | zero => simp [exprReadStep] at h
      | succ fuel =>
        simp only [exprReadStep] at h
        split at h
        all_goals cases h
        all_goals simp_all [exprReadTasksCost, exprReadTaskCost, exprReadCost]
        all_goals omega
    | nodes fuel degree nodes =>
      cases nodes with
      | nil =>
        simp_all [exprReadStep, exprReadTasksCost, exprReadTaskCost, exprReadNodesCost]
      | cons node nodes =>
        simp only [exprReadStep] at h
        split at h
        all_goals cases h
        all_goals simp_all [exprReadTasksCost, exprReadTaskCost, exprReadNodesCost]
        all_goals omega
    | rows fuel rows =>
      cases rows with
      | nil =>
        simp_all [exprReadStep, exprReadTasksCost, exprReadTaskCost, exprReadRowsCost]
      | cons row rows =>
        simp only [exprReadStep] at h
        split at h
        all_goals cases h
        all_goals simp_all [exprReadTasksCost, exprReadTaskCost, exprReadRowsCost]
        all_goals omega
    | consExpr | consRow | vector | application fn | matrix =>
      simp only [exprReadStep] at h
      split at h
      all_goals simp_all [exprReadTasksCost, exprReadTaskCost]

private def exprReadLoop (tasks : List ExprReadTask)
    (values : List ExprReadValue) : Option (List ExprReadValue) :=
  match _h : exprReadStep tasks values with
  | .done result => result
  | .next nextTasks nextValues => exprReadLoop nextTasks nextValues
termination_by exprReadTasksCost tasks
decreasing_by exact exprReadStep_decreases tasks values nextTasks nextValues _h

private noncomputable def exprReadTaskSpec (task : ExprReadTask)
    (values : List ExprReadValue) : Option (List ExprReadValue) :=
  match task with
  | .read fuel node => (exprOfFuel fuel node).map (fun e => .expr e :: values)
  | .nodes fuel degree nodes =>
      (exprReadNodesSpec fuel degree nodes).map (fun es => .exprs es :: values)
  | .rows fuel rows => (exprReadRowsSpec fuel rows).map (fun rows => .rows rows :: values)
  | .consExpr =>
      match values with
      | .exprs es :: .expr e :: values => some (.exprs (e :: es) :: values)
      | _ => none
  | .consRow =>
      match values with
      | .rows rows :: .exprs row :: values => some (.rows (row :: rows) :: values)
      | _ => none
  | .vector =>
      match values with
      | .exprs es :: values => some (.expr (.vec es) :: values)
      | _ => none
  | .application fn =>
      match values with
      | .exprs es :: values => some (.expr (.app fn es) :: values)
      | _ => none
  | .matrix =>
      match values with
      | .rows rows :: values => some (.expr (.mat rows) :: values)
      | _ => none

private noncomputable def exprReadTasksSpec :
    List ExprReadTask → List ExprReadValue → Option (List ExprReadValue)
  | [], values => some values
  | task :: tasks, values =>
      (exprReadTaskSpec task values).bind (exprReadTasksSpec tasks)

/-- Kind: Refinement. Says: scheduling one command preserves the exact pending
reader result, including failure. Does not say: malformed internal stacks occur. -/
private theorem exprReadStep_spec (tasks : List ExprReadTask)
    (values : List ExprReadValue) :
    exprReadTasksSpec tasks values =
      match exprReadStep tasks values with
      | .done result => result
      | .next nextTasks nextValues => exprReadTasksSpec nextTasks nextValues := by
  cases tasks with
  | nil => rfl
  | cons task tasks =>
    cases task with
    | read fuel node =>
      cases fuel with
      | zero => rfl
      | succ fuel =>
        simp only [exprReadTasksSpec, exprReadTaskSpec, ← exprReadAction_spec]
        cases h : exprReadAction node with
        | result result =>
            cases result <;> simp [exprReadStep, h, exprReadActionSpec]
        | child child =>
            simp [exprReadStep, h, exprReadActionSpec, exprReadTasksSpec, exprReadTaskSpec]
        | vector nodes =>
            cases hr : exprReadNodesSpec fuel false nodes <;>
              simp [exprReadStep, h, exprReadActionSpec, exprReadTasksSpec, exprReadTaskSpec, hr]
        | matrix rows =>
            cases hr : exprReadRowsSpec fuel rows <;>
              simp [exprReadStep, h, exprReadActionSpec, exprReadTasksSpec, exprReadTaskSpec, hr]
        | application fn args =>
            cases fn <;> cases hr : exprReadNodesSpec fuel true args <;>
              simp [exprReadStep, h, exprReadActionSpec, exprReadTasksSpec, exprReadTaskSpec, hr]
    | nodes fuel degree nodes =>
      cases nodes with
      | nil => simp [exprReadStep, exprReadTasksSpec, exprReadTaskSpec, exprReadNodesSpec]
      | cons node nodes =>
        cases ha : exprReadArg degree node with
        | none =>
          simp [exprReadStep, exprReadTasksSpec, exprReadTaskSpec, exprReadNodesSpec_cons, ha]
        | some child =>
          cases hc : exprOfFuel fuel child <;>
            cases hr : exprReadNodesSpec fuel degree nodes <;>
            simp [exprReadStep, exprReadTasksSpec, exprReadTaskSpec, exprReadNodesSpec_cons,
              ha, hc, hr]
    | rows fuel rows =>
      cases rows with
      | nil => simp [exprReadStep, exprReadTasksSpec, exprReadTaskSpec, exprReadRowsSpec]
      | cons row rows =>
        cases ha : exprReadRow row with
        | none =>
          simp [exprReadStep, exprReadTasksSpec, exprReadTaskSpec, exprReadRowsSpec_cons, ha]
        | some nodes =>
          cases hc : exprReadNodesSpec fuel false nodes <;>
            cases hr : exprReadRowsSpec fuel rows <;>
            simp [exprReadStep, exprReadTasksSpec, exprReadTaskSpec, exprReadRowsSpec_cons,
              ha, hc, hr]
    | consExpr | consRow | vector | application fn | matrix =>
      simp only [exprReadTasksSpec, exprReadTaskSpec, exprReadStep]
      split <;> rfl

/-- Kind: Refinement. Says: the tail loop equals the pending specification for
every command and value stack. Does not say: native stack usage follows from
kernel equality alone; the compiled call graph is checked separately. -/
private theorem exprReadLoop_spec (tasks : List ExprReadTask)
    (values : List ExprReadValue) :
    exprReadLoop tasks values = exprReadTasksSpec tasks values := by
  induction tasks, values using exprReadLoop.induct with
  | case1 tasks values result h =>
      have hs := exprReadStep_spec tasks values
      simp only [h] at hs
      rw [exprReadLoop, h]
      exact hs.symm
  | case2 tasks values nextTasks nextValues h ih =>
      have hs := exprReadStep_spec tasks values
      simp only [h] at hs
      rw [exprReadLoop, h]
      exact ih.trans hs.symm

/-- The executable reader stores pending traversal and reconstruction on lists.
Traversal recurses only through the direct tail call in `exprReadLoop`. -/
def exprOfFuelWorklist (fuel : Nat) (node : Node) : Option Expr :=
  match exprReadLoop [.read fuel node] [] with
  | some [.expr e] => some e
  | _ => none

/-- Kind: Refinement. Says: the compiled worklist preserves every reader result
at every fuel, including degree and matrix-row fuel sharing, argument order and
rejection. Does not say: a rejected expression denotes a value or that this is
the XML parser's depth bound. -/
@[csimp] theorem exprOfFuel_eq_worklist : @exprOfFuel = @exprOfFuelWorklist := by
  funext fuel node
  simp only [exprOfFuelWorklist, exprReadLoop_spec, exprReadTasksSpec, exprReadTaskSpec]
  cases exprOfFuel fuel node <;> rfl

#print axioms exprReadAction_spec
#print axioms exprReadNodesSpec_eq
#print axioms exprReadRowsSpec_eq
#print axioms exprReadNodesSpec_cons
#print axioms exprReadRowsSpec_cons
#print axioms exprReadStep_decreases
#print axioms exprReadStep_spec
#print axioms exprReadLoop_spec
#print axioms exprOfFuel_eq_worklist


/-- The most nested elements that `exprOf` reads; a deeper document is refused (`none`). -/
def maxDepth : Nat := 10000

/-- Read one Content MathML node, at most `maxDepth` elements deep. -/
def exprOf (n : Node) : Option Expr := exprOfFuel maxDepth n

/-- Parse a Content MathML document and read its expression. -/
def parseMathML (src : String) : Option Expr :=
  match parseNamespaceView src with
  | .error _ => none
  | .ok view => exprOf (view.forVocabulary mathmlNamespace)

end L4Factoidal.MathML
