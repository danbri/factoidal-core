import L4Factoidal.Prim.StringFront
import Std.Data.HashMap

/-!
# L4Factoidal.JS.Syntax — abstract syntax of the ECMAScript core subset

Record: `docs/designissues/2026-11-08-lean-js-engine.md`.

The node names follow the ECMA-262 grammar (§13 expressions, §14 statements,
§15 functions). A function literal carries what the parser found about its body
(`FunDef`): the `var` names to hoist (§10.2.11 FunctionDeclarationInstantiation,
step 27), whether the body names `arguments`, and the strictness of its code
(§11.2.2). The evaluator does not walk a body again to find them.
-/

namespace L4Factoidal.JS

/-- Binary operators (§13.6 to §13.12). -/
inductive BinOp where
  | add | sub | mul | div | mod | exp
  | shl | sar | shr
  | lt | gt | le | ge | instanceof | inOp
  | eq | ne | seq | sne
  | band | bor | bxor
  deriving BEq, Repr, Inhabited, DecidableEq

/-- Short-circuit operators (§13.13). -/
inductive LogOp where
  | and | or | coalesce
  deriving BEq, Repr, Inhabited, DecidableEq

/-- Unary operators (§13.5). -/
inductive UnOp where
  | neg | plus | not | bnot | typeof | void | delete
  deriving BEq, Repr, Inhabited, DecidableEq

/-- `let`, `const` or `var`. -/
inductive DeclKind where
  | var | letK | constK
  deriving BEq, Repr, Inhabited, DecidableEq

/-- What kind of function a function literal makes (§10.2: `[[ThisMode]]`,
`[[ConstructorKind]]`, and whether it has `[[HomeObject]]`). -/
inductive FunKind where
  | normal | arrow | method
  /-- A class constructor; `derived` when the class has `extends`. -/
  | ctor (derived : Bool)
  deriving BEq, Repr, Inhabited, DecidableEq

/-- Members of a class body (§15.7). -/
inductive MemberKind where
  | method | getter | setter | field
  /-- `static { ... }` (§15.7.11 ClassStaticBlock). -/
  | staticBlock
  deriving BEq, Repr, Inhabited, DecidableEq

/-- The property key of a private name `#x` (§6.2.12): a string that starts with
U+10FFFE. Two classes with the same private name share it (record, section 5). A String
value never becomes such a key: `strKey` puts a mark before a string that starts with one of
the three reserved characters. -/
def privKey (name : String) : String := String.singleton (Char.ofNat 0x10FFFE) ++ name
/-- Slots of the register machine's global name cache (`HeapOf.globalCache`, `globalChain`); a
site's number is taken modulo this. -/
def globalCacheSize : Nat := 4096

def isPrivKey (k : String) : Bool := k.front == Char.ofNat 0x10FFFE

/-! ### Property keys of String values

A property key is a Lean `String`. Three first characters are reserved: U+10FFFF starts the key
of a Symbol (`symKey`, `Value.lean`), U+10FFFE the key of a private name (`privKey`), and
U+10FFFD (`strMark`) the key of a String value that itself starts with one of these three
characters. So the key of a String value (`strKey`) is never a Symbol's or a private name's
key, and different strings have different keys (`JS/Theorems.lean`: `strKey_not_priv`,
`strKey_not_sym`, `keyStr_strKey`, `strKey_injective`). Before 2026-11-14 a string's key was
the string, and `o["\u{10FFFE}x"]` named the private member `#x` (WPT `wasm/core/names.wast`:
an export name that starts with U+10FFFE). -/

/-- The mark before the key of a String value that starts with a reserved character. -/
def strMark : Char := Char.ofNat 0x10FFFD

/-- A first character that is reserved in property keys: U+10FFFD, U+10FFFE or U+10FFFF. -/
def keyReserved (c : Char) : Bool := c.toNat ≥ 0x10FFFD

/-- ToPropertyKey of a String value (§7.1.19): the string, with `strMark` before it when it
starts with a reserved character. -/
def strKey (s : String) : String :=
  if keyReserved s.front then String.singleton strMark ++ s else s

/-- The String value of a key that `strKey` made (the name a listing of keys gives). -/
def keyStr (k : String) : String :=
  if k.front == strMark then (k.drop 1).toString else k


/-- The names that the parser's reading of `for await` calls (`forAwaitStmt` in
`JS/Parser.lean`, `NativeX.forAwait`): hidden properties of the global object. They start
with U+10FFFE like a private name's key, so no identifier of source text is one of them. -/
def forAwaitFn (k : Nat) : String := privKey ("forAwait" ++ toString k)

/-- The name that the parser's reading of `using` and `await using` declarations calls
(`usingBlock` in `JS/Parser.lean`, `NativeX.usingOp`), with the operation's number as its
first argument: one hidden property of the global object, named like `forAwaitFn`. -/
def usingFn : String := privKey "using"

/-- JavaScript values (§6.1); see `Value.lean`. -/
inductive Value where
  | undef
  | null
  | bool (b : Bool)
  | num (n : Float)
  | str (s : String)
  | obj (id : Nat)
  /-- A Symbol (§6.1.5): its number in `Heap.syms`. -/
  | sym (id : Nat)
  /-- A BigInt (§6.1.6.2). -/
  | big (i : Int)
  /-- Not a language value: the content of a binding that is not initialised yet (the
  temporal dead zone). It never leaves an environment. -/
  | hole
  /-- Not a language value: a register of the register machine whose number is in the
  parallel float registers (`Instr`, `vmLoop`), not boxed. It never leaves the registers. -/
  | fl
  deriving Inhabited


/-- The instructions of the register machine (`JS/Compile.lean`, `vmLoop` in `Interp.lean`).
Registers are numbered within the frame; a jump's target is an index into the instructions. -/
inductive Instr where
  | move (dst src : Nat)
  | loadF (dst : Nat) (x : Float)
  | loadV (dst : Nat) (v : Value)
  | setHole (r : Nat)
  /-- ReferenceError unless register `r` is initialised (the temporal dead zone). -/
  | checkInit (r : Nat) (name : String)
  | add (dst a b : Nat)
  | sub (dst a b : Nat)
  | mul (dst a b : Nat)
  | div (dst a b : Nat)
  | lt (dst a b : Nat)
  | gt (dst a b : Nat)
  | le (dst a b : Nat)
  | ge (dst a b : Nat)
  | seq (dst a b : Nat)
  | sne (dst a b : Nat)
  /-- Any other binary operator, the general way. -/
  | binop (op : BinOp) (dst a b : Nat)
  /-- `x++` (`up`) or `x--` of the value in `src`: `old` gets the numeric value, `nw` the new
  one. A BigInt stays a BigInt. -/
  | inc (nw old src : Nat) (up : Bool)
  /-- `-a`, `+a`, `~a`, `typeof a`, `void a` (not `delete`). -/
  | unop (op : UnOp) (dst a : Nat)
  | not (dst a : Nat)
  | jmp (t : Nat)
  /-- Jump when register `a` is false (`jf`) or true (`jt`) after ToBoolean, or nullish. -/
  | jf (a t : Nat)
  | jt (a t : Nat)
  | jnull (a t : Nat)
  | jnotnull (a t : Nat)
  /-- Jump when NOT (a < b), and so on: the test of a conditional, with no boolean made. -/
  | jnlt (a b t : Nat)
  | jngt (a b t : Nat)
  | jnle (a b t : Nat)
  | jnge (a b t : Nat)
  /-- A step of the script's budget: the head of a loop. -/
  | tick
  /-- A global name; `site` numbers a slot of the global name cache (`HeapOf.globalCache`,
  `HeapOf.globalChain`), one for each site of the code (`Compile.globalSite`). -/
  | getGlobal (dst : Nat) (name : String) (site : Nat)
  | setGlobal (src : Nat) (name : String) (site : Nat)
  /-- `dst = a + k`, `a - k`, `a * k`: a number constant as an operand. -/
  | addK (dst a : Nat) (k : Float)
  | subK (dst a : Nat) (k : Float)
  | mulK (dst a : Nat) (k : Float)
  /-- Jump when NOT (a < k), and so on. -/
  | jnltK (a : Nat) (k : Float) (t : Nat)
  | jngtK (a : Nat) (k : Float) (t : Nat)
  | jnleK (a : Nat) (k : Float) (t : Nat)
  | jngeK (a : Nat) (k : Float) (t : Nat)
  /-- The name `typeof` sees: no error when it is not defined. -/
  | typeofGlobal (dst : Nat) (name : String)
  /-- A variable `hops` environments above the function's closure environment. -/
  | getUp (dst hops idx : Nat) (name : String)
  | setUp (src hops idx : Nat) (name : String)
  | getMember (dst o : Nat) (key : String)
  | setMember (o : Nat) (key : String) (src : Nat)
  | getIndex (dst o i : Nat)
  | setIndex (o i src : Nat)
  /-- Call register `f` with this `thisR` (`noReg`: undefined); the `n` arguments are in
  `base`, `base + 1`, ... `what` names the callee in an error. -/
  | call (dst f thisR base n : Nat) (what : String)
  | new (dst f base n : Nat) (what : String)
  /-- Return register `a` (`noReg`: undefined). -/
  | ret (a : Nat)
  | arr (dst base n : Nat)
  | obj (dst : Nat)
  | defProp (o : Nat) (key : String) (src : Nat)
  | throw (a : Nat)
  deriving Inhabited

/-- No register (a call with no `this`, a return with no value). -/
def noReg : Nat := 65535

/-- A function's code for the register machine. -/
structure Code where
  instrs : Array Instr := #[]
  /-- Registers of a frame: the parameters come first. -/
  nregs : Nat := 0
  nparams : Nat := 0
  /-- The parameters and `var`s: the registers a call clears. -/
  nvars : Nat := 0
  /-- The register that holds `this`, when the function uses it. -/
  thisReg : Option Nat := none
  strict : Bool := false
  isArrow : Bool := false
  name : String := ""
  deriving Inhabited

/-- What the name resolver (`JS/Resolve.lean`) found about a function. -/
structure FunInfo where
  /-- The names of the function's environment, in the order they are declared. -/
  layout : Array String := #[]
  /-- The number of parameters (when `plain`, the first `nParams` slots). -/
  nParams : Nat := 0
  /-- The parameters are plain distinct names with no initialisers or rest, and the
  function does not use `arguments`: the arguments array becomes the slots. -/
  plain : Bool := false
  /-- Nothing made during a call can hold its environment afterwards (no closure, class,
  generator, direct `eval`): the environment's slot is reused when the call returns. -/
  frameLocal : Bool := false
  /-- The function's code for the register machine, when it can be compiled. Made when the
  script is resolved or the realm decoded, with `Thunk.pure`. A lazy `Thunk.mk` (2026-11-27)
  saved that compile work at start, but the Lean runtime marks a forced thunk's value as shared
  between threads (`lean_thunk_get_core` calls `mark_mt`), so each instruction fetch became an
  atomic reference count update: a numeric loop took 1.9 times as long with almost the same
  instruction count (issue 471, record `2026-11-30-register-machine-step-cost.md`). -/
  code : Thunk (Option Code) := Thunk.pure none
  /-- Name to slot for a layout with many names (`FunInfo.indexOf`): every environment of the
  function shares it, so a name that the layout does not have is found absent with one hash
  and not with a comparison for each name. -/
  index : Option (Std.HashMap String Nat) := none
  /-- The function's source text (ECMA-262 §10.2 [[SourceText]], read by
  `Function.prototype.toString`, §20.2.3.5): the characters of the source from the start of the
  function's first token to the end of its body. "" when the parser did not record it (a
  function the engine made, a class constructor, a function of a decoded realm): then
  `toString` gives the NativeFunction form. -/
  source : String := ""
  deriving Inhabited

/-- Layouts with more names than this get an index (the same limit as `envIndexed` for an
environment that grows one name at a time). -/
def FunInfo.indexedFrom : Nat := 24

/-- The index of a layout: each name to its first slot; `none` for a short layout. -/
def FunInfo.indexOf (layout : Array String) : Option (Std.HashMap String Nat) :=
  if layout.size > FunInfo.indexedFrom then
    some ((layout.zipIdx).foldl (fun m (x, i) => if m.contains x then m else m.insert x i) {})
  else none

mutual
/-- Expressions. -/
inductive Expr where
  | num (n : Float)
  /-- A BigInt literal (§12.9.3, `123n`). -/
  | bigint (v : Nat)
  | str (s : String)
  | bool (b : Bool)
  | null
  | ident (name : String)
  /-- A literal value (number, string, `true`, `false`, `null`) already boxed: the resolver
  makes these, so evaluating a literal does not allocate. -/
  | lit (v : Value)
  /-- A name the resolver placed: `hops` environments up, slot `idx`. The evaluator checks
  the name in that slot, and looks the name up the plain way when they differ. -/
  | local (name : String) (hops idx : Nat)
  | this
  | array (elems : List Expr)
  | object (props : List PropDef)
  | func (f : FunDef)
  | unary (op : UnOp) (e : Expr)
  | binary (op : BinOp) (a b : Expr)
  | logical (op : LogOp) (a b : Expr)
  /-- `a = b` when `op` is `none`, else `a op= b`. -/
  | assign (op : Option BinOp) (target value : Expr)
  /-- `a &&= b`, `a ||= b`, `a ??= b`. -/
  | logAssign (op : LogOp) (target value : Expr)
  /-- Destructuring assignment `[a, b] = e`, `({a} = e)` (§13.15.5). -/
  | assignPat (p : Pat) (value : Expr)
  | update (pre inc : Bool) (target : Expr)
  | cond (c t e : Expr)
  | call (callee : Expr) (args : List Expr)
  | new (callee : Expr) (args : List Expr)
  /-- `o.name` -/
  | member (obj : Expr) (name : String)
  /-- `o[key]` -/
  | index (obj key : Expr)
  | seq (a b : Expr)
  /-- `...e` in an array literal or an argument list. -/
  | spread (e : Expr)
  /-- A template literal: the cooked strings and the substitutions between them. -/
  | template (cooked : List String) (subs : List Expr)
  /-- A tagged template: the tag, the cooked and raw strings, the substitutions. -/
  | tagged (tag : Expr) (cooked raw : List String) (subs : List Expr)
  | classE (c : ClassDef)
  | superCall (args : List Expr)
  | superMember (name : String)
  | superIndex (key : Expr)
  | newTarget
  /-- The number of arguments of the running call: what `arguments.length` reads in a function
  whose only use of `arguments` is to read its `length` (the resolver puts it there, so the
  function makes no arguments object and keeps its slot frame; issue 1098). -/
  | argCount
  /-- `yield e`, `yield* e` (§15.5). -/
  | yieldE (delegate : Bool) (arg : Option Expr)
  /-- A regular expression literal (§13.2.7): a new RegExp object at each evaluation. -/
  | regex (pattern flags : String)
  /-- Optional chaining (§13.3.9): `chain` is an OptionalExpression; inside it, `optBase e`
  is the value of `e`, and a nullish one ends the whole chain with `undefined`;
  `optCallee e` is the callee of `e?.()`. -/
  | chain (e : Expr)
  | optBase (e : Expr)
  | optCallee (e : Expr)

/-- A property definition in an object literal (§13.2.5). -/
inductive PropDef where
  | init (key : PropKey) (value : Expr)
  | getter (key : PropKey) (f : FunDef)
  | setter (key : PropKey) (f : FunDef)
  | spread (e : Expr)

/-- A literal property name, or a computed one. -/
inductive PropKey where
  | lit (s : String)
  | computed (e : Expr)

/-- A binding or assignment pattern (§14.3.3, §13.15.5). -/
inductive Pat where
  | id (name : String)
  /-- An assignment target that is not a name (`o.x`, `o[k]`), in assignment patterns. -/
  | target (e : Expr)
  | obj (props : List PatProp) (rest : Option Pat)
  | arr (elems : List (Option PatElem)) (rest : Option Pat)

inductive PatProp where
  | mk (key : PropKey) (value : Pat) (dflt : Option Expr)

inductive PatElem where
  | mk (p : Pat) (dflt : Option Expr)

/-- A function literal: declaration, expression, arrow, method, accessor or class
constructor. `params` are patterns with initialisers; `rest` is `...p`. -/
inductive FunDef where
  | mk (name : Option String) (params : List PatElem) (rest : Option Pat) (body : List Stmt)
      (vars : List String) (usesArgs : Bool) (strict : Bool) (kind : FunKind) (gen : Bool)
      (async : Bool) (info : FunInfo)

/-- A class (§15.7): name, heritage, constructor, members. A field is a member whose
function returns the initial value. -/
inductive ClassDef where
  | mk (name : Option String) (heritage : Option Expr) (ctor : Option FunDef)
      (members : List Member)

inductive Member where
  | mk (static : Bool) (kind : MemberKind) (key : PropKey) (f : FunDef)

/-- The `case` clauses of a `switch`; `none` is `default`. -/
inductive Case where
  | mk (test : Option Expr) (body : List Stmt)

/-- What a `for` statement starts with. -/
inductive ForInit where
  | decl (kind : DeclKind) (decls : List Decl)
  | expr (e : Expr)
  /-- `let` declarations whose loop has no closure: one environment serves every iteration
  (nothing can observe a per-iteration copy, §14.7.4.4). Made by the resolver. -/
  | letOnce (decls : List Decl)

/-- One declarator: `p = e`. -/
inductive Decl where
  | mk (target : Pat) (init : Option Expr)

/-- Statements. -/
inductive Stmt where
  | expr (e : Expr)
  | decl (kind : DeclKind) (decls : List Decl)
  | funDecl (name : String) (f : FunDef)
  | classDecl (name : String) (c : ClassDef)
  | ret (e : Option Expr)
  | ifS (c : Expr) (t : Stmt) (e : Option Stmt)
  | whileS (c : Expr) (body : Stmt)
  | doWhile (body : Stmt) (c : Expr)
  | forS (init : Option ForInit) (test update : Option Expr) (body : Stmt)
  /-- `for (p in o)` / `for (p of o)`: the binding kind (`none`: assignment) and pattern. -/
  | forIn (kind : Option DeclKind) (target : Pat) (obj : Expr) (body : Stmt)
  | forOf (kind : Option DeclKind) (target : Pat) (obj : Expr) (body : Stmt)
  | block (body : List Stmt)
  /-- A block whose environment no closure can hold: its slot is reused when it ends. -/
  | blockF (body : List Stmt)
  /-- A top-level loop with its code for the register machine, and the loop itself. -/
  | compiled (c : Code) (s : Stmt)
  | throwS (e : Expr)
  | tryS (body : List Stmt) (param : Option Pat) (handler : Option (List Stmt))
      (finalizer : Option (List Stmt))
  | brk (label : Option String)
  | cont (label : Option String)
  | labeled (label : String) (body : Stmt)
  | switchS (disc : Expr) (cases : List Case)
  /-- `with (o) s` (§14.11), sloppy mode only. -/
  | withS (obj : Expr) (body : Stmt)
  | empty
end

instance : Inhabited Expr := ⟨.null⟩
instance : Inhabited FunDef := ⟨.mk none [] none [] [] false false .normal false false {}⟩
instance : Inhabited Stmt := ⟨.empty⟩
instance : Inhabited PropDef := ⟨.init (.lit "") .null⟩
instance : Inhabited PropKey := ⟨.lit ""⟩
instance : Inhabited Case := ⟨.mk none []⟩
instance : Inhabited Pat := ⟨.id ""⟩
instance : Inhabited Decl := ⟨.mk (.id "") none⟩
instance : Inhabited ForInit := ⟨.expr .null⟩
instance : Inhabited ClassDef := ⟨.mk none none none []⟩

/-- The label of the statement the parser puts after a function declaration in a block of
code that is not strict (Annex B.3.3.1): `%annexB: f;`. When it runs, the function's `var`
binding gets the value the block's binding has (the evaluator's `labeled` case). Source text
cannot write the label. -/
def annexBLabel : String := "%annexB"

/-- The left operand of `#x in o` (§13.10.1), as the parser gives it: a member of the hole
(`Expr.ident ""`, which source text cannot write) named by the private name's key. The
evaluator tests that key itself; a String operand of `in` goes through `strKey`. -/
def privIn (key : String) : Expr := .member (.ident "") key

def FunDef.name : FunDef → Option String | .mk n .. => n
def FunDef.params : FunDef → List PatElem | .mk _ p .. => p
def FunDef.rest : FunDef → Option Pat | .mk _ _ r .. => r
def FunDef.body : FunDef → List Stmt | .mk _ _ _ b .. => b
def FunDef.vars : FunDef → List String | .mk _ _ _ _ v .. => v
def FunDef.usesArgs : FunDef → Bool | .mk _ _ _ _ _ u .. => u
def FunDef.strict : FunDef → Bool | .mk _ _ _ _ _ _ s _ _ _ _ => s
def FunDef.kind : FunDef → FunKind | .mk _ _ _ _ _ _ _ k _ _ _ => k
def FunDef.gen : FunDef → Bool | .mk _ _ _ _ _ _ _ _ g _ _ => g
def FunDef.async : FunDef → Bool | .mk _ _ _ _ _ _ _ _ _ a _ => a
def FunDef.info : FunDef → FunInfo | .mk _ _ _ _ _ _ _ _ _ _ i => i
def FunDef.arrow (f : FunDef) : Bool := f.kind == .arrow
def FunDef.withName (f : FunDef) (n : String) : FunDef :=
  match f with | .mk _ p r b v u s k g a i => .mk (some n) p r b v u s k g a i

/-- The `length` of a function: parameters before the first initialiser or rest (§15.1.5). -/
def FunDef.expectedArgs (f : FunDef) : Nat :=
  (f.params.takeWhile fun p => match p with | .mk _ none => true | .mk _ (some _) => false).length

mutual
/-- The names a pattern binds (§8.2.1 BoundNames). -/
def Pat.names : Pat → List String
  | .id x => [x]
  | .target _ => []
  | .obj ps r => Pat.propNames ps ++ Pat.restNames r
  | .arr es r => Pat.elemNames es ++ Pat.restNames r

def Pat.propNames : List PatProp → List String
  | [] => []
  | .mk _ v _ :: rest => v.names ++ Pat.propNames rest

def Pat.elemNames : List (Option PatElem) → List String
  | [] => []
  | none :: rest => Pat.elemNames rest
  | some (.mk p _) :: rest => p.names ++ Pat.elemNames rest

def Pat.restNames : Option Pat → List String
  | some p => p.names
  | none => []
end

def Decl.names : Decl → List String | .mk p _ => p.names

/-- A pattern that is a single name. -/
def Pat.name? : Pat → Option String
  | .id x => some x
  | _ => none

/-- A script: its statements, its `var` and top-level function names, strictness. -/
structure Script where
  body : List Stmt
  vars : List String
  strict : Bool
  deriving Inhabited

end L4Factoidal.JS

namespace L4Factoidal.JS
mutual
/-- The expression holds a `yield` outside nested functions. `fuel` bounds the
walk (out of fuel answers `true`, the safe side). -/
def Expr.hasYieldF : Nat → Expr → Bool
  | 0, _ => true
  | n + 1, e =>
    match e with
    | .yieldE .. => true
    | .num _ | .bigint _ | .str _ | .bool _ | .null | .ident _ | .local .. | .lit _ | .this | .newTarget | .argCount | .superMember _
    | .func _ | .regex _ _ => false
    | .classE (.mk _ h _ ms) =>
      -- the heritage and the computed keys run where the class is (§15.7.14); the bodies do not
      (match h with | some x => Expr.hasYieldF n x | none => false) || Member.anyYield n ms
    | .chain a | .optBase a | .optCallee a => Expr.hasYieldF n a
    | .array es | .template _ es | .superCall es | .tagged _ _ _ es => Expr.anyYield n es
    | .object ps => PropDef.anyYield n ps
    | .unary _ a | .update _ _ a | .spread a | .superIndex a | .member a _ => Expr.hasYieldF n a
    | .binary _ a b | .logical _ a b | .assign _ a b | .logAssign _ a b | .index a b | .seq a b =>
      Expr.hasYieldF n a || Expr.hasYieldF n b
    | .assignPat p v => Pat.hasYieldF n p || Expr.hasYieldF n v
    | .cond a b c => Expr.hasYieldF n a || Expr.hasYieldF n b || Expr.hasYieldF n c
    | .call f args | .new f args => Expr.hasYieldF n f || Expr.anyYield n args

/-- A `yield` in an assignment pattern: a computed key, a default, or a target's operands
(`[x = yield] = v`, `({[yield]: y} = v)`, `[o[yield]] = v`). -/
def Pat.hasYieldF : Nat → Pat → Bool
  | 0, _ => true
  | n + 1, p =>
    match p with
    | .id _ => false
    | .target e => Expr.hasYieldF n e
    | .obj ps r => PatProp.anyYield n ps || (match r with | some r => Pat.hasYieldF n r | none => false)
    | .arr es r => PatElem.anyYield n es || (match r with | some r => Pat.hasYieldF n r | none => false)

def PatProp.anyYield : Nat → List PatProp → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | n + 1, (.mk k p d) :: ps =>
    (match k with | .computed e => Expr.hasYieldF n e | _ => false) || Pat.hasYieldF n p ||
      (match d with | some e => Expr.hasYieldF n e | none => false) || PatProp.anyYield n ps

def PatElem.anyYield : Nat → List (Option PatElem) → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | n + 1, e :: es =>
    (match e with
      | some (.mk p d) => Pat.hasYieldF n p || (match d with | some e => Expr.hasYieldF n e | none => false)
      | none => false) || PatElem.anyYield n es

def Expr.anyYield : Nat → List Expr → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | n + 1, e :: es => Expr.hasYieldF n e || Expr.anyYield n es

def Member.anyYield : Nat → List Member → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | n + 1, m :: ms =>
    (match m with
      | .mk _ _ (.computed k) _ => Expr.hasYieldF n k
      | _ => false) || Member.anyYield n ms

def PropDef.anyYield : Nat → List PropDef → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | n + 1, p :: ps =>
    (match p with
      | .init (.computed k) v => Expr.hasYieldF n k || Expr.hasYieldF n v
      | .init _ v => Expr.hasYieldF n v
      | .spread e => Expr.hasYieldF n e
      | .getter (.computed k) _ | .setter (.computed k) _ => Expr.hasYieldF n k
      | _ => false) || PropDef.anyYield n ps

def Stmt.hasYieldF : Nat → Stmt → Bool
  | 0, _ => true
  | n + 1, s =>
    match s with
    | .expr e | .throwS e => Expr.hasYieldF n e
    | .decl _ ds => Decl.anyYield n ds
    | .classDecl _ c => Expr.hasYieldF n (.classE c)
    | .funDecl .. | .brk _ | .cont _ | .empty | .ret none => false
    | .ret (some e) => Expr.hasYieldF n e
    | .ifS c t e => Expr.hasYieldF n c || Stmt.hasYieldF n t ||
        (match e with | some e => Stmt.hasYieldF n e | none => false)
    | .whileS c b | .doWhile b c => Expr.hasYieldF n c || Stmt.hasYieldF n b
    | .forS i t u b =>
      (match i with
        | some (.expr e) => Expr.hasYieldF n e
        | some (.decl _ ds) | some (.letOnce ds) => Decl.anyYield n ds
        | none => false) ||
      (match t with | some e => Expr.hasYieldF n e | none => false) ||
      (match u with | some e => Expr.hasYieldF n e | none => false) || Stmt.hasYieldF n b
    | .forIn _ t o b | .forOf _ t o b => Pat.hasYieldF n t || Expr.hasYieldF n o || Stmt.hasYieldF n b
    | .block ss | .blockF ss => Stmt.anyYield n ss
    | .compiled _ s => Stmt.hasYieldF n s
    | .tryS b _ h f => Stmt.anyYield n b ||
        (match h with | some h => Stmt.anyYield n h | none => false) ||
        (match f with | some f => Stmt.anyYield n f | none => false)
    | .labeled _ b => Stmt.hasYieldF n b
    | .withS o b => Expr.hasYieldF n o || Stmt.hasYieldF n b
    | .switchS d cs => Expr.hasYieldF n d || Case.anyYield n cs

def Stmt.anyYield : Nat → List Stmt → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | n + 1, s :: ss => Stmt.hasYieldF n s || Stmt.anyYield n ss

def Decl.anyYield : Nat → List Decl → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | n + 1, (.mk p i) :: ds =>
    Pat.hasYieldF n p || (match i with | some e => Expr.hasYieldF n e | none => false) || Decl.anyYield n ds

def Case.anyYield : Nat → List Case → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | n + 1, (.mk t b) :: cs =>
    (match t with | some e => Expr.hasYieldF n e | none => false) || Stmt.anyYield n b ||
      Case.anyYield n cs
end

mutual
/-- Does a statement hold an unlabelled `continue` that is not inside a loop of its own (one
that would leave a `switch` around it for the enclosing loop)? -/
def Stmt.contOutF : Nat → Stmt → Bool
  | 0, _ => true
  | n + 1, s =>
    match s with
    | .cont none => true
    | .ifS _ t e => Stmt.contOutF n t || (match e with | some e => Stmt.contOutF n e | none => false)
    | .block ss | .blockF ss => Stmt.anyContOut n ss
    | .tryS b _ h f => Stmt.anyContOut n b ||
        (match h with | some h => Stmt.anyContOut n h | none => false) ||
        (match f with | some f => Stmt.anyContOut n f | none => false)
    | .labeled _ b | .withS _ b => Stmt.contOutF n b
    | .switchS _ cs => Case.anyContOut n cs
    | _ => false

def Stmt.anyContOut : Nat → List Stmt → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | n + 1, s :: ss => Stmt.contOutF n s || Stmt.anyContOut n ss

def Case.anyContOut : Nat → List Case → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | n + 1, (.mk _ b) :: cs => Stmt.anyContOut n b || Case.anyContOut n cs
end

/-- A `switch` whose clauses hold a `yield` or `await`, as statements the generator machine
runs (CaseBlockEvaluation, §14.12.4): the discriminant, then the clause to start at (the tests
in source order, with `===`; else `default`; else none), then the clauses' bodies from there
inside `do { … } while (false)`, which an unlabelled `break` leaves. `k` names the two hidden
bindings (`%` names, which source text cannot write). None when a clause declares a lexical
function or class (its hoisting would differ) or holds an unlabelled
`continue` that would stop at the `do`-`while` instead of the enclosing loop. -/
def switchStmts (k : Nat) (labels : List String) (d : Expr) (cs : List Case) : Option Stmt :=
  let sv := s!"%sv{k}"
  let st := s!"%st{k}"
  let declares := cs.any fun c => match c with
    | .mk _ b => b.any fun s => match s with
      | .funDecl .. | .classDecl .. => true
      | _ => false
  -- a `let` or `const` of a clause belongs to the one scope of all the clauses: such a body is
  -- not put in a block of its own, each statement is guarded by the clause's test instead (the
  -- test reads only the start, which no statement changes)
  let lexical := cs.any fun c => match c with
    | .mk _ b => b.any fun s => match s with
      | .decl .letK _ | .decl .constK _ => true
      | _ => false
  if declares || Case.anyContOut 100000 cs then none else
  let idx := cs.zipIdx
  let dflt : Int := match idx.find? (fun (c, _) => match c with | .mk none _ => true | _ => false) with
    | some (_, i) => i
    | none => -1
  let setSt (i : Int) : Stmt := .expr (.assign none (.ident st) (.num (Float.ofInt i)))
  let chain := idx.foldr (fun (c, i) acc => match c with
      | .mk (some t) _ => .ifS (.binary .seq (.ident sv) t) (setSt i) (some acc)
      | .mk none _ => acc) (setSt dflt)
  let test (i : Nat) : Expr := .logical .and (.binary .ge (.ident st) (.num 0))
    (.binary .le (.ident st) (.num (Float.ofNat i)))
  let runs := idx.flatMap fun (c, i) => match c with
    | .mk _ b => if lexical then b.map fun s => Stmt.ifS (test i) s none
      else [Stmt.ifS (test i) (.block b) none]
  some (.block [.decl .letK [Decl.mk (.id sv) (some d), Decl.mk (.id st) (some (.num (-1)))], chain,
    labels.foldr .labeled (.doWhile (.block runs) (.bool false))])

def Expr.hasYield (e : Expr) : Bool := Expr.hasYieldF 100000 e
def Stmt.hasYield (s : Stmt) : Bool := Stmt.hasYieldF 100000 s
def Decl.hasYield (d : Decl) : Bool := Decl.anyYield 100000 [d]
def Pat.hasYield (p : Pat) : Bool := Pat.hasYieldF 100000 p

end L4Factoidal.JS
