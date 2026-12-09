import L4Factoidal.JS.Value
/-!
# L4Factoidal.JS.Gc — the collector of the BubblePopJS heap

A mark and sweep that does not move (`docs/bubblepopjs-heap.md`, section 2.6; issue
https://github.com/danbri/factoidal-core/issues/1599). Objects and environment records are
indices into `HeapOf.objs` and `HeapOf.envs`. A Lean value cannot hold a cycle of pointers, so
the runtime's reference counts never free an object of the heap: the arrays only grow. This
collector finds the objects and environments that no root reaches, replaces each with the
default record (its contents are freed), and puts its index on a free list (`objFree`,
`envFree`) that `alloc` and `pushEnv` take from first. An index that a root reaches never
changes: no object moves.

Roots (`rootsOf`): the running realm's intrinsics and environment 0; the saved realms (their
intrinsics, their global environment records and their host values); the job queue from its
head; the promises of HTML's about-to-be-notified rejected list; the promises of `import()`
calls that wait for the host; the registers of the register machine below `vmTop`; the
environment `paramEnv`; and the host's values (`extra`: for a page, the object that prelude.js
returned, `Session.api`). The engine never looks inside the host state `H`: a host whose state
holds values of this heap must pass them in `extra`. The page host (`WasmVM.Hosts.LeanJS`)
holds none (checked 2026-12-09: no field of `LHost` or `Page.Host` has a `JS.Value`).

Weak references (ECMA-262 §9.10):
- A WeakMap or WeakSet (`Kind.coll` 2 or 3) holds its keys weakly. Its entries are traced as
  ephemerons: the value of an entry is marked only when its key is (`weakPass`). After the
  mark, an entry whose key is an object that is not marked is removed (the map can never be
  asked for that key again, so this is not observable).
- A WeakRef's target and a FinalizationRegistry's cells are hidden properties, so they are
  strong here: §9.10.3 allows an implementation to keep a target for ever, and then a cleanup
  callback is never due. This is a choice, not a limit of the design: making them weak needs the
  `[[KeptAlive]]` list of §9.10.2 (ClearKeptObjects at the end of a job) first.

When to collect is the host's choice, between two tasks of its event loop, when nothing of the
heap is held outside it but the host's roots (`collectDue`). The collector refuses to run while
an undo log is kept (`ColdHeap.undoObjs`), because a sweep writes cells that the log would have
to hold. Every loop here is a loop over an explicit work list or a tail call with fuel; a run out
of fuel leaves the heap as it was (`collect` answers `none`): a sweep never runs on marks that
are not complete.
-/
namespace L4Factoidal.JS
namespace Gc

variable {H : Type}

/-- The state of the mark: a byte per object and per environment (1 when marked), the work
lists of objects and environments marked but not scanned yet, and the weak collections met. -/
structure St where
  om : ByteArray
  em : ByteArray
  ow : Array Nat := #[]
  ew : Array Nat := #[]
  weak : Array Nat := #[]

@[inline] def St.markObj (s : St) (id : Nat) : St :=
  if id < s.om.size then
    if s.om.get! id == 0 then { s with om := s.om.set! id 1, ow := s.ow.push id } else s
  else s

@[inline] def St.markEnv (s : St) (e : Nat) : St :=
  if e < s.em.size then
    if s.em.get! e == 0 then { s with em := s.em.set! e 1, ew := s.ew.push e } else s
  else s

@[inline] def St.objMarked (s : St) (id : Nat) : Bool := id < s.om.size && s.om.get! id != 0

@[inline] def St.value (s : St) : Value → St
  | .obj id => s.markObj id
  | _ => s

def St.values (s : St) (vs : Array Value) : St := vs.foldl St.value s

def St.ctx (s : St) (c : Ctx) : St :=
  let ⟨env, thisV, _strict, newTarget, home, fnObj, _argc⟩ := c
  ((((s.markEnv env).value thisV).value newTarget).value home).value fnObj

def St.target (s : St) : Option (Pat × BindMode) → St
  | some (_, .declare env _) => s.markEnv env
  | _ => s

def St.compl (s : St) : GCompl → St
  | .ret v => s.value v
  | .throw v => s.value v
  | .brk _ => s
  | .cont _ => s

/-- The values and environments of one frame of a suspended generator or async function. The
statements and expressions of a frame are program text: they hold no object (`Expr.lit` holds
only primitives). -/
def St.frame (s : St) : GFrame → St
  | .block c _ => s.ctx c
  | .loopW c .. => s.ctx c
  | .loopDo c .. => s.ctx c
  | .loopFor c .. => s.ctx c
  | .loopOf c _ _ _ it _ => (s.ctx c).value it
  | .tryF c .. => s.ctx c
  | .pending c => s.compl c
  | .resume c t => (s.ctx c).target t
  | .delegate c it t => ((s.ctx c).value it).target t

def St.frames (s : St) (fs : List GFrame) : St := fs.foldl St.frame s

def St.input (s : St) : GInput → St
  | .send v => s.value v
  | .throwV v => s.value v
  | .retV v => s.value v

def St.prop (s : St) : PropV → St
  | .data v .. => s.value v
  | .acc g st .. => (s.value g).value st

/-- The references of an object's kind. A WeakMap or WeakSet (`coll` 2 or 3) is put on the weak
list and its entries are left to `weakPass`. -/
def St.kind (s : St) (id : Nat) : Kind → St
  | .ordinary => s
  | .array es => s.values es
  | .closure _ env thisV nt home fields =>
    let s := (((s.markEnv env).value thisV).value nt).value home
    fields.foldl (fun s (_, v) => s.value v) s
  | .iter t .. => s.value t
  | .gen fs _ => s.frames fs
  | .coll kind es _ =>
    if kind == 2 || kind == 3 then { s with weak := s.weak.push id }
    else es.foldl (fun s e => match e with
      | some (a, b) => (s.value a).value b
      | none => s) s
  | .promise _ r rs _ =>
    rs.foldl (fun s (a, b, c) => ((s.value a).value b).value c) (s.value r)
  | .coro fs p => (s.frames fs).markObj p
  | .agen fs _ q => q.foldl (fun s (i, p) => (s.input i).markObj p) (s.frames fs)
  | .native _ => s
  | .bound t th args => ((s.value t).value th).values args
  | .regexp .. => s
  | .proxy t h => (s.value t).value h
  | .buffer _ => s
  | .typed _ buf _ _ => s.markObj buf
  | .dataView buf _ _ => s.markObj buf
  | .prim v => s.value v
  | .error => s
  | .args => s
  | .queue q => q.items.foldl (fun s (v, _) => s.value v) s

/-- The references of an object: its property values (every slot of the property map, an erased
one too: that keeps more, never less), its prototype and its kind. -/
def St.obj (s : St) (id : Nat) (o : Obj) : St :=
  let s := o.props.vs.foldl St.prop s
  (s.value o.proto).kind id o.kind

def St.env (s : St) (e : Env) : St :=
  let s := (s.values e.vals).markEnv e.parent
  match e.withObj with
  | some o => s.markObj o
  | none => s

def St.realm (s : St) (r : Realm) : St :=
  let ⟨a1, a2, a3, a4, a5, a6, a7, errs, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    typed, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ := r
  let s := [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31].foldl St.markObj s
  typed.foldl St.markObj (errs.foldl St.markObj s)

/-- Scan the work lists until both are empty: each object and environment is pushed once (it is
marked when pushed), so `fuel` at the number of objects and environments is enough. `none` when
the fuel ends first (never expected): the caller then does not sweep. -/
def drain (objs : Array Obj) (envs : Array Env) : Nat → St → Option St
  | 0, s => if s.ow.isEmpty && s.ew.isEmpty then some s else none
  | fuel + 1, s =>
    match s.ow.back? with
    | some id => drain objs envs fuel ({ s with ow := s.ow.pop }.obj id (objs.getD id default))
    | none =>
      match s.ew.back? with
      | some e => drain objs envs fuel ({ s with ew := s.ew.pop }.env (envs.getD e default))
      | none => some s

/-- One pass of the ephemerons: the value of each entry of a marked weak collection whose key is
marked (or is not an object) is marked. Whether a pass marked anything is in the work lists. -/
def weakPassOnce (objs : Array Obj) (s : St) : St :=
  s.weak.foldl (fun s cid =>
    match (objs.getD cid default).kind with
    | .coll _ es _ => es.foldl (fun s e => match e with
      | some (k, v) =>
        let keyLive := match k with
          | .obj kid => s.objMarked kid
          | _ => true
        if keyLive then s.value v else s
      | none => s) s
    | _ => s) s

/-- Mark to the fixpoint of the ephemerons: drain, a weak pass, and again while the pass marked
something. Each round that goes on marks at least one object, so `rounds` at the number of
objects plus one is enough. -/
def markFix (objs : Array Obj) (envs : Array Env) (fuel : Nat) : Nat → St → Option St
  | 0, _ => none
  | rounds + 1, s =>
    match drain objs envs fuel s with
    | none => none
    | some s =>
      let s := weakPassOnce objs s
      if s.ow.isEmpty && s.ew.isEmpty then some s else markFix objs envs fuel rounds s

/-- The roots of a heap (see the module header). The record is taken apart by its constructor,
so a new field of `ColdHeap` or `HeapOf` does not compile here until it is given a place. -/
def rootsOf (h : HeapOf H) (extra : Array Value) (s : St) : St :=
  let ⟨⟨_globalChain, _out, _reCache, _rng, jobs, jobHead, _jobsRun, rejected, _maxObjs, paramEnv,
      realm, realms, _curRealm, _fnRealm, _spareRealms, importQueue, _importNoTypes, _syms, _host,
      _hostCall, _useVm, _undoObjs, _undoEnvs, _gcLive, _gcSize, _gcFreeAfter⟩,
    _objs, _envs, _envFree, _objFree, vmRegs, _vmF, vmTop, _globalCache, _steps, _depth, _maxDepth⟩ := h
  let s := s.values extra
  let s := (s.realm realm).markEnv 0
  let s := realms.foldl (fun s r => ((s.realm r.realm).env r.env0).value r.host) s
  let s := (jobs.extract jobHead jobs.size).foldl (fun s (f, args) => (s.value f).values args) s
  let s := rejected.foldl St.markObj s
  let s := match importQueue with
    | some q => q.foldl (fun s (_, _, p) => s.markObj p) s
    | none => s
  let s := s.values (vmRegs.extract 0 vmTop)
  s.markEnv paramEnv

/-- The marks of a heap: every object and environment that a root reaches, through strong
references and through ephemerons whose key is reached. `none` when a loop ran out of fuel. -/
def mark (h : HeapOf H) (extra : Array Value) : Option St :=
  let s : St := { om := ByteArray.mk (Array.replicate h.objs.size 0), em := ByteArray.mk (Array.replicate h.envs.size 0) }
  let s := rootsOf h extra s
  markFix h.objs h.envs (h.objs.size + h.envs.size + 1) (h.objs.size + 2) s

/-- A weak collection with the entries whose key is an object that is not marked removed. It has
no iterator (WeakMap and WeakSet have none, §24.3, §24.4), so the entries are packed again. -/
def pruneWeak (s : St) (es : Array (Option (Value × Value))) : Array (Option (Value × Value)) × Std.HashMap VKey Nat :=
  es.foldl (fun (out, idx) e => match e with
    | some (k, v) =>
      let live := match k with
        | .obj kid => s.objMarked kid
        | _ => true
      if live then (out.push (some (k, v)), idx.insert (VKey.of k) out.size) else (out, idx)
    | none => (out, idx)) (#[], {})

/-- How much a collection freed: objects and environments live after it, and freed by it. -/
structure Stats where
  liveObjs : Nat := 0
  freedObjs : Nat := 0
  liveEnvs : Nat := 0
  freedEnvs : Nat := 0
  deriving Inhabited, Repr

/-- The sweep over the object array: an object that is not marked becomes the default object and
its index goes on the free list; a marked weak collection loses its dead entries. The array is
changed in place (it has one owner here). -/
def sweepObjs (s : St) (objs : Array Obj) : Array Obj × Array Nat × Nat := Id.run do
  let mut objs := objs
  let mut free : Array Nat := #[]
  let mut live := 0
  for i in [0:objs.size] do
    if s.objMarked i then
      live := live + 1
    else
      objs := objs.set! i default
      free := free.push i
  for cid in s.weak do
    if s.objMarked cid then
      let o := objs.getD cid default
      match o.kind with
      | .coll kind es _ =>
        let (es, idx) := pruneWeak s es
        objs := objs.set! cid { o with kind := .coll kind es idx }
      | _ => pure ()
  -- the free list is taken from its back: the lowest index is used first
  return (objs, free.reverse, live)

/-- The sweep over the environment array: as `sweepObjs`; environment 0 always stays. -/
def sweepEnvs (s : St) (envs : Array Env) : Array Env × Array Nat × Nat := Id.run do
  let mut envs := envs
  let mut free : Array Nat := #[]
  let mut live := 0
  for i in [0:envs.size] do
    if i == 0 || (i < s.em.size && s.em.get! i != 0) then
      live := live + 1
    else
      envs := envs.set! i default
      free := free.push i
  return (envs, free.reverse, live)

/-- Collect: the heap with every object and environment that no root reaches freed, and what was
freed. `none` (the heap is not changed) while an undo log is kept, or when the mark ran out of
fuel. -/
def collect (h : HeapOf H) (extra : Array Value) : Option (HeapOf H × Stats) :=
  if h.undoObjs.base != 0 || h.undoEnvs.base != 0 then none else
  match mark h extra with
  | none => none
  | some s =>
    let objs := h.objs
    let envs := h.envs
    let h := { h with objs := #[], envs := #[] }
    let freedObjsBefore := h.objFree.size
    let freedEnvsBefore := h.envFree.size
    let (objs, objFree, liveO) := sweepObjs s objs
    let (envs, envFree, liveE) := sweepEnvs s envs
    let fnRealm := if h.fnRealm.isEmpty then h.fnRealm else h.fnRealm.filter fun k _ => s.objMarked k
    let st : Stats := { liveObjs := liveO, freedObjs := objFree.size - min objFree.size freedObjsBefore,
                        liveEnvs := liveE, freedEnvs := envFree.size - min envFree.size freedEnvsBefore }
    some ({ h with objs, envs, objFree, envFree, fnRealm, gcLive := liveO, gcSize := objs.size }, st)

/-- Whether a collection is due: the objects made since the last one (new slots, and slots taken
from the free list) are at least `gcMinAlloc` and at least the live objects of the last one. So
the work of the collector is bounded by a constant times the allocation, and a heap that does
not grow is not walked again. -/
def gcMinAlloc : Nat := 65536

def collectDue (h : HeapOf H) : Bool :=
  let made := (h.objs.size - min h.objs.size h.gcSize) + (h.gcFreeAfter - min h.gcFreeAfter h.objFree.size)
  made ≥ gcMinAlloc && made ≥ h.gcLive

/-- Collect when due (`collectDue`), and remember the free list's size after it. -/
def maybeCollect (h : HeapOf H) (extra : Array Value) : HeapOf H :=
  if !collectDue h then h else
  match collect h extra with
  | some (h, _) => { h with gcFreeAfter := h.objFree.size }
  | none => h

end Gc
end L4Factoidal.JS
