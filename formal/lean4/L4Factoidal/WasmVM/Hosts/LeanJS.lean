/-
L4Factoidal.WasmVM.Hosts.LeanJS: the page scripts of one document, run by BubblePopJS, the
JavaScript engine written in Lean (`L4Factoidal.JS`; record docs/designissues/2026-11-08-lean-js-engine.md,
section 11).

The same page as `Hosts.Page`, with BubblePopJS in place of QuickJS-NG in WasmVM:

- The page objects are the same JavaScript, `tools/wasmvm/quickjs/prelude.js`, run by
  BubblePopJS once (`prepare`) and called with its natives object `n`.
- Each native of `n` is `JS.Native.host k`: Lean serves it with the import of
  `foafnaut_dom` that the QuickJS build calls (`qjs_wasmvm_entry.c`), through
  `Hosts.Page.serveExtra` on a `WasmVM.Aot.Window` that holds the call's strings. So each
  DOM read and change is the same Lean code on the same arena, and each change records the
  same typed `Hosts.Dom.Command`: `WebRenderScript.applyCommands` and a render's replay do
  not change.
- The event loop, the listener order, timers, frames, pointer input and resize are
  `Hosts.PageEvents` over this engine: the same steps as `Hosts.Page`.
- The microtask queue is the engine's job queue (§9.5): Promise reactions and
  `queueMicrotask` (which the prelude makes a Promise reaction) in one FIFO, run by the
  checkpoint (`JS.checkpoint`) wherever the event code runs one: after each script, task,
  event and frame callback, as in HTML.
- The script clock (`Page.ScriptClock`) counts the engine's steps (`JS.HeapOf.steps`: one
  for each call and each loop iteration) as its instructions.
-/
import L4Factoidal.WasmVM.Hosts.Page
import L4Factoidal.WasmVM.Hosts.PageEvents
import L4Factoidal.WasmVM.Aot.Window
import L4Factoidal.JS.Interp
import L4Factoidal.JS.Snapshot
import L4Factoidal.WasmVM.Hosts.LeanJSModules

namespace L4Factoidal.WasmVM.Hosts.LeanJS
open L4Factoidal.WasmVM
open L4Factoidal.WasmVM.Hosts.Page (Host Reads ScriptClock Arena)

/-- Steps for one script, task or event (the engine stops a run past it). A step is a call
or a loop iteration; 5 M of them take about as long natively as the 4 G instructions of
`Page.Limits.fuel` take QuickJS in WasmVM (half a minute to a minute, for a script that
loops until the budget ends). -/
def runBudget : Nat := 5000000

/-- The rate of the script clock (`Page.ScriptClock.instructionsPerMs`) for BubblePopJS when
the host names none: steps for one millisecond of script time. It is about the native
engine's own rate on everyday pages (440 to 650 steps a millisecond on an Apple M1,
2026-11-15), so `performance.now()` and `Date.now()` move with the work done. The rate of
QuickJS in WasmVM (100000 instructions a millisecond) made a step two hundred times too
short: a time-sliced loop (`while (performance.now() < end)`, as script loaders that work
in 50 ms slices do) ran 5 M steps, about ten seconds, until `runBudget` halted it. With
this rate it stops within `(d + 1) · stepsPerMs` steps of a deadline `d` ms ahead
(`Page.ScriptClock.ms_after`). Tests and the WPT runner name their own rate. -/
def stepsPerMs : Nat := 500

/-! ## Dedicated workers: what a realm asks of them (`Hosts.LeanJSWorkers`) -/

/-- An ask of a realm's scripts about workers, in the order made. A page creates, posts to
and terminates its workers; a worker posts to its page (`post 0`), closes itself, and
reports an error it did not handle. -/
inductive WorkerOp where
  | create (id : Nat) (url name : String)
  | post (id : Nat) (data : ByteArray)
  | terminate (id : Nat)
  | close
  /-- An uncaught error of a worker: message, file, line, column. -/
  | error (message file : String) (line col : Nat)
  deriving Inhabited

/-- An event for a realm: from worker `worker` (or the page, 0), of kind `message`,
`messageerror`, `error` (with the error's JSON) or `loaderror`. -/
structure WorkerEvent where
  worker : Nat
  kind : String
  header : String := ""
  data : ByteArray := ByteArray.empty
  deriving Inhabited

/-- The worker part of a BubblePopJS host. Empty, and never read, on a page that makes no
worker. -/
structure WorkerHost where
  ops : Array WorkerOp := #[]
  /-- Events for this realm, first in first out: each is the data of one task that the
  loop runs (`LeanJSWorkers.eventHandle`). -/
  inbox : Array WorkerEvent := #[]
  head : Nat := 0
  /-- The event being dispatched (native `worker` 3 took it). -/
  current : WorkerEvent := default
  nextId : Nat := 1
  /-- A worker: the script sources the embedder fetched, by URL (`none`: the fetch failed). -/
  scripts : Array (String × Option String) := #[]
  /-- Whether this realm can request or read imported scripts from its embedder. -/
  acceptImports : Bool := true
  /-- A worker: the URL an `importScripts` of this run needs and has not got. The run is
  undone and waits for it (`LeanJSWorkers`). -/
  missing : Option String := none
  deriving Inhabited

/-! The inbox is a queue: `push` at the end, `take` from `head` (and emptied when all of it
is taken). `push_pending`, `take_pending`: the events not yet taken are a list that `push`
appends to and `take` takes the first of, so a realm's events run in the order they came
(the model `EventLoop.Agents`, `channel_prefix`). -/

/-- The events not yet taken, in order. -/
def WorkerHost.pending (wh : WorkerHost) : List WorkerEvent := wh.inbox.toList.drop wh.head

def WorkerHost.push (wh : WorkerHost) (ev : WorkerEvent) : WorkerHost := { wh with inbox := wh.inbox.push ev }

def WorkerHost.take (wh : WorkerHost) : WorkerHost × Option WorkerEvent :=
  match wh.inbox[wh.head]? with
  | none => (wh, none)
  | some ev =>
    (if wh.head + 1 ≥ wh.inbox.size then { wh with inbox := #[], head := 0, current := ev }
     else { wh with head := wh.head + 1, current := ev }, some ev)

theorem WorkerHost.push_pending (wh : WorkerHost) (ev : WorkerEvent) (h : wh.head ≤ wh.inbox.size) :
    (wh.push ev).pending = wh.pending ++ [ev] := by
  have h' : wh.head ≤ wh.inbox.toList.length := by simpa using h
  simp [WorkerHost.pending, WorkerHost.push, List.drop_append_of_le_length h']

theorem WorkerHost.take_pending (wh : WorkerHost) :
    wh.take.2 = wh.pending.head? ∧ wh.take.1.pending = wh.pending.tail := by
  unfold WorkerHost.take WorkerHost.pending
  split
  · rename_i hn
    have : wh.inbox.size ≤ wh.head := by
      rcases Nat.lt_or_ge wh.head wh.inbox.size with h | h
      · simp [Array.getElem?_eq_getElem h] at hn
      · exact h
    have h' : wh.inbox.toList.length ≤ wh.head := by simpa using this
    simp [List.drop_eq_nil_of_le h']
  · rename_i ev hs
    have hlt : wh.head < wh.inbox.size := by
      rcases Nat.lt_or_ge wh.head wh.inbox.size with h | h
      · exact h
      · simp [Array.getElem?_eq_none h] at hs
    have hev : wh.inbox[wh.head] = ev := by simpa [Array.getElem?_eq_getElem hlt] using hs
    have hd : wh.inbox.toList.drop wh.head = ev :: wh.inbox.toList.drop (wh.head + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]; simp [hev]
    split
    · rename_i hge
      refine ⟨by simp [hd], ?_⟩
      have h' : wh.inbox.toList.length ≤ wh.head + 1 := by simpa using hge
      simp [hd, List.drop_eq_nil_of_le h']
    · exact ⟨by simp [hd], by simp [hd]⟩

/-- `push` and `take` keep `head` within the inbox (the hypothesis of `push_pending`). -/
theorem WorkerHost.push_head (wh : WorkerHost) (ev : WorkerEvent) (h : wh.head ≤ wh.inbox.size) :
    (wh.push ev).head ≤ (wh.push ev).inbox.size := by
  simp [WorkerHost.push]; omega

theorem WorkerHost.take_head (wh : WorkerHost) (h : wh.head ≤ wh.inbox.size) :
    wh.take.1.head ≤ wh.take.1.inbox.size := by
  unfold WorkerHost.take
  split
  · exact h
  · split
    · simp
    · simp; omega

/-- Native `worker` (number 29): `worker(op, a, b, c)`.

- page: 0 `create(url, name)` answers the worker's number; 1 `post(id, bytes)`;
  2 `terminate(id)`;
- both: 3 `take()` answers the next event's head (JSON: `w` worker, `k` kind, `h` header)
  or ""; 4 answers its bytes;
- worker: 1 `post(0, bytes)` to the page; 10 `close()`; 11 `error(message, file, line,
  col)`; 12 `importScript(url)` answers 0 when the embedder has the script (the source is
  never answered: `runFetched(url)` runs it), -1 when the embedder has not fetched
  it yet (the run is undone: `missing`), -2 when the fetch failed. -/
def serveWorker (wh : WorkerHost) (args : Array JS.HostArg) : WorkerHost × JS.HostAns :=
  let a := fun (i : Nat) => args.getD i (.val .undef)
  let nat := fun (i : Nat) => match a i with | .val (.num x) => x.toUInt64.toNat | _ => 0
  let text := fun (i : Nat) => match a i with
    | .val (.str s) => JS.Str.toHost s
    | .bytes b => (String.fromUTF8? b).getD ""
    | _ => ""
  let bytes := fun (i : Nat) => match a i with | .bytes b => b | _ => ByteArray.empty
  match nat 0 with
  | 0 =>
    let id := wh.nextId
    ({ wh with nextId := id + 1, ops := wh.ops.push (.create id (text 1) (text 2)) }, .val (.num (Float.ofNat id)))
  | 1 => ({ wh with ops := wh.ops.push (.post (nat 1) (bytes 2)) }, .val .undef)
  | 2 => ({ wh with ops := wh.ops.push (.terminate (nat 1)) }, .val .undef)
  | 3 =>
    match wh.take with
    | (wh, none) => (wh, .val (.str (JS.Str.ofHost "")))
    | (wh, some ev) =>
      let j := JSON.Json.object [("w", .number (toString ev.worker)), ("k", .string ev.kind), ("h", .string ev.header)]
      (wh, .val (.str (JS.Str.ofHost j.toString)))
  | 4 => (wh, .bytes wh.current.data)
  | 10 => ({ wh with ops := wh.ops.push .close }, .val .undef)
  | 11 => ({ wh with ops := wh.ops.push (.error (text 1) (text 2) (nat 3) (nat 4)) }, .val .undef)
  | 12 =>
    if !wh.acceptImports then (wh, .val (.num (-2))) else
    let url := text 1
    match wh.scripts.find? (·.1 == url) with
    -- the source stays in the engine: `runFetched(url)` runs it (`serveScript`)
    | some (_, some _) => (wh, .val (.num 0))
    | some (_, none) => (wh, .val (.num (-2)))
    | none => ({ wh with missing := wh.missing <|> some url }, .val (.num (-1)))
  | _ => (wh, .err "worker: no such op")

/-- The page's host as the engine holds it: the page host and the steps run in the
session before the current run. -/
structure LHost where
  page : Host
  base : Nat := 0
  /-- The page's WebAssembly instructions when the run started: those since are script time. -/
  wasm0 : Nat := 0
  /-- Dedicated workers (`Hosts.LeanJSWorkers`). -/
  wk : WorkerHost := {}
  /-- The step budget of a run (`runBudget`; a worker's is smaller). -/
  budget : Nat := runBudget
  /-- Answers of the module requests of `import()` and of the module scripts of frames that the
  prelude's element requests got (`n.moduleAnswer`): the request URL and the request's handle
  (0 for a network error). The session takes them after the turn (`Session.serveModules`). -/
  modAnswers : Array (String × Nat) := #[]
  /-- The `addModule` calls of worklets (`n.workletLoad`): the module URL (resolved by the
  prelude's URL parser), the credentials flag and the prelude's number for the promise. -/
  workletReqs : Array (String × Bool × Nat) := #[]
  deriving Inhabited

abbrev JHeap := JS.HeapOf LHost


/-- The natives of `n` (prelude.js), in the order of `qjs_wasmvm_entry.c`: name and length.
Native `k` is `JS.Native.host k`. -/
def natives : Array (String × Nat) :=
  #[("byId", 1), ("info", 2), ("str", 2), ("kids", 1), ("attr", 2), ("query", 3), ("setAttr", 3),
    ("removeAttr", 2), ("setText", 2), ("create", 2), ("insert", 3), ("remove", 2), ("replace", 3),
    ("clone", 2), ("treeOp", 3), ("listen", 4), ("unlisten", 1), ("plan", 3), ("timer", 3),
    ("clearTimer", 1), ("frame", 1), ("cancelFrame", 1), ("log", 1), ("gpu", 3), ("api", 3), ("wasm", 6), ("detach", 1),
    ("wasmGlue", 0), ("gpuBytes", 3), ("worker", 4), ("moduleAnswer", 2), ("workletLoad", 3)]

/-! ## The natives: each is an import of `foafnaut_dom`, served by `Hosts.Page` -/

/-- An argument of an import: an i32, a string (pointer and length), or the output buffer
(pointer and capacity). -/
inductive Arg where
  | int (v : Int)
  | str (b : ByteArray)
  | out

/-- The capacity of an output buffer, and the largest argument block of a call: 1 GiB on a
64-bit host, 64 MiB on a 32-bit host (the Wasm build, whose address space is 4 GiB). A call's
memory here is sparse (`layout`, `callImport`), so the capacity costs nothing until a page sends or
asks for that much. Until 2026-11-27 it was 64 MiB everywhere, the limit of `read_bytes` in the
QuickJS build (`tools/wasmvm/quickjs/qjs_wasmvm_entry.c`, a 32-bit guest with a 64 MiB heap), which
keeps it: that refused a Web Audio buffer or decode of a stereo song longer than about three minutes
(https://github.com/danbri/factoidal-core/issues/1177). -/
def outCap : Nat := if System.Platform.numBits == 64 then 1 <<< 30 else 1 <<< 26

-- The output capacity and the argument block limit of `web_api` are the same number.
#guard outCap == Hosts.WebApi.maxInput

/-- ToInt32 of an argument (`JS_ToInt32` of the QuickJS build). -/
def intOf : JS.HostArg → Int
  | .val (.num x) => JS.toInt32 x
  | .val (.bool b) => if b then 1 else 0
  | _ => 0

/-- ToString of an argument for an import, in UTF-8. -/
def bytesOf : JS.HostArg → ByteArray
  | .val (.str s) => (JS.Str.toHost s).toUTF8
  | .val (.num x) => (JS.numToString x).toUTF8
  | .val (.bool b) => (if b then "true" else "false").toUTF8
  | .val .undef => "undefined".toUTF8
  | .val .null => "null".toUTF8
  | .val (.big i) => (toString i).toUTF8
  | .val _ => "[object Object]".toUTF8
  | .bytes b => b

/-- Lay the arguments out in a window: the strings from offset 16, the output buffer after
them. The i32 arguments, the segments, the buffer's offset and the window's size. -/
def layout (args : List Arg) : Array Value × Array (Nat × ByteArray) × Nat × Nat := Id.run do
  let strTotal := args.foldl (fun n a => match a with | .str b => n + b.size + 1 | _ => n) 0
  let buf : Nat := 16 + strTotal + 8
  let mut vals : Array Value := #[]
  let mut segs : Array (Nat × ByteArray) := #[]
  let mut at_ : Nat := 16
  for a in args do
    match a with
    | .int v => vals := vals.push (Page.i32v v)
    | .str b =>
      vals := vals.push (Page.i32v at_) |>.push (Page.i32v b.size)
      segs := segs.push (at_, b)
      at_ := at_ + b.size + 1
    | .out => vals := vals.push (Page.i32v buf) |>.push (Page.i32v outCap)
  return (vals, segs, buf, buf + outCap)

/-- The signed i32 of an import's answer. -/
def signed (r : HostResult) : Except String Int :=
  match r with
  | .values #[.i32 v] => .ok (Hosts.Dom.signed32 v)
  | .values _ => .ok 0
  | .trap m => .error m
  | .exit _ => .error "exit"

/-- Kind: equivalence. Says: the signed answer of an import is its i32 read as two's
complement (`Dom.signed32_eq`). -/
theorem signed_i32 (v : UInt32) :
    signed (.values #[.i32 v]) = .ok (if v.toNat ≥ 2147483648 then (v.toNat : Int) - 4294967296 else v.toNat) := by
  show (Except.ok (Hosts.Dom.signed32 v) : Except String Int) = _
  rw [Hosts.Dom.signed32_eq]

/-- Call import `nm` of `foafnaut_dom` on the page host: the host after it, the answer,
and the bytes the import wrote in the output buffer. -/
def callImport (h : Host) (nm : String) (args : List Arg) : Host × Except String Int × ByteArray :=
  let (vals, segs, buf, size) := layout args
  let st : StoreOf Aot.Window := { mems := #[{ data := { size, segs }, max := none }] }
  let (h, st, r) := Page.serveExtra 0 Hosts.Dom.moduleName nm vals h st
  let out := match st.mems[0]? with
    | some m => ((m.data.writes.toList.reverse.find? (·.1 == buf)).map (·.2)).getD ByteArray.empty
    | none => ByteArray.empty
  (h, signed r, out)

def strAns (r : Except String Int) (out : ByteArray) (nullOnNone : Bool) : JS.HostAns :=
  match r with
  | .error m => .err m
  | .ok n =>
    if n == -1 && nullOnNone then .val .null
    else if n < 0 then .val (.num (Float.ofInt n))
    else .val (.str (JS.Str.ofHost (String.fromUTF8? (out.extract 0 n.toNat) |>.getD "")))

def intAns (r : Except String Int) : JS.HostAns :=
  match r with
  | .ok n => .val (.num (Float.ofInt n))
  | .error m => .err m

/-- A list of i32 (little-endian) written by an import. -/
def listAns (r : Except String Int) (out : ByteArray) (emptyOnError : Bool) : JS.HostAns :=
  match r with
  | .error m => .err m
  | .ok n =>
    if n < 0 then (if emptyOnError then .ints #[] else .val (.num (Float.ofInt n))) else
    .ints ((List.range n.toNat).toArray.map fun i =>
      let v := Page.u32At out (4 * i)
      if v ≥ 2147483648 then (v : Int) - 4294967296 else v)

/-- The WebAssembly API's glue (`tools/wasmvm/quickjs/webassembly.js`), which the prelude
compiles on the first read of `WebAssembly` (native `wasmGlue`). -/
def wasmGlue : String := include_str "../../../../../tools/wasmvm/quickjs/webassembly.js"

/-- Serve native `k` of `n` with its arguments (as the `n_*` functions of
`qjs_wasmvm_entry.c`), or the clock (`JS.hostClockId`). -/
def serveNative (h : Host) (k : Nat) (args : Array JS.HostArg) : Host × JS.HostAns :=
  let a := fun (i : Nat) => args.getD i (.val .undef)
  let i := fun (j : Nat) => Arg.int (intOf (a j))
  let s := fun (j : Nat) => Arg.str (bytesOf (a j))
  if k == JS.hostClockId then
    let (t, time) := h.time.read h.loop.clock
    ({ h with time }, .val (.num (Float.ofNat t)))
  else match k with
  | 0 => let (h, r, _) := callImport h "get_element_by_id" [s 0]; (h, intAns r)
  | 1 => let (h, r, _) := callImport h "node_info" [i 0, i 1]; (h, intAns r)
  | 2 => let (h, r, o) := callImport h "node_string" [i 0, i 1, .out]; (h, strAns r o false)
  | 3 => let (h, r, o) := callImport h "node_children" [i 0, .int 0, .out]; (h, listAns r o true)
  | 4 => let (h, r, o) := callImport h "get_attribute" [i 0, s 1, .out]; (h, strAns r o true)
  | 5 => let (h, r, o) := callImport h "node_query" [i 0, i 1, s 2, .out]; (h, strAns r o true)
  | 6 => let (h, r, _) := callImport h "set_attribute" [i 0, s 1, s 2]; (h, intAns r)
  | 7 => let (h, r, _) := callImport h "remove_attribute" [i 0, s 1]; (h, intAns r)
  | 8 => let (h, r, _) := callImport h "text_content_set" [i 0, s 1]; (h, intAns r)
  | 9 => let (h, r, _) := callImport h "create_node" [i 0, s 1]; (h, intAns r)
  | 10 => let (h, r, _) := callImport h "insert_before" [i 0, i 1, i 2]; (h, intAns r)
  | 11 => let (h, r, _) := callImport h "remove_child" [i 0, i 1]; (h, intAns r)
  | 12 => let (h, r, _) := callImport h "replace_child" [i 0, i 1, i 2]; (h, intAns r)
  | 13 => let (h, r, _) := callImport h "clone_node" [i 0, i 1]; (h, intAns r)
  | 14 => let (h, r, _) := callImport h "tree_op" [i 0, i 1, i 2]; (h, intAns r)
  | 15 => let (h, r, _) := callImport h "listen" [i 0, s 1, i 2, i 3]; (h, intAns r)
  | 16 => let (h, r, _) := callImport h "unlisten" [i 0]; (h, intAns r)
  | 17 => let (h, r, o) := callImport h "dispatch_plan" [i 0, s 1, i 2, .out]; (h, listAns r o false)
  | 18 =>
    let delay := intOf (a 1)
    let (h, r, _) := callImport h "set_timer" [i 0, .int (if delay < 0 then 0 else delay), .int (if intOf (a 2) != 0 then 1 else 0)]
    (h, intAns r)
  | 19 => let (h, _, _) := callImport h "clear_timer" [i 0]; (h, .val .undef)
  | 20 => let (h, r, _) := callImport h "request_frame" [i 0]; (h, intAns r)
  | 21 => let (h, _, _) := callImport h "cancel_frame" [i 0]; (h, .val .undef)
  | 22 => let (h, _, _) := callImport h "console_log" [s 0]; (h, .val .undef)
  | 23 =>
    let payload := match a 2 with
      | .val .undef | .val .null => ByteArray.empty
      | p => bytesOf p
    let msg := bytesOf (a 1) ++ "\n".toUTF8 ++ payload
    if msg.size > outCap then (h, .val (.num (-5))) else
    let (h, r, o) := callImport h "gpu_command" [i 0, .int 0, .str msg, .out]
    (h, strAns r o false)
  | 24 =>
    -- api(op, flags, bytes, ...args): the argument block of `web_api` (Hosts.WebApi).
    let rest := (args.toList.drop 3).map bytesOf
    let block := rest.foldl (fun acc b => acc ++ Hosts.WebApi.u32le b.size ++ b) (Hosts.WebApi.u32le rest.length)
    if block.size > outCap then (h, .val (.num (-5))) else
    let (h, r, o) := callImport h "web_api" [i 0, i 1, .str block, .out]
    let asBytes := match a 2 with | .val (.bool b) => b | _ => false
    (match r with
     | .ok n => if n < 0 then (h, .val (.num (Float.ofInt n)))
       else if asBytes then (h, .bytes (o.extract 0 n.toNat)) else (h, strAns r o false)
     | .error m => (h, .err m))
  | 25 =>
    -- The WebAssembly API (`n.wasm(op, handle, payload, view, text)`): the same Lean as the
    -- `wasm_call` import (`Hosts.PageWasm.core`), with the view's bytes given directly and
    -- the changed chunks written back into that ArrayBuffer (`HostAns.writes`).
    let u := fun (j : Nat) => Int.toNat (intOf (a j) % 4294967296)
    let payload := match a 2 with
      | .val .undef | .val .null => ByteArray.empty
      | p => bytesOf p
    let view := match a 3 with | .bytes b => some b | _ => none
    let viewLen := (view.map (·.size)).getD 0
    let text := match a 4 with | .val (.bool true) => true | _ => false
    let w := h.wasm
    let h := { h with wasm := {} }
    let read : Hosts.PageWasm.ReadView := fun _ => if viewLen > w.config.viewBytes then none else view
    let (w, ws, ans) := Hosts.PageWasm.core (u 0) (u 1) payload viewLen read w
    -- With an `out` ArrayBuffer (argument 5) that holds the answer, it is written there and
    -- its length answered, as the QuickJS native does.
    let outLen := match a 5 with | .bytes o => some o.size | _ => none
    let ans : JS.HostAns := match ans with
      | .error c => .val (.num (Float.ofInt c))
      | .ok b =>
        if text then .val (.str ((String.fromUTF8? b).getD ""))
        else match outLen with
          | some cap => if b.size ≤ cap then .writes 5 #[(0, b)] (.val (.num (Float.ofNat b.size))) else .bytes b
          | none => .bytes b
    ({ h with wasm := w }, if ws.isEmpty then ans else .writes 3 ws ans)
  | 26 => (h, .detach 0)
  | 27 => (h, .val (.str wasmGlue))
  -- `gpu_command` answered as bytes, an ArrayBuffer (Canvas 2D getImageData, op 202).
  | 28 =>
    let payload := match a 2 with
      | .val .undef | .val .null => ByteArray.empty
      | p => bytesOf p
    let msg := bytesOf (a 1) ++ "\n".toUTF8 ++ payload
    if msg.size > outCap then (h, .val (.num (-5))) else
    let (h, r, o) := callImport h "gpu_command" [i 0, .int 0, .str msg, .out]
    (match r with
     | .ok n => if n < 0 then (h, .val (.num (Float.ofInt n))) else (h, .bytes (o.extract 0 n.toNat))
     | .error m => (h, .err m))
  | _ => (h, .err "foafnaut_dom: no such native")

/-- A worker's imported script runs with muted errors unless it is of the worker's own origin
(or a `data:` or `blob:` URL): HTML "fetch a classic worker-imported script" (a no-cors
request; a CORS-cross-origin answer has muted errors). -/
def importMuted (p : L4Factoidal.Net.PageFetch.Page) (url : String) : Bool :=
  !(url.startsWith "blob:" || p.imageClean url)

/-- The source of a classic script for the engine to run (`JS.hostScriptId`,
`Native.classicScriptHost`, the prelude's `n.runFetched`), answered as `HostAns.script`, which
never becomes a value of the realm: for a number, the script element request with that handle
(`Net.Xhr.takeScript`); for a string, a worker's imported script of that URL (the embedder
fetched it). -/
def serveScriptSrc (h : Host) (wk : WorkerHost) (key : JS.HostArg) : Host × Option (String × Bool) :=
  match key with
  | .val (.num x) =>
    let (net, got) := L4Factoidal.Net.Xhr.takeScript h.web.net x.toUInt64.toNat
    ({ h with web := { h.web with net } }, got)
  | .val (.str u) =>
    if !wk.acceptImports then (h, none) else
    let url := JS.Str.toHost u
    (h, (wk.scripts.find? (·.1 == url)).bind fun e => e.2.map fun src => (src, importMuted h.web.net.page url))
  | _ => (h, none)

/-- A realm with worker imports disabled cannot read an imported script, even if its
script table accidentally contains the URL. -/
theorem serveScriptSrc_worker_import_disabled (h : Host) (wk : WorkerHost) (url : String)
    (off : wk.acceptImports = false) :
    serveScriptSrc h wk (.val (.str (JS.Str.ofHost url))) = (h, none) := by
  simp [serveScriptSrc, off]

/-- A script's source as the host's answer: `HostAns.script`, else a refusal. -/
def scriptAns : Option (String × Bool) → JS.HostAns
  | some (src, muted) => .script src muted
  | none => .err "no script"

/-- The host's answer to a request for a script's source (`serveScriptSrc`, as `scriptAns`). -/
def serveScript (h : Host) (wk : WorkerHost) (key : JS.HostArg) : Host × JS.HostAns :=
  ((serveScriptSrc h wk key).1, scriptAns (serveScriptSrc h wk key).2)

/-- Kind: security lemma (origin isolation, C6). Says: the host's answer to a request for a
script's source is a `HostAns.script` (which the evaluator never makes a value: `hostAnswer`)
or a refusal; it is never a value or bytes. -/
theorem serveScript_answer (h : Host) (wk : WorkerHost) (key : JS.HostArg) :
    (∃ src muted, (serveScript h wk key).2 = .script src muted) ∨ (serveScript h wk key).2 = .err "no script" := by
  show (∃ src muted, scriptAns (serveScriptSrc h wk key).2 = .script src muted) ∨
    scriptAns (serveScriptSrc h wk key).2 = .err "no script"
  cases (serveScriptSrc h wk key).2 with
  | none => exact Or.inr rfl
  | some p => exact Or.inl ⟨p.1, p.2, rfl⟩

/-- The host's natives with the script clock: the instructions run so far are the steps of
the session before this run and the steps of this run (`runBudget` less the steps left),
as `Page.Session.run` counts the instructions of a run at each host call. -/
def hostCall (lh : LHost) (k : Nat) (args : Array JS.HostArg) (left : Nat) : LHost × JS.HostAns :=
  if k == 29 then
    let (wk, ans) := serveWorker lh.wk args
    ({ lh with wk }, ans)
  else if k == 30 then
    -- `n.moduleAnswer(url, handle)`: the answer of a module request (`Session.serveModules`)
    match args.getD 0 (.val .undef) with
    | .val (.str u) =>
      if lh.modAnswers.size ≥ LeanJSModules.maxDynFetches then (lh, .val .undef) else
      ({ lh with modAnswers := lh.modAnswers.push (JS.Str.toHost u, (intOf (args.getD 1 (.val .undef))).toNat) }, .val .undef)
    | _ => (lh, .val .undef)
  else if k == 31 then
    -- `n.workletLoad(url, credentials, id)`: a worklet's `addModule` (`Session.modulesRound`)
    match args.getD 0 (.val .undef) with
    | .val (.str u) =>
      if lh.workletReqs.size ≥ LeanJSModules.maxDynJobs then (lh, .val .undef) else
      let cred := match args.getD 1 (.val .undef) with | .val (.bool b) => b | _ => false
      ({ lh with workletReqs := lh.workletReqs.push (JS.Str.toHost u, cred, (intOf (args.getD 2 (.val .undef))).toNat) }, .val .undef)
    | _ => (lh, .val .undef)
  else if k == JS.hostScriptId then
    let (page, ans) := serveScript lh.page lh.wk (args.getD 0 (.val .undef))
    ({ lh with page }, ans)
  else
  let base := lh.base
  let wasm0 := lh.wasm0
  let wk := lh.wk
  let budget := lh.budget
  let modAnswers := lh.modAnswers
  let steps := base + (budget - left) + (lh.page.wasm.steps - wasm0)
  -- `lh` is not used again: the page host is then the only reference to the DOM state, and
  -- a change of the arena is in place (`Hosts.Dom.change`)
  let h := lh.page
  let h := { h with time := h.time.atRun h.loop.clock steps }
  let (h, ans) := serveNative h k args
  ({ page := h, base, wasm0, wk, budget, modAnswers }, ans)

/-! ## The session -/

structure Session where
  heap : JHeap
  /-- The object prelude.js returned: `call`, `dispatch`, `report`, `start`, `script`,
  `url`, `release`. -/
  api : JS.Value
  limits : Page.Limits
  /-- Engine steps run in total. -/
  steps : Nat := 0
  /-- Promise jobs run in total. -/
  jobs : Nat := 0
  /-- Tasks, frame callbacks and events run in total. -/
  tasks : Nat := 0
  errors : Array String := #[]
  lastFrame : Option Nat := none
  /-- The state of trusted input (`WebDriver.Input.Trusted`: the keys and buttons the user
  holds, the last user activation). It is a field of the session and not of the heap: a
  run of the engine is a function of the heap (`Session.run`), so no script and no import
  reads or changes it (`Session.run_trusted`). Only `setTrusted` changes it, and only the
  host's input actions call that (`WebScripts`, action `actions`). -/
  trusted : L4Factoidal.WebDriver.Input.Trusted := {}
  /-- The modules that `import()` and the module scripts of frames load while the page runs
  (`LeanJSModules.Dyn`, `serveModules`). -/
  dyn : LeanJSModules.Dyn := {}
  deriving Inhabited

def Session.setTrusted (s : Session) (t : L4Factoidal.WebDriver.Input.Trusted) : Session := { s with trusted := t }

def Session.host (s : Session) : Host := (s.heap.host.map (·.page)).getD default

/-- Set the page host. The heap is taken apart first, so the arena is not copied. -/
def Session.setHost (s : Session) (h : Host) : Session :=
  let ⟨heap, api, limits, steps, jobs, tasks, errors, lastFrame, trusted, dyn⟩ := s
  let lh := heap.host.getD default
  ⟨{ heap with host := some { lh with page := h } }, api, limits, steps, jobs, tasks, errors, lastFrame, trusted, dyn⟩

/-- The worker part of the host (`Hosts.LeanJSWorkers`). -/
def Session.wk (s : Session) : WorkerHost := (s.heap.host.map (·.wk)).getD {}

/-- Set the worker part of the host (the heap taken apart, as `setHost`). -/
def Session.setWk (s : Session) (wk : WorkerHost) : Session :=
  let ⟨heap, api, limits, steps, jobs, tasks, errors, lastFrame, trusted, dyn⟩ := s
  let lh := heap.host.getD default
  ⟨{ heap with host := some { lh with wk } }, api, limits, steps, jobs, tasks, errors, lastFrame, trusted, dyn⟩

/-- Whether the realm has made no ask of workers and holds no event from them: the case of
every page that makes no worker, checked once per microtask checkpoint. -/
def Session.wkIdle (s : Session) : Bool :=
  match s.heap.host with
  | some lh => lh.wk.ops.isEmpty && lh.wk.nextId == 1
  | none => true

/-- The step budget of each run of this session (`runBudget` for a page). -/
def Session.setBudget (s : Session) (budget : Nat) : Session :=
  let ⟨heap, api, limits, steps, jobs, tasks, errors, lastFrame, trusted, dyn⟩ := s
  let lh := heap.host.getD default
  ⟨{ heap with host := some { lh with budget } }, api, limits, steps, jobs, tasks, errors, lastFrame, trusted, dyn⟩

def Session.fail (s : Session) (what : String) : Session :=
  { s with errors := if s.errors.size < 256 then s.errors.push what else s.errors }

/-- One run of the engine: the budget is set, the steps it used counted, and the loop's
clock moves up to script time at the end (as `Page.Session.run`). -/
def Session.run (s : Session) (f : JHeap → (JS.Outcome × JS.Value) × JHeap) : Session × JS.Outcome × JS.Value :=
  let ⟨heap, api, limits, steps, jobs, tasks, errors, lastFrame, trusted, dyn⟩ := s
  let lh := heap.host.getD default
  let page := lh.page
  let page := { page with time := page.time.atRun page.loop.clock steps }
  let wasm0 := page.wasm.steps
  let budget := lh.budget
  let heap := { heap with steps := budget.toUInt64, host := some { lh with page, base := steps, wasm0 } }
  let ((o, v), heap) := f heap
  let lh := heap.host.getD default
  -- The page's WebAssembly ran in this run's natives: its instructions are script time too.
  let steps := steps + (budget - heap.steps.toNat) + (lh.page.wasm.steps - wasm0)
  let page := lh.page
  let time := page.time.atRun page.loop.clock steps
  let page := { page with time, loop := { page.loop with clock := time.sync page.loop.clock } }
  (⟨{ heap with host := some { lh with page } }, api, limits, steps, jobs, tasks, errors, lastFrame, trusted, dyn⟩, o, v)

/-- One run of the engine with any answer (as `run`). -/
def Session.runG {α : Type} (s : Session) (f : JHeap → α × JHeap) : Session × α :=
  let ⟨heap, api, limits, steps, jobs, tasks, errors, lastFrame, trusted, dyn⟩ := s
  let lh := heap.host.getD default
  let page := lh.page
  let page := { page with time := page.time.atRun page.loop.clock steps }
  let wasm0 := page.wasm.steps
  let budget := lh.budget
  let heap := { heap with steps := budget.toUInt64, host := some { lh with page, base := steps, wasm0 } }
  let (a, heap) := f heap
  let lh := heap.host.getD default
  let steps := steps + (budget - heap.steps.toNat) + (lh.page.wasm.steps - wasm0)
  let page := lh.page
  let time := page.time.atRun page.loop.clock steps
  let page := { page with time, loop := { page.loop with clock := time.sync page.loop.clock } }
  (⟨{ heap with host := some { lh with page } }, api, limits, steps, jobs, tasks, errors, lastFrame, trusted, dyn⟩, a)

/-- The text of an outcome that is not normal. -/
def failure : JS.Outcome → Option String
  | .ok => none
  | .threw _ m => some m
  | .syntaxError m => some m
  | .halted w => some s!"halted: {w}"

/-- A method of the prelude's object. -/
def Session.api? (s : Session) (name : String) (args : Array JS.Value) : Session × JS.Value :=
  let api := s.api
  let (s, o, v) := s.run fun h => JS.callMethod h api name args
  match failure o with
  | some m => (s.fail m, v)
  | none => (s, v)

/-- How many runs' budgets a microtask checkpoint has. A checkpoint runs every job that is
queued, and the jobs that those queue, in one run (HTML's "perform a microtask checkpoint"):
a page that chains its work through promises does all of it there. The WPT `wasm/core` pages
chain 10,000 to 15,000 tests that way; the largest took 13 M steps (2026-11-13), past one run's
5 M, so the harness never finished. A job that loops for ever, or a chain that never ends,
still stops: after `checkpointRuns` budgets. -/
def checkpointRuns : Nat := 8

/-- The jobs of a microtask checkpoint, with `checkpointRuns` budgets. -/
def Session.drainJobs (s : Session) : Session :=
  let budget := (s.heap.host.getD default).budget
  let s := s.setBudget (checkpointRuns * budget)
  let (s, o, v) := s.run fun h => let ((o, n), h) := JS.checkpoint h; ((o, .num (Float.ofNat n)), h)
  let s := s.setBudget budget
  let n := match v with | .num x => x.toUInt64.toNat | _ => 0
  let s := { s with jobs := s.jobs + n }
  match failure o with
  | some m => s.fail m
  | none => s

/-- The most unhandled rejections reported to the embedder (`errors`) at one checkpoint; the
others still get their `unhandledrejection` event. -/
def maxRejectionReports : Nat := 64

/-- One promise of `notifyRejected`: its `unhandledrejection` event, and its report when no
listener canceled it (at most `maxRejectionReports` at one checkpoint). -/
def Session.rejectionStep (acc : Session × Nat) (x : Nat × JS.Value) : Session × Nat :=
  let r := acc.1.api? "rejection" #[.obj x.1, x.2]
  match r.2 with
  | .str t => if acc.2 < maxRejectionReports then (r.1.fail (JS.Str.toHost t), acc.2 + 1) else (r.1, acc.2)
  | _ => (r.1, acc.2)

/-- HTML "notify about rejected promises" (section 8.1.5.7), after a checkpoint: for each promise
rejected with no handler (`JS.takeRejected`), `unhandledrejection` at the window (the prelude's
`rejection`); when no listener canceled it, the reason's string form goes in `errors`, as a
browser reports it in its console. The listeners' jobs run in one more checkpoint; a promise they
reject is reported after the next checkpoint. Not done: `rejectionhandled` (a handler added
later) and the "outstanding rejected promises weak set". -/
def Session.notifyRejected (s : Session) : Session :=
  if s.heap.rejected.isEmpty then s else
  let r := JS.takeRejected s.heap
  let s := { s with heap := r.2 }
  if r.1.isEmpty then s else (r.1.foldl Session.rejectionStep (s, 0)).1.drainJobs

/-- The microtask checkpoint (HTML "perform a microtask checkpoint"): the jobs, then the
notification about rejected promises. With no module loads (`runJobs`). -/
def Session.checkpointJobs (s : Session) : Session :=
  s.drainJobs.notifyRejected

/-- Report a new error at the window: a SyntaxError (`isSyntax`) or a TypeError with `msg`
(HTML "report an exception" of a module script's error to rethrow). -/
def Session.reportNew (s : Session) (isSyntax : Bool) (msg : String) : Session :=
  let msg := if msg.startsWith "SyntaxError: " then (msg.drop 13).toString else msg
  let (s, v) := s.runG fun h => JS.newError h (if isSyntax then .syntax else .type) msg
  (s.api? "report" #[v]).1.fail ((if isSyntax then "SyntaxError: " else "TypeError: ") ++ msg)

/-- Run a classic script; an exception is reported at the window (HTML "report an
exception", the prelude's `report`) and recorded. A script that does not parse has a
SyntaxError as its error to rethrow (HTML "create a classic script", step 9), reported the
same way: `window.onerror` and `error` listeners see it. -/
def Session.eval (s : Session) (src : String) : Session :=
  let (s, o, _) := s.run fun h => let (o, h) := JS.evalScript h src; ((o, .undef), h)
  match o with
  | .ok => s
  | .threw v m => (s.api? "report" #[v]).1.fail m
  | .syntaxError m => s.reportNew true m
  | o => s.fail ((failure o).getD "")

/-- Run a classic script whose errors are muted (HTML "muted errors": an external script of
another origin, fetched without CORS): an exception, or a script that does not parse, is
reported to the page as "Script error." with no URL, position or error value (the prelude's
`reportMuted`), never with what it threw. The embedder's record keeps the message. -/
def Session.evalMuted (s : Session) (src : String) : Session :=
  let (s, o, _) := s.run fun h => let (o, h) := JS.evalScript h src; ((o, .undef), h)
  match o with
  | .ok => s
  | .threw _ m => (s.api? "reportMuted" #[]).1.fail m
  | .syntaxError m => (s.api? "reportMuted" #[]).1.fail ("SyntaxError: " ++ m)
  | o => s.fail ((failure o).getD "")

/-- Whether the classic script element `node` that the embedder fetched has muted errors: its
`src`, resolved against its document's base URL, is of a tuple origin other than the page's
(not `data:`). The embedder followed any redirect; one to another origin is not seen here. A
page of an opaque origin (`file:`, `about:`) mutes none. Inline scripts never are. The bases
are tracked from the first external script on (`ensureBases`). -/
def Session.scriptMuted (s : Session) (node : Nat) : Session × Bool :=
  let h := s.host
  match Hosts.Dom.attrValue? h.dom.dom node "src" with
  | none => (s, false)
  | some v =>
    let page := h.web.net.page
    if page.origin == "null" || page.origin.isEmpty then (s, false) else
    let v := v.trimAscii.toString
    let mutedFor := fun (u : L4Factoidal.WHATWG.URL.Url) => !(u.href.startsWith "data:" || u.origin == page.origin)
    -- an absolute URL needs no base: the bases stay untracked
    match L4Factoidal.WHATWG.URL.parseUrl v none with
    | some u => (s, mutedFor u)
    | none =>
      let d := h.dom.ensureBases
      let base := d.documentBase (h.dom.dom.get node).doc
      let muted := match L4Factoidal.WHATWG.URL.parseUrl v (some base) with
        | some u => mutedFor u
        | none => false
      (s.setHost { h with dom := d }, muted)

def Session.dispatchOnly (s : Session) (target : Nat) (type : String) : Session × Bool :=
  let (s, v) := s.api? "dispatch" #[.num (Float.ofNat target), .str type, .num (Float.ofNat (Page.flagsOf type))]
  ({ s with tasks := s.tasks + 1 }, match v with | .str "prevented" => true | _ => false)

def Session.callbackOnly (s : Session) (cb : Nat) (target : Int) (arg : Nat) : Session :=
  let (s, _) := s.api? "call" #[.num (Float.ofNat cb), .num (Float.ofInt target), .num (Float.ofNat arg)]
  { s with tasks := s.tasks + 1 }

def Session.release (s : Session) (cb : Nat) : Session := (s.api? "release" #[.num (Float.ofNat cb)]).1

/-! ### Trusted input is out of reach of scripts

Everything a page's script does, and everything an import does for it, happens inside a
run of the engine: a function of the heap that `Session.run` or `Session.runG` is given.
The theorems below say that such a run leaves `Session.trusted` as it was, whatever the
function is. So the keys and buttons held and the user activation of a session change
only where `Session.setTrusted` is called: in the host's input actions. -/

/-- Isolation (run). Says: a run of the engine with any function of the heap (any script,
with any imports) leaves the trusted input state unchanged. Does not say: that the
script can not make events of its own (it can; `dispatchEvent` marks them untrusted in
the prelude, which Lean does not check). -/
theorem Session.run_trusted (s : Session) (f : JHeap → (JS.Outcome × JS.Value) × JHeap) :
    (s.run f).1.trusted = s.trusted := by
  obtain ⟨heap, api, limits, steps, jobs, tasks, errors, lastFrame, trusted, dyn⟩ := s
  rfl

/-- Isolation (run with any answer). Says: as `run_trusted`, for `runG`. Does not say:
more than that. -/
theorem Session.runG_trusted {α : Type} (s : Session) (f : JHeap → α × JHeap) :
    (s.runG f).1.trusted = s.trusted := by
  obtain ⟨heap, api, limits, steps, jobs, tasks, errors, lastFrame, trusted, dyn⟩ := s
  rfl

theorem Session.setBudget_trusted (s : Session) (budget : Nat) : (s.setBudget budget).trusted = s.trusted := by
  obtain ⟨heap, api, limits, steps, jobs, tasks, errors, lastFrame, trusted, dyn⟩ := s
  rfl

theorem Session.setHost_trusted (s : Session) (h : Host) : (s.setHost h).trusted = s.trusted := by
  obtain ⟨heap, api, limits, steps, jobs, tasks, errors, lastFrame, trusted, dyn⟩ := s
  rfl

theorem Session.fail_trusted (s : Session) (what : String) : (s.fail what).trusted = s.trusted := rfl

/-- Isolation (a call of the prelude). Says: a call of a method of the prelude's object
(a dispatch, a callback) leaves the trusted input state unchanged. Does not say: what
the method does to the page. -/
theorem Session.api?_trusted (s : Session) (name : String) (args : Array JS.Value) :
    (s.api? name args).1.trusted = s.trusted := by
  simp only [Session.api?]
  repeat' split
  all_goals simp [Session.fail_trusted, Session.run_trusted]

/-- Isolation (an event). Says: dispatching an event to the page's listeners, trusted or
not, leaves the trusted input state unchanged: a listener can not press a key, hold a
button or give the page user activation. Does not say: that listeners run (that is the
prelude's dispatch). -/
theorem Session.dispatchOnly_trusted (s : Session) (target : Nat) (type : String) :
    (s.dispatchOnly target type).1.trusted = s.trusted := by
  simp [Session.dispatchOnly, Session.api?_trusted]

/-- Isolation (a timer or frame callback). Says: running a callback of the page leaves the
trusted input state unchanged. Does not say: more than that. -/
theorem Session.callbackOnly_trusted (s : Session) (cb : Nat) (target : Int) (arg : Nat) :
    (s.callbackOnly cb target arg).trusted = s.trusted := by
  simp [Session.callbackOnly, Session.api?_trusted]

/-- Isolation (microtasks). Says: the microtask checkpoint (every promise job of the
page) leaves the trusted input state unchanged. Does not say: more than that. -/
theorem Session.drainJobs_trusted (s : Session) : s.drainJobs.trusted = s.trusted := by
  simp only [Session.drainJobs]
  repeat' split
  all_goals simp [Session.fail_trusted, Session.setBudget_trusted, Session.run_trusted]

theorem Session.rejectionStep_trusted (acc : Session × Nat) (x : Nat × JS.Value) :
    (Session.rejectionStep acc x).1.trusted = acc.1.trusted := by
  unfold Session.rejectionStep
  dsimp only
  split
  · split <;> simp [Session.fail_trusted, Session.api?_trusted]
  · simp [Session.api?_trusted]

theorem Session.notifyRejected_trusted (s : Session) : s.notifyRejected.trusted = s.trusted := by
  have hf : ∀ (l : List (Nat × JS.Value)) (acc : Session × Nat),
      (l.foldl Session.rejectionStep acc).1.trusted = acc.1.trusted := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons x l ih => intro acc; rw [List.foldl_cons, ih, Session.rejectionStep_trusted]
  unfold Session.notifyRejected
  split
  · rfl
  · dsimp only
    split
    · rfl
    · rw [Session.drainJobs_trusted, ← Array.foldl_toList, hf]

theorem Session.checkpointJobs_trusted (s : Session) : s.checkpointJobs.trusted = s.trusted := by
  simp only [Session.checkpointJobs, Session.notifyRejected_trusted, Session.drainJobs_trusted]

/-- Only the setter. Says: `setTrusted` gives exactly the state it is given, and changes
nothing a script can read: the host, and so the DOM and the event loop, stay as they
were. Does not say: who calls it (the host's input actions; read `WebScripts`). -/
theorem Session.setTrusted_spec (s : Session) (t : L4Factoidal.WebDriver.Input.Trusted) :
    (s.setTrusted t).trusted = t ∧ (s.setTrusted t).host = s.host := ⟨rfl, rfl⟩

/-! ## Modules loaded while the page runs (`LeanJSModules.Dyn`)

HTML §8.1.5.5 HostLoadImportedModule for `import()`, and the module scripts of frames
(https://github.com/danbri/factoidal-core/issues/1170). After each microtask checkpoint
(`runJobs`) the session takes the `import()` calls of the heap (`JS.HeapOf.importQueue`) and
the answers that came (`LHost.modAnswers`); for each load whose graph has every answer it links
and evaluates the graph (`JS.runModuleGraph`, once per module) and settles the promise with the
namespace or the error; for the others it asks the prelude for the requests not made yet
(`importFetch`: an element request, destination `script`, CORS mode). The specifier of an
`import()` call is resolved against the document's base URL (not yet the base of the module or
the frame document that called it). -/

/-- The loader job of module script element `id` of document `doc` (inline, or with `src`
resolved against the document's base URL), or `none` when its `src` is empty or does not parse
(the element then gets `error`). -/
def moduleJobOf (d : Page.DomHost) (id doc : Nat) : Option LeanJSModules.DynJob :=
  let base := d.documentBase doc
  let cred := ((Hosts.Dom.attrValue? d.dom id "crossorigin").map (·.trimAscii.toString.toLower)) == some "use-credentials"
  match Hosts.Dom.attrValue? d.dom id "src" with
  | some src =>
    (if src.isEmpty then none else (WHATWG.URL.parseUrl src (some base)).map (·.serialize)).map fun u =>
      { target := .url u, node := some id, credentials := cred, doc }
  | none => some { target := .inline base ((d.dom.textContent id).getD ""), node := some id, credentials := cred, doc }

/-- Give the module scripts that page scripts inserted to the loader (a job each, in the
document's import map), or fire `error` at one whose `src` does not parse. -/
def Session.takeInserted (s : Session) : Session := Id.run do
  let d := s.host.dom.ensureBases
  let ins := d.modules.inserted
  let mut s := s.setHost { s.host with dom := { d with modules := { d.modules with inserted := #[] } } }
  for id in ins do
    let doc := Hosts.Dom.docOf s.host.dom.dom id
    match moduleJobOf s.host.dom id doc with
    | some j =>
      if s.dyn.jobs.size < LeanJSModules.maxDynJobs then
        s := { s with dyn := { s.dyn with jobs := s.dyn.jobs.push j } }
    | none => s := (s.dispatchOnly id "error").1
  return s

/-- Resolve the specifier of an `import()` call with the page document's import map; on success
the session keeps the record in the resolved module set. -/
def Session.resolveImport (s : Session) (base spec : String) : Except String String × Session :=
  match (s.host.dom.modules.globalOf 0).resolve base spec with
  | (.error msg, _) => (.error msg, s)
  | (.ok u, g) => (.ok u, s.setHost { s.host with dom := { s.host.dom with modules := s.host.dom.modules.setGlobal 0 g } })

/-- Try to have the graph of job `j` with the import map of its document. -/
def Session.attemptJob (s : Session) (j : LeanJSModules.DynJob) :
    Except (Array String) (LeanJSModules.Loader × LeanJSModules.Entry) :=
  ({ s.dyn with l := { s.dyn.l with imap := s.host.dom.modules.globalOf j.doc } }).attempt j.target

/-- Commit the loader of a job of document `doc`, with its import map back on the document. -/
def Session.commitLoader (s : Session) (doc : Nat) (l : LeanJSModules.Loader) : Session :=
  let s := { s with dyn := { s.dyn with l } }
  s.setHost { s.host with dom := { s.host.dom with modules := s.host.dom.modules.setGlobal doc l.imap } }

/-- The most rounds of `serveModules` after one checkpoint. -/
def maxImportRounds : Nat := 64

def Session.settleImport (s : Session) (pid : Nat) (v : JS.Value) (reject : Bool) : Session :=
  { s with heap := JS.settleImport s.heap pid v reject }

def Session.rejectImport (s : Session) (pid : Nat) (k : JS.ErrKind) (msg : String) : Session :=
  let (s, v) := s.runG fun h => JS.newError h k msg
  s.settleImport pid v true

/-- Evaluate the committed graph of job `j` from `root` (`JS.runModuleGraph`): settle the
promise of an `import()` with the namespace or the error, or report a module script's error and
fire `load` at an external one. The job is kept while its root is an async module still
evaluating. -/
def Session.evalJob (s : Session) (j : LeanJSModules.DynJob) (root : Nat) (external : Bool) :
    Session × Option LeanJSModules.DynJob :=
  let g := s.dyn.l.graph
  let (s, (o, lv)) := s.runG fun h => JS.runModuleGraph h g root s.dyn.lives
  let s := { s with dyn := { s.dyn with lives := lv } }
  match o with
  | .threw v m =>
    match j.promise with
    | some pid => (s.settleImport pid v true, none)
    | none => ((s.api? "report" #[v]).1.fail m, none)
  | .ok =>
    let pending := match lv[root]? with | some (some l) => l.state == 3 | _ => false
    if pending then (s, some { j with root := some root }) else
    match j.promise with
    | some pid =>
      let (s, (ns, lv)) := s.runG fun h => JS.moduleNamespace h g root s.dyn.lives
      let s := { s with dyn := { s.dyn with lives := lv } }
      (s.settleImport pid (ns.getD .undef) false, none)
    | none =>
      match j.node with
      | some node => (if external then (s.dispatchOnly node "load").1 else s, none)
      | none => (s, none)
  | o => (s.fail ((failure o).getD ""), none)

/-- A job whose graph is committed: what `LeanJSModules.outcome` says it does. -/
def Session.finishJob (s : Session) (j : LeanJSModules.DynJob) (e : LeanJSModules.Entry) :
    Session × Option LeanJSModules.DynJob :=
  let external := match j.target with | .url _ => true | _ => false
  match j.worklet with
  | some id =>
    -- HTML §11.3 addModule: a graph that did not fetch or parse rejects with an AbortError;
    -- else the promise resolves (the worklet's global scope is not made here)
    let ok := match LeanJSModules.outcome s.dyn.l e external with | .run _ _ => true | _ => false
    ((s.api? "workletDone" #[.num (Float.ofNat id), .bool ok]).1, none)
  | none =>
  match LeanJSModules.outcome s.dyn.l e external with
  | .fetchError =>
    match j.promise, j.node with
    | some pid, _ =>
      let what := match j.target with | .url u => u | _ => "an inline module"
      (s.rejectImport pid .type s!"Failed to fetch dynamically imported module: {what}", none)
    | none, some node => ((s.dispatchOnly node "error").1, none)
    | none, none => (s, none)
  | .rethrow isSyntax msg =>
    match j.promise with
    | some pid =>
      let msg := if msg.startsWith "SyntaxError: " then (msg.drop 13).toString else msg
      (s.rejectImport pid (if isSyntax then .syntax else .type) msg, none)
    | none => (s.reportNew isSyntax msg, none)
  | .run root external => s.evalJob j root external

/-- One round of `serveModules`: the `import()` calls, the answers, then each waiting job. The
answer says whether anything moved (a call, an answer, a job that ended). -/
def Session.modulesRound (s : Session) : Session × Bool := Id.run do
  let mut s := s
  let mut moved := false
  let mut ran := false
  -- the `import()` calls of the turn
  let q := s.heap.importQueue.getD #[]
  if !q.isEmpty then
    moved := true
    -- a call settled here (a specifier that does not resolve, a module type) has reactions:
    -- the checkpoint at the end of the round runs them, so a later `import()` that they make
    -- is served in the next round, not at an unrelated later task
    ran := true
    s := { s with heap := { s.heap with importQueue := some #[] } }
    let d := s.host.dom.ensureBases
    s := s.setHost { s.host with dom := d }
    let base := d.documentBase 0
    for (spec, ty, pid) in q do
      if ty != "" then
        s := s.rejectImport pid .type s!"import(): a module of type '{ty}' is not supported"
      else match s.resolveImport base spec with
        | (.error msg, _) => s := s.rejectImport pid .type msg
        | (.ok u, s') =>
          s := s'
          if s.dyn.jobs.size ≥ LeanJSModules.maxDynJobs then
            s := s.rejectImport pid .type "import(): too many module loads at once"
          else s := { s with dyn := { s.dyn with jobs := s.dyn.jobs.push { target := .url u, promise := some pid } } }
  -- the worklets' `addModule` calls
  let wq := (s.heap.host.map (·.workletReqs)).getD #[]
  if !wq.isEmpty then
    moved := true
    s := { s with heap := { s.heap with host := s.heap.host.map fun lh => { lh with workletReqs := #[] } } }
    for (u, cred, id) in wq do
      if s.dyn.jobs.size ≥ LeanJSModules.maxDynJobs then
        s := (s.api? "workletDone" #[.num (Float.ofNat id), .bool false]).1
      else s := { s with dyn := { s.dyn with jobs := s.dyn.jobs.push { target := .url u, credentials := cred, worklet := some id } } }
  -- the module scripts that page scripts inserted (`Hosts.Dom` op 139)
  if !s.host.dom.modules.inserted.isEmpty then
    moved := true
    s := s.takeInserted
  -- the answers that came
  let ans := (s.heap.host.map (·.modAnswers)).getD #[]
  if !ans.isEmpty then
    moved := true
    s := { s with heap := { s.heap with host := s.heap.host.map fun lh => { lh with modAnswers := #[] } } }
    for (url, h) in ans do
      let r := (s.host.web.net.get? h).bind (·.response)
      let d := s.dyn
      s := { s with dyn := { d with fetched := d.fetched.push (LeanJSModules.dynAnswer url r),
                                    requested := d.requested.filter (· != url) } }
  -- the jobs
  let jobs := s.dyn.jobs
  s := { s with dyn := { s.dyn with jobs := #[] } }
  let mut keep : Array LeanJSModules.DynJob := #[]
  for j in jobs do
    match j.root with
    | some root =>
      let (s', k) := s.evalJob j root false
      s := s'
      ran := true
      match k with
      | some k => keep := keep.push k
      | none => moved := true
    | none =>
      match s.attemptJob j with
      | .ok (l, e) =>
        s := s.commitLoader j.doc l
        let (s', k) := s.finishJob j e
        s := s'
        ran := true
        match k with
        | some k => keep := keep.push k
        | none => moved := true
      | .error want =>
        for u in want do
          let d := s.dyn
          if !d.requested.contains u && !d.fetched.any (·.url == u) && d.fetched.size + d.requested.size < LeanJSModules.maxDynFetches then
            s := { s with dyn := { d with requested := d.requested.push u } }
            s := (s.api? "importFetch" #[.str (JS.Str.ofHost u), .bool j.credentials, .bool j.worklet.isSome]).1
        keep := keep.push j
  s := { s with dyn := { s.dyn with jobs := keep ++ s.dyn.jobs } }
  if ran then s := s.checkpointJobs
  return (s, moved)

/-- The module loads of the session after a checkpoint (`modulesRound`, until nothing moves, at
most `maxImportRounds` rounds). A session with no `import()` call, no answer and no async module
evaluating does nothing. -/
def Session.serveModules (s : Session) : Session := Id.run do
  let busy := fun (s : Session) =>
    !(s.heap.importQueue.getD #[]).isEmpty || !s.host.dom.modules.inserted.isEmpty || !((s.heap.host.map (·.modAnswers)).getD #[]).isEmpty ||
      !((s.heap.host.map (·.workletReqs)).getD #[]).isEmpty ||
      s.dyn.jobs.any (·.root.isSome)
  if !busy s then return s
  let trusted := s.trusted
  let mut s := s
  for _ in [0:maxImportRounds] do
    if !busy s then break
    let (s', moved) := s.modulesRound
    s := s'
    if !moved then break
  return { s with trusted }

/-- Isolation (module loads). Says: the module loads after a checkpoint leave the trusted input
state unchanged. Does not say: more than that. -/
theorem Session.serveModules_trusted (s : Session) : s.serveModules.trusted = s.trusted := by
  unfold Session.serveModules
  dsimp only [Id.run]
  split <;> rfl

/-- The microtask checkpoint (HTML "perform a microtask checkpoint"): the jobs, then the
notification about rejected promises, then the module loads they asked for (`serveModules`). -/
def Session.runJobs (s : Session) : Session :=
  s.checkpointJobs.serveModules

theorem Session.runJobs_trusted (s : Session) : s.runJobs.trusted = s.trusted := by
  simp only [Session.runJobs, Session.serveModules_trusted, Session.checkpointJobs_trusted]

/-- The session as an engine of `Hosts.PageEvents`. -/
def engine : PageEvents.Engine Session :=
  { host := Session.host, setHost := Session.setHost, dispatchOnly := Session.dispatchOnly,
    callbackOnly := Session.callbackOnly, release := Session.release, runJobs := Session.runJobs,
    lastFrame := Session.lastFrame, setLastFrame := fun s f => { s with lastFrame := f } }

/-! ## Import maps of parsed documents (`HTML.ImportMap`)

HTML "prepare the script element" for a parsed `importmap` script: an inline one is parsed and
registered at once ("register an import map"), its error to rethrow is reported at the window;
one with `src` fires `error` (a task). The parsed import maps of the page are registered in
tree order, each before the first classic script after it (`registerImportMaps`), the rest
before the module scripts run (https://github.com/danbri/factoidal-core/issues/1582). -/

/-- Register the parsed `importmap` script elements with a node in `[lo, hi)`. -/
def Session.registerImportMapRange (s : Session) (lo hi : Nat) : Session := Id.run do
  let mut s := s
  for id in [lo:hi] do
    let n := s.host.dom.dom.get id
    if !(DOM.Dom.isHtmlElement n "script" && LeanJSModules.kindOf n == .importmap) then continue
    if s.host.dom.modules.blocked.contains id then continue
    if (Hosts.Dom.attrValue? s.host.dom.dom id "src").isSome then
      s := engine.setLoop s ((engine.loop s).queueTask .domManipulation 0 (some { type := "error", target := id }))
      continue
    let text := (s.host.dom.dom.textContent id).getD ""
    if text.isEmpty then continue
    let doc := Hosts.Dom.docOf s.host.dom.dom id
    let d := s.host.dom.ensureBases
    let (g, _, err) := (d.modules.globalOf doc).register text (d.documentBase doc)
    s := s.setHost { s.host with dom := { d with modules := d.modules.setGlobal doc g } }
    if let some e := err then s := s.reportNew e.isSyntax e.msg
  return s

/-- Register the page's parsed import maps with a node below `upTo` that are not registered yet
(only the nodes the parser made: `bases.parsed`). -/
def Session.registerImportMaps (s : Session) (upTo : Nat) : Session :=
  let m := s.host.dom.modules
  let hi := min upTo (s.host.dom.bases.parsed.getD s.host.dom.dom.size)
  if hi ≤ m.scanned then s else
  let s := s.setHost { s.host with dom := { s.host.dom with modules := { m with scanned := hi } } }
  let s := s.registerImportMapRange m.scanned hi
  -- at the end of the parsed nodes: the specifiers that the start-up graphs resolved join the
  -- page's resolved module set (after its parsed import maps, which they were resolved with)
  if hi < (s.host.dom.bases.parsed.getD s.host.dom.dom.size) || s.host.dom.modules.pending.isEmpty then s else
  let m := s.host.dom.modules
  let g := m.globalOf 0
  s.setHost { s.host with dom := { s.host.dom with modules := { m.setGlobal 0 { g with resolved := g.resolved ++ m.pending } with pending := #[] } } }

/-! ## Module scripts (`LeanJSModules`, `JS.Modules`) -/

/-- Run one module script (HTML "execute the script element" for a module script): fire
`error` for a failed fetch, report its error to rethrow, or link and evaluate its graph and
report what it threw; a microtask checkpoint after it, then `load` for an external one. -/
def Session.runModule (s : Session) (g : JS.ModGraph) (lives : JS.ModLives) (node : Nat)
    (oc : LeanJSModules.Outcome) : Session × JS.ModLives :=
  -- the parsed import maps after the last classic script are registered before the first
  -- module script runs (`registerImportMaps` registers each once)
  let s := s.registerImportMaps s.host.dom.dom.size
  match oc with
  | .fetchError => ((s.dispatchOnly node "error").1, lives)
  | .rethrow isSyntax msg => (s.reportNew isSyntax msg, lives)
  | .run root external =>
    let (s, (o, lv)) := s.runG fun h => JS.runModuleGraph h g root lives
    let s := match o with
      | .ok => s
      | .threw v m => (s.api? "report" #[v]).1.fail m
      | o => s.fail ((failure o).getD "")
    let s := engine.checkpoint s
    ((if external then (s.dispatchOnly node "load").1 else s), lv)

/-! ## Starting a page -/

/-- The page objects (`tools/wasmvm/quickjs/prelude.js`, the file the QuickJS build
embeds). -/
def prelude : String := include_str "../../../../../tools/wasmvm/quickjs/prelude.js"

/-- A fresh realm with the page host on an empty document (no page objects yet). -/
def freshRealm (lim : Page.Limits := {}) : JHeap :=
  let host : Host := { dom := { dom := Page.emptyDocument, commandLimit := lim.commands, logLimit := lim.logs } }
  JS.freshHeapOf (some { page := host }) hostCall

/-- The realm with the page objects, on an empty document, made by running the prelude:
each page starts from it with its own arena, so the prelude runs once (as
`Page.Module'.base`). `LeanJSRealm.prepare` gives the same realm from the heap this left,
kept as data at build time (`snapshotData`), without lexing, parsing or running the
prelude. -/
def prepareSource (lim : Page.Limits := {}) : Except String Session := do
  let heap := { freshRealm lim with steps := runBudget.toUInt64 }
  let (nobj, heap) := JS.hostObject heap natives
  -- the structured clone and classic scripts for dedicated workers (`JS.Clone`): built-ins
  -- of the engine, not of the host, since they walk the heap
  let heap := JS.addNatives heap nobj #[("serialize", .x .cloneSerialize, 2), ("deserialize", .x .cloneDeserialize, 1),
    ("runScript", .x .classicScript, 1),
    -- a classic script whose source the engine holds and the realm never sees (`serveScript`)
    ("runFetched", .x .classicScriptHost, 1),
    -- the global object's slot for the page's named properties (`JS.namedGetterKey`)
    ("setNamedGetter", .x .namedGetterSet, 1),
    -- the URL Pattern Standard (`WHATWG.URLPattern`), for the prelude's URLPattern class
    ("urlPattern", .x .urlPattern, 4),
    -- the Streams Standard's queue and fill plan (`WHATWG.Streams`), for the prelude's classes
    ("streams", .x .streams, 6),
    -- the Temporal proposal's calendar arithmetic and strings (`Temporal`), for the prelude
    ("temporal", .x .temporal, 9),
    -- ECMA-402's language tags and Intl.Locale (`Intl.Tag`), for the prelude's Intl
    ("intl", .x .intl, 13)]
  let ((o, f), heap) := JS.evalValue heap prelude
  if let some m := failure o then throw s!"prelude: {m}"
  let ((o, api), heap) := JS.callFunction heap f .undef #[nobj]
  if let some m := failure o then throw s!"prelude: {m}"
  -- a promise the prelude rejected is the prelude's, not the page's (`JS.takeRejected`)
  return { heap := { heap with jobs := #[], jobHead := 0, rejected := #[] }, api, limits := lim }

/-- The mark of the prelude a snapshot was made from (its text's hash). -/
def preludeMark : String := toString (hash prelude)

/-- The realm of `prepareSource` as data (`JS.Snapshot.encode`), with the prelude's object
and `preludeMark`. `lake exe bubblepop-realm` writes it into `LeanJSRealmData.lean` at
build time (build-web-render.sh). A function of `Unit`, not a constant: a constant is computed
when the module is initialized, which ran the whole prelude at the first call into every
engine, for every page (about 300 ms of the Hub's first frame), and threw the result away. -/
def snapshotData (_ : Unit) : Except String String := do
  let s ← prepareSource
  JS.Snapshot.encode (freshRealm {}) s.heap #[s.api, .str preludeMark]

/-- The realm from snapshot data: the heap that `prepareSource` left, decoded on a fresh
realm; refused when it was made from another prelude or on another realm (then the data
is stale: build-web-render.sh makes it again). -/
def prepareWith (data : String) (lim : Page.Limits := {}) : Except String Session := do
  let (heap, extra) ← JS.Snapshot.decode (freshRealm lim) data
  match extra with
  | #[api, .str mark] =>
    if mark != preludeMark then throw "snapshot: made from another prelude"
    return { heap := { heap with steps := runBudget.toUInt64, jobs := #[], jobHead := 0, rejected := #[] }, api, limits := lim }
  | _ => throw "snapshot: no prelude object"

/-- The deepest nesting of JavaScript calls (`Heap.maxDepth`; deeper is a `RangeError`, as in
browsers). Natively 400. In the Foafnaut Wasm build the evaluator's frames are on the browser's
WebAssembly stack, which is about 1 MB in Chrome and Node (measured: a plain recursion
overflowed it at 368 calls, a call inside `try` in a `for` loop at 202, `Array.prototype.map`
callbacks at 128 levels of two calls), and overflowing it would stop the whole build, not the
script. The worst case measured was about 5.4 KB of that stack per call, so 100 calls use
about 540 KB, some 55 % of it. Safari's worker stack was not measured (record
2026-11-08-lean-js-engine.md, section 17). -/
def callDepth : Nat := if System.Platform.numBits == 32 then 100 else 400

/-- A start before its classic scripts: the session of the page on the prepared realm, its
arena, the script clock and the network state, the `start` and `url` calls of the page
objects. -/
def startBegin (base : Session) (dom : Arena) (url : String) (lim : Page.Limits := {})
    (reads : Reads := {}) (time : ScriptClock := {})
    (origins : Option (L4Factoidal.HTML.Frames.Origin × L4Factoidal.HTML.Frames.Origin) := none)
    (aboutBase : Option String := none) (aboutPolicyURL : Option String := none)
    (resolved : Array L4Factoidal.HTML.ImportMap.Record := #[]) (blockedImportMaps : Array Nat := #[]) : Session := Id.run do
  let gpu := L4Factoidal.PageGpu.State.empty lim.gpuPage lim.gpuReplay
  let domHost : Page.DomHost := {
    dom := dom, commandLimit := lim.commands, logLimit := lim.logs, framing := lim.frames, gpu := gpu, url,
    bases := {
      parsed := some dom.size
      about := aboutBase.toArray.map fun u => (0, u)
      aboutPolicies := aboutPolicyURL.toArray.map fun u => (0, u, [])
      encoding := L4Factoidal.WHATWG.Encoding.getEncoding lim.encoding
      policies := L4Factoidal.Net.Xhr.cspOf lim.csp lim.cspReportOnly lim.cspMeta }
    selfOrigin := origins.map (·.1), parentOrigin := origins.map (·.2), hostLoads := lim.hostLoads, popupBlocker := lim.popupBlocker
    -- the specifiers that the start-up module graphs resolved (`LeanJSModules.Loaded.resolved`)
    modules := { pending := resolved, blocked := blockedImportMaps } }
  -- the page's own iframes get browsing contexts before its scripts run (as `Page.Session.startP`)
  let domHost := if domHost.framing && dom.nodes.any Hosts.Dom.frameOwner then
    let d1 := Hosts.Dom.connectFrames domHost #[0]
    { d1 with navigations := d1.navigations.filter (!·.2.isEmpty) } else domHost
  let s := { base with
    -- `import()` calls queue for the session (`serveModules`), which loads their modules
    heap := { base.heap with maxDepth := callDepth.toUInt32, importQueue := some #[], importNoTypes := true }, dyn := {},
    limits := lim, steps := 0, jobs := 0, tasks := 0, errors := #[], lastFrame := none }
  -- Math.random: a seed of this session's own, not the realm snapshot's constant
  -- (`WebApi.mathRandomSeed`; as `LeanJSWorkers.start` does for a worker). With the constant
  -- every page drew the same sequence, so two pages' "random" tokens were equal.
  let s := match Hosts.WebApi.mathRandomSeed lim.entropy with
    | some x => { s with heap := { s.heap with rng := x } }
    | none => s
  let mut s := s.setHost { dom := domHost, reads, time, web := { entropy := lim.entropy, docEncoding := lim.encoding, privileged := lim.privileged, net := { enabled := lim.network, page := L4Factoidal.Net.PageFetch.Page.ofUrl url lim.hostCors lim.pageAddress lim.tor, client := url, policy := L4Factoidal.Net.Xhr.policyOfHeader lim.referrerPolicy, csp := L4Factoidal.Net.Xhr.cspOf lim.csp lim.cspReportOnly lim.cspMeta, cspHeader := !(L4Factoidal.Net.Xhr.cspOf lim.csp lim.cspReportOnly "").isEmpty, violations := lim.cspViolations, syncOk := lim.syncOk, syncAnswers := lim.syncAnswers, mayBlock := lim.mayBlock }, audio := { device := lim.audioDevice, autoplay := lim.autoplay }, prompts := lim.prompts } }
  s := (s.api? "start" #[]).1
  s := (s.api? "url" #[.str (JS.Str.ofHost url)]).1
  return s

/-- One classic script of a start: the current script set, the script, a checkpoint. -/
def startScript (s : Session) (node : Nat) (src : String) : Session :=
  let s := s.registerImportMaps node
  let (s, muted) := s.scriptMuted node
  let s := (s.api? "script" #[.num (Float.ofNat node)]).1
  engine.checkpoint (if muted then s.evalMuted src else s.eval src)

/-- The classic scripts `scripts` of a start, in order. -/
def startScripts (s : Session) (scripts : List (Nat × String)) : Session :=
  scripts.foldl (fun s p => startScript s p.1 p.2) s

/-- After the classic scripts: the module scripts of `mods`, `DOMContentLoaded`, the window's
`load` event as a task, and the tasks due at time 0. -/
def startFinish (s : Session) (mods : LeanJSModules.Loaded := {}) : Session := Id.run do
  let mut s := (s.api? "script" #[.num (-1)]).1
  -- the parsed import maps after the last classic script, and the specifiers that the module
  -- graphs resolved (the document's resolved module set)
  -- module scripts, deferred: after the classic scripts, in document order, before
  -- `DOMContentLoaded` (`document.currentScript` is null for them)
  let mut lives : JS.ModLives := #[]
  for (node, oc) in mods.scripts do
    let (s', lv) := s.runModule mods.graph lives node oc
    s := s'
    lives := lv
  s := s.registerImportMaps s.host.dom.dom.size
  s := (engine.dispatch s 0 "DOMContentLoaded").1
  if Hosts.Dom.framesLoading s.host.dom then
    s := s.setHost { s.host with dom := { s.host.dom with loadWaits := true } }
  else
    s := engine.setLoop s ((engine.loop s).queueTask .domManipulation 0 (some { type := "load", target := Page.windowId }))
  return (engine.advance s 0).1

/-- Start a page on the prepared realm (as `Page.start` and `Page.Session.startP`): the
content event handler attributes, the URL, the classic scripts in document order (each with
the current script set and a microtask checkpoint after it), the module scripts of `mods`
(`Session.runModule`), `DOMContentLoaded`, the
window's `load` event as a task, and the tasks due at time 0. `origins`: a sandboxed
frame's own session (`HTML.FrameSessions`), with its own origin and its parent's. -/
def start (base : Session) (dom : Arena) (url : String) (scripts : Array (Nat × String)) (lim : Page.Limits := {})
    (reads : Reads := {}) (time : ScriptClock := {})
    (origins : Option (L4Factoidal.HTML.Frames.Origin × L4Factoidal.HTML.Frames.Origin) := none)
    (mods : LeanJSModules.Loaded := {}) (aboutBase : Option String := none) (aboutPolicyURL : Option String := none) : Session :=
  startFinish (startScripts (startBegin base dom url lim reads time origins aboutBase aboutPolicyURL) scripts.toList) mods

/-! ### A start that waits for a sync answer goes on from the script that waited

A classic script that makes a sync request whose answer the host has not given yet sets
`syncWanted`; the host answers and the start is made again with the answer
(`Net.Xhr.syncFetch`: the answers are read in order, `syncUsed`). Made again from the
beginning, every script before that one runs again: on a news page with 130 such answers the
start ran about thirty times. `startUntil` stops at the first script that waits and keeps
the session as it was before that script; the start goes on from there (`startFrom`), with
the answers that came. The scripts before it read only the answers they read before (the
first answer they did not have would have made them wait), so they would give the same
session again; that is not proved here. What is proved: going on from a script, through
the same steps, is the start (`startScripts_split`, `start_eq_from`). -/

/-- The classic scripts from the start of `scripts`, stopping after the first one that waits
for a sync answer: the session, and the session before that script with the scripts from it
(none when no script waited). Only for a page that may make sync requests (`mayBlock`): the
kept session holds the heap as it was, so the next script's first write copies it. -/
def startUntil (s : Session) : List (Nat × String) → Session × Option (Session × List (Nat × String))
  | [] => (s, none)
  | (node, src) :: rest =>
    let s' := startScript s node src
    if s'.host.web.net.syncWanted.isSome then (s', some (s, (node, src) :: rest))
    else startUntil s' rest

/-- Kind: equivalence. Says: the scripts of a start are the scripts before any point and then
the scripts from it. -/
theorem startScripts_split (s : Session) (pre post : List (Nat × String)) :
    startScripts s (pre ++ post) = startScripts (startScripts s pre) post := by
  simp [startScripts, List.foldl_append]

/-- Kind: equivalence. Says: when `startUntil` runs to the end with no script waiting, it is
the classic scripts of the start. -/
theorem startUntil_none (s : Session) :
    ∀ (scripts : List (Nat × String)) (s' : Session), startUntil s scripts = (s', none) → s' = startScripts s scripts := by
  intro scripts
  induction scripts generalizing s with
  | nil => intro s' h; simp [startUntil] at h; simp [startScripts, h]
  | cons hd rest ih =>
    intro s' h
    obtain ⟨node, src⟩ := hd
    simp only [startUntil] at h
    split at h
    · simp at h
    · have := ih _ _ h
      simp only [startScripts, List.foldl_cons] at this ⊢
      exact this

/-- Kind: equivalence. Says: when `startUntil` stops, the point it keeps is on the way of the
start: the session it keeps is the scripts before the point, and the scripts it keeps are the
rest, so going on from it through the same steps is the start. -/
theorem startUntil_some (s : Session) :
    ∀ (scripts : List (Nat × String)) (s' k : Session) (rest : List (Nat × String)),
      startUntil s scripts = (s', some (k, rest)) →
        ∃ pre, scripts = pre ++ rest ∧ k = startScripts s pre := by
  intro scripts
  induction scripts generalizing s with
  | nil => intro s' k rest h; simp [startUntil] at h
  | cons hd tl ih =>
    intro s' k rest h
    obtain ⟨node, src⟩ := hd
    simp only [startUntil] at h
    split at h
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact ⟨[], by simp, by simp [startScripts]⟩
    · obtain ⟨pre, h1, h2⟩ := ih _ _ _ _ h
      exact ⟨(node, src) :: pre, by simp [h1], by simp [h2, startScripts, List.foldl_cons]⟩

/-- Kind: equivalence. Says: the start is the start from any point that `startUntil` keeps:
from the kept session, the kept scripts and the rest of the start. -/
theorem start_eq_from (base : Session) (dom : Arena) (url : String) (scripts : Array (Nat × String))
    (lim : Page.Limits) (reads : Reads) (time : ScriptClock)
    (origins : Option (L4Factoidal.HTML.Frames.Origin × L4Factoidal.HTML.Frames.Origin))
    (mods : LeanJSModules.Loaded) (s' k : Session) (rest : List (Nat × String))
    (h : startUntil (startBegin base dom url lim reads time origins) scripts.toList = (s', some (k, rest))) :
    start base dom url scripts lim reads time origins mods = startFinish (startScripts k rest) mods := by
  obtain ⟨pre, h1, h2⟩ := startUntil_some _ _ _ _ _ h
  unfold start
  rw [h1, startScripts_split, ← h2]

/-! ### A start in slices

The start of a page ran its classic scripts, its module scripts, `DOMContentLoaded` and
every task due at time 0 in one call, and a host showed the page only after it: on a news
article whose scripts hydrate the page in two `setTimeout(0)` tasks after forty module
scripts (9.6 M steps), the first frame waited 15 s for scripts that change little of what
the server sent. A browser shows the parsed page between such scripts and tasks.

`startSome` is the rest of a start after its classic scripts, with a `stop` that a host's
step budget sets: it is asked before each module script and before the events, and the
tasks due at 0 run in slices (`PageEvents.Engine.advanceUntil`). When it holds, the start
ends there: the session, and what is left (`StartRest`; the tasks still queued are in the
session's own loop, due at once). The host shows the page and goes on from the rest.
What is proved: with a `stop` that never holds it is the unsliced finish
(`startSome_never`, `startFinish_eq`), and going on from any stop without stopping gives
what the unsliced finish gives from the start (`startSome_resume`). Not proved: that a
page cannot tell a sliced start from an unsliced one when the host runs other actions
(input, network answers) between the slices; it can, as it can in a browser. -/

/-- The module scripts `scripts` of a start, in order (`Session.runModule`), with the
modules that live so far. -/
def startModules (g : JS.ModGraph) (s : Session) (lives : JS.ModLives) :
    List (Nat × LeanJSModules.Outcome) → Session × JS.ModLives
  | [] => (s, lives)
  | (node, oc) :: rest =>
    let r := s.runModule g lives node oc
    startModules g r.1 r.2 rest

/-- After the module scripts of a start: `DOMContentLoaded`, and the window's `load` event
queued as a task (or waiting for the page's frames). -/
def startEvents (s : Session) : Session :=
  -- the parsed import maps after the last classic script (when no module script ran)
  let s := s.registerImportMaps s.host.dom.dom.size
  let s := (engine.dispatch s 0 "DOMContentLoaded").1
  if Hosts.Dom.framesLoading s.host.dom then
    s.setHost { s.host with dom := { s.host.dom with loadWaits := true } }
  else
    engine.setLoop s ((engine.loop s).queueTask .domManipulation 0 (some { type := "load", target := Page.windowId }))

/-- What is left of a start that stopped (`startSome`): the module scripts not yet run, with
their graph and the modules that live, and then the events. -/
structure StartRest where
  graph : JS.ModGraph
  lives : JS.ModLives
  scripts : List (Nat × LeanJSModules.Outcome)

/-- The rest of a start from `scripts`, in slices: `stop` is asked before each module script
and before the events; the tasks due at 0 run until `stop` holds between two of them. The
session, and the rest when it stopped before the events (after them nothing is left here:
the tasks still due are in the session's loop). -/
def startSome (stop : Session → Bool) (g : JS.ModGraph) :
    Session → JS.ModLives → List (Nat × LeanJSModules.Outcome) → Session × Option StartRest
  | s, lives, [] =>
    if stop s then (s, some ⟨g, lives, []⟩)
    else ((engine.advanceUntil (startEvents s) 0 stop).1, none)
  | s, lives, (node, oc) :: rest =>
    if stop s then (s, some ⟨g, lives, (node, oc) :: rest⟩)
    else
      let r := s.runModule g lives node oc
      startSome stop g r.1 r.2 rest

/-- Kind: equivalence. Says: the loop of `startFinish` over the module scripts is
`startModules`. -/
theorem startModules_forIn (g : JS.ModGraph) :
    ∀ (xs : List (Nat × LeanJSModules.Outcome)) (s : Session) (lives : JS.ModLives),
      (forIn (m := Id) xs (s, lives) fun x st =>
        pure (ForInStep.yield ((st.fst.runModule g st.snd x.fst x.snd).fst, (st.fst.runModule g st.snd x.fst x.snd).snd))) =
      pure (startModules g s lives xs) := by
  intro xs
  induction xs with
  | nil => intro s lives; rfl
  | cons x rest ih =>
    intro s lives
    simp only [List.forIn_cons, pure_bind, startModules]
    exact ih _ _

/-- Kind: equivalence. Says: the finish of a start is its module scripts in order, the
events, and the tasks due at 0: the parts that `startSome` runs. -/
theorem startFinish_eq (s : Session) (mods : LeanJSModules.Loaded) :
    startFinish s mods =
      (engine.advance (startEvents (startModules mods.graph (s.api? "script" #[.num (-1)]).1 #[] mods.scripts.toList).1) 0).1 := by
  unfold startFinish startEvents
  simp only [← Array.forIn_toList]
  rw [startModules_forIn]
  simp only [pure_bind]
  split <;> rfl

/-- Kind: equivalence (a host that does not slice sees no change). Says: with a `stop` that
never holds, `startSome` runs every module script, the events and the tasks due at 0, and
nothing is left. -/
theorem startSome_never (g : JS.ModGraph) :
    ∀ (scripts : List (Nat × LeanJSModules.Outcome)) (s : Session) (lives : JS.ModLives),
      startSome (fun _ => false) g s lives scripts =
        ((engine.advance (startEvents (startModules g s lives scripts).1) 0).1, none) := by
  intro scripts
  induction scripts with
  | nil =>
    intro s lives
    simp only [startSome, startModules, Bool.false_eq_true, if_false]
    rw [PageEvents.Engine.advanceUntil_never]
  | cons x rest ih =>
    intro s lives
    obtain ⟨node, oc⟩ := x
    simp only [startSome, startModules, Bool.false_eq_true, if_false]
    exact ih _ _

/-- Kind: equivalence. Says: when `startSome` stops with a rest, going on from that session
and that rest without stopping gives what the whole rest of the start gives without
stopping: the slices before the events lose and add nothing. Does not say: anything about
actions a host runs between the slices. -/
theorem startSome_resume (stop : Session → Bool) (g : JS.ModGraph) :
    ∀ (scripts : List (Nat × LeanJSModules.Outcome)) (s : Session) (lives : JS.ModLives)
      (s' : Session) (r : StartRest),
      startSome stop g s lives scripts = (s', some r) →
        r.graph = g ∧
        startSome (fun _ => false) g s' r.lives r.scripts = startSome (fun _ => false) g s lives scripts := by
  intro scripts
  induction scripts with
  | nil =>
    intro s lives s' r h
    simp only [startSome] at h
    split at h
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    · simp at h
  | cons x rest ih =>
    intro s lives s' r h
    obtain ⟨node, oc⟩ := x
    simp only [startSome] at h
    split at h
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    · obtain ⟨hg, hr⟩ := ih _ _ _ _ h
      refine ⟨hg, ?_⟩
      rw [hr]
      simp only [startSome, Bool.false_eq_true, if_false]

/-- Kind: equivalence. Says: a start whose finish is `startSome` with a `stop` that never
holds is the start. -/
theorem startFinish_eq_startSome (s : Session) (mods : LeanJSModules.Loaded) :
    startFinish s mods =
      (startSome (fun _ => false) mods.graph (s.api? "script" #[.num (-1)]).1 #[] mods.scripts.toList).1 := by
  rw [startFinish_eq, startSome_never]

/-- A frame's navigation ends with document `source` (as `Page.Session.loadFrameP`): it
joins the arena, its classic scripts run in the page's realm with the current script set
(none for a frame of another origin or a sandbox without scripts), its `load` event at the
`iframe` is a task, and the window's when it was waiting for this frame. -/
def loadFrame (s : Session) (el : Nat) (source : String) (scripts : Array (Nat × String)) (xml : Bool := false)
    (responseUrl : Option String := none) : Session := Id.run do
  let (dom, root) := Hosts.Dom.attachDocument s.host.dom el source xml responseUrl
  -- Which scripts run here is asked of the frame as it is after this navigation
  -- (`Hosts.Dom.realmScripts`, `realmScripts_needs_access`, `navigatedTo_frame`): asked
  -- before, a frame that was `about:blank` or same-origin and went to another origin had
  -- that document's scripts run in the page's realm.
  let scripts := Hosts.Dom.realmScripts dom el scripts
  -- A navigable that a form opened (`Hosts.Dom.Auxiliary`) has a Window of its own, so the
  -- top-level `let`, `const` and `class` of its scripts are its own (ECMA-262 §16.1.7
  -- GlobalDeclarationInstantiation). Its scripts run in the page's realm here, so each is run
  -- as a block: a second such window that loads the same document does not redeclare them.
  -- Its `var` and function declarations still go to the realm's global object: the limit of
  -- one shared realm (https://github.com/danbri/factoidal-core/issues/1536).
  let scripts := if dom.auxiliaries.any (·.el == el) then scripts.map fun (k, src) => (k, "{" ++ src ++ "\n}") else scripts
  let mut s := s.setHost { s.host with dom }
  if let some root := root then
    -- the frame document's parsed import maps, each before the first classic script after it
    let mut scanned := root
    let parsedEnd := s.host.dom.dom.size
    for (node, src) in scripts do
      let (s', muted) := s.scriptMuted (node + root)
      s := (s'.api? "script" #[.num (Float.ofNat (node + root))]).1
      s := if muted then s.evalMuted src else s.eval src
      s := engine.checkpoint s
    s := (s.api? "script" #[.num (-1)]).1
    -- the frame's module scripts, when its scripts run in this realm: loaded and run after its
    -- classic scripts, in tree order (`serveModules`; their `load` comes when their graph is there)
    if !(Hosts.Dom.realmScripts dom el #[(0, "")]).isEmpty then
      let d := s.host.dom.ensureBases
      s := s.setHost { s.host with dom := d }
      for id in d.dom.treeOrder root do
        let n := d.dom.get id
        if DOM.Dom.isHtmlElement n "script" && LeanJSModules.isModuleType n then
          match moduleJobOf d id root with
          | some j => s := { s with dyn := { s.dyn with jobs := s.dyn.jobs.push j } }
          | none => s := engine.setLoop s ((engine.loop s).queueTask .networking 0 (some { type := "error", target := id }))
      s := s.modulesRound.1.serveModules
  s := engine.setLoop s ((engine.loop s).queueTask .networking 0 (some { type := "load", target := el }))
  if s.host.dom.loadWaits && !Hosts.Dom.framesLoading s.host.dom then
    s := s.setHost { s.host with dom := { s.host.dom with loadWaits := false } }
    s := engine.setLoop s ((engine.loop s).queueTask .domManipulation 0 (some { type := "load", target := Page.windowId }))
  return s

/-! ## What a turn did -/

def Session.commands (s : Session) : Array Hosts.Dom.Command := s.host.dom.commands
def Session.logs (s : Session) : Array String := s.host.dom.logs
def Session.changes (s : Session) : Nat := s.host.dom.changes
def Session.layouts (s : Session) : Nat := s.host.reads.layouts

end L4Factoidal.WasmVM.Hosts.LeanJS
