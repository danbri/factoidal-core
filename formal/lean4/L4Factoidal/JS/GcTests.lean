import L4Factoidal.JS.Tests
import L4Factoidal.JS.Gc

/-!
# Tests of the collector (`JS/Gc.lean`)

Each check runs a first script, then a second one in the same heap, once with a collection
between them and once without, and compares what the two runs print. The first script leaves
garbage and live objects of every kind it can reach (closures over environments, Maps, WeakMaps,
Sets, promises with pending reactions, suspended generators and async functions, bound
functions, proxies, typed arrays over buffers, getters, symbols, prototype chains); the second
reads them. Issue https://github.com/danbri/factoidal-core/issues/1599.
-/

namespace L4Factoidal.JS.GcTests
open L4Factoidal.JS

/-- What `a` then `b` print, with a collection between them when `gc` holds, and how many
objects the collection freed. -/
def twoRuns (a b : String) (gc : Bool) : List String × Nat :=
  let (o1, h) := runScript freshHeap a
  let (h, freed) := if gc then
      match Gc.collect h #[] with
      | some (h, st) => (h, st.freedObjs)
      | none => (h, 0)
    else (h, 0)
  let n := h.out.size
  let (o2, h) := runScript h b
  let tail := (h.out.extract n h.out.size).toList
  let res := fun (o : Outcome) => match o with
    | .ok => "ok" | .threw _ m => "threw " ++ m | .syntaxError m => "syntax " ++ m | .halted w => "halted " ++ w
  ([res o1] ++ tail ++ [res o2], freed)

/-- The second script prints the same with and without the collection. -/
def same (a b : String) : Bool := (twoRuns a b true).1 == (twoRuns a b false).1

/-- And the collection freed at least `k` objects. -/
def frees (a b : String) (k : Nat) : Bool := (twoRuns a b true).2 ≥ k

def garbage : String := "for (var i = 0; i < 200; i++) { var t = { a: [i, { b: i }], f: function () { return i } }; }"

#guard same (garbage ++ "; var keep = { x: 1, y: [2, 3], z: { w: 'q' } };")
  "print(JSON.stringify(keep))"
#guard frees (garbage ++ "; var keep = 1;") "print(keep)" 400
-- closures share their environment after the collection
#guard same (garbage ++ "; var mk = function () { var c = 0; return [function () { return ++c }, function () { return c }] }; var p = mk();")
  "p[0](); p[0](); print(p[1]())"
-- a Map keeps keys and values; a WeakMap keeps the entries of live keys
#guard same (garbage ++ "; var k = {}; var m = new Map([[k, 'v'], ['s', {d: 4}]]); var wm = new WeakMap(); wm.set(k, {e: 5}); (function () { var dead = {}; wm.set(dead, {f: 6}); })();")
  "print(m.get(k)); print(m.get('s').d); print(wm.get(k).e); print(wm.has(k)); var n = 0; m.forEach(function () { n++ }); print(n)"
-- a promise with a reaction that waits, and a resolve function kept in a global
#guard same (garbage ++ "; var res; var pr = new Promise(function (r) { res = r }); pr.then(function (v) { print('then ' + v.q) });")
  "res({ q: 7 }); print('after')"
-- a suspended generator, and an async function waiting at an await
#guard same (garbage ++ "; function* g() { var o = { s: 1 }; yield o.s; yield o.s + 1; } var it = g(); it.next(); var go; async function af() { var loc = { t: 9 }; await new Promise(function (r) { go = r }); print('af ' + loc.t); } af();")
  "print(it.next().value); go(); print('x')"
-- bound functions, proxies, getters, prototypes, symbols
#guard same (garbage ++ "; var bf = function (a, b) { return this.m + a + b }.bind({ m: 1 }, 2); var px = new Proxy({ v: 3 }, { get: function (t, k) { return t[k] * 2 } }); var ob = { get gg() { return 'g' } }; function C() { this.c = 1 } C.prototype.pm = function () { return 'pm' }; var ci = new C(); var sy = Symbol('s'); var so = {}; so[sy] = 'sym';")
  "print(bf(3)); print(px.v); print(ob.gg); print(ci.pm()); print(so[sy]); print(sy.toString())"
-- typed arrays over a buffer, a DataView
#guard same (garbage ++ "; var buf = new ArrayBuffer(8); var u8 = new Uint8Array(buf); u8[1] = 7; var dv = new DataView(buf); buf = null;")
  "print(u8[1]); print(dv.getUint8(1)); print(u8.buffer.byteLength)"
-- objects made after the collection reuse freed slots and do not change the old ones
#guard same (garbage ++ "; var a = [{ n: 1 }, { n: 2 }];")
  "var fresh = []; for (var i = 0; i < 300; i++) fresh.push({ i: i }); print(a[0].n + a[1].n); print(fresh[299].i); print(fresh.length)"
-- classes, private fields, a timer-like queue of closures kept in an array
#guard same (garbage ++ "; class P { #x = 3; get x() { return this.#x } } var pi = new P(); var q = []; for (var j = 0; j < 3; j++) q.push(function (k) { return function () { return k } }(j));")
  "print(pi.x); print(q.map(function (f) { return f() }).join(','))"

/-- The heap does not grow when a script that makes garbage runs again after a collection: the
second run takes its objects from the free list. -/
def reuses : Bool :=
  let (_, h) := runScript freshHeap garbage
  match Gc.collect h #[] with
  | none => false
  | some (h, _) =>
    let size := h.objs.size
    let (_, h) := runScript h garbage
    h.objs.size ≤ size

#guard reuses

end L4Factoidal.JS.GcTests
