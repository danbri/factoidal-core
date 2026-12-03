import L4Factoidal.JS.Interp

/-! Build-time tests of the JavaScript engine: each `#guard` runs a script and
checks what it printed. -/

namespace L4Factoidal.JS.Tests
open L4Factoidal.JS

def out (src : String) : List String :=
  match run src with
  | (.ok, o) => o.toList
  | (.threw _ m, o) => o.toList ++ ["Uncaught " ++ m]
  | (.syntaxError m, _) => [m]
  | (.halted w, _) => ["halted " ++ w]

-- The fuel is a scalar on wasm32 (below 2^31) and covers the largest step budget.
theorem fuel_scalar_on_wasm32 : defaultFuel < 2 ^ 31 := by decide
theorem fuel_covers_steps : (1000000000 : Nat) < defaultFuel := by decide

#guard out "print(1 + 2)" == ["3"]
#guard out "print(0.1 + 0.2, 1/3, 1e21, 1e-7, -0, 2**53 + 2)" ==
  ["0.30000000000000004 0.3333333333333333 1e+21 1e-7 0 9007199254740994"]
#guard out "print('a' + 1, 1 + '2', '3' * '4', null + 1, undefined + 1, true + true)" ==
  ["a1 12 12 1 NaN 2"]
#guard out "var x = 0; function f() { x = x + 1; } f(); f(); print(x)" == ["2"]
#guard out "function mk() { var n = 0; return function () { n++; return n; }; } var c = mk(); c(); print(c())" == ["2"]
#guard out "var o = { n: 3, f: function () { return this.n; } }; print(o.f())" == ["3"]
#guard out "print('a'); throw 1; print('b')" == ["a", "Uncaught 1"]
#guard out "try { null.x } catch (e) { print(e instanceof TypeError, e.name) }" == ["true TypeError"]
#guard out "let s = 0; for (let i = 0; i < 10; i++) { if (i == 5) continue; s += i } print(s)" == ["40"]
#guard out "var fs = []; for (let i = 0; i < 3; i++) fs.push(() => i); print(fs.map(f => f()).join())" == ["0,1,2"]
#guard out "outer: for (var i = 0; i < 3; i++) { for (var j = 0; j < 3; j++) { if (j == 1) continue outer; if (i == 2) break outer; print(i, j) } }" == ["0 0", "1 0"]
#guard out "switch (2) { case 1: print(1); case 2: print(2); case 3: print(3); break; default: print('d') }" == ["2", "3"]
#guard out "function f() { try { return 1 } finally { print('fin') } } print(f())" == ["fin", "1"]
#guard out "{ print(typeof x); let x = 1; }" == ["Uncaught ReferenceError: Cannot access 'x' before initialization"]
#guard out "const c = 1; try { c = 2 } catch (e) { print(e.name) }" == ["TypeError"]
#guard out "function P(x) { this.x = x } P.prototype.get = function () { return this.x }; print(new P(7).get(), new P(1) instanceof P)" == ["7 true"]
#guard out "var a = [3, 1, 2]; a.sort(); print(a, a.length, [1,2,3].indexOf(2))" == ["1,2,3 3 1"]
#guard out "print(JSON.stringify({a: [1, 'x', null, true], b: {c: 1.5}}))" == ["{\"a\":[1,\"x\",null,true],\"b\":{\"c\":1.5}}"]
#guard out "var o = {a: 1, b: 2}; var ks = []; for (var k in o) ks.push(k); print(ks.join('|'))" == ["a|b"]
#guard out "print(String(-1/0), Number('0x10'), parseInt('42px'), (255).toString(16), 7 % -3, -7 % 3)" ==
  ["-Infinity 16 42 ff 1 -1"]
#guard out "print(1 << 31, -1 >>> 0, ~5, 5 & 3, 5 | 3, 5 ^ 3)" == ["-2147483648 4294967295 -6 1 7 6"]
#guard out "var o = { get v() { return 4 }, set v(x) { print('set', x) } }; o.v = 9; print(o.v)" == ["set 9", "4"]
#guard out "print(typeof undeclared, typeof null, typeof function(){}, typeof {})" == ["undefined object function object"]
#guard out "var [a, , b = 5, ...r] = [1, 2, undefined, 4, 5]; var {x, y: {z} = {z: 9}, ...o} = {x: 1, p: 2, q: 3}; print(a, b, r.join(), x, z, Object.keys(o).join())" ==
  ["1 5 4,5 1 9 p,q"]
#guard out "function f(a, b = a + 1, ...c) { return [a, b, c.length]; } print(f(1).join(), f(1, 2, 3, 4).join(), f.length)" == ["1,2,0 1,2,2 1"]
#guard out "var s = 0; for (const v of [1, 2, 3]) s += v; for (const ch of 'ab') s += ch; print(s)" == ["6ab"]
#guard out "print(Math.max(...[1, 5, 3]), [...'hi', ...[1]].join('-'), `a${1 + 1}b${'c'}`)" == ["5 h-i-1 a2bc"]
#guard out "class A { constructor(x) { this.x = x } get dbl() { return this.x * 2 } static mk() { return new A(3) } } class B extends A { constructor() { super(4); this.y = 1 } sum() { return this.x + this.y + super.constructor.name.length } } print(A.mk().dbl, new B().sum(), new B() instanceof A)" == ["6 6 true"]
#guard out "class C { n = 2; m() { return this.n } } print(new C().m(), typeof C, (() => { try { C() } catch (e) { return e.name } })())" == ["2 function TypeError"]
#guard out "var s = Symbol('k'); var o = {[s]: 1, a: 2}; print(typeof s, String(s), o[s], Object.keys(o).length, s.description)" == ["symbol Symbol(k) 1 1 k"]
#guard out "var it = { [Symbol.iterator]() { var i = 0; return { next: () => ({ value: i, done: i++ >= 2 }), return() { print('closed'); return {} } }; } }; for (var v of it) { print(v); break; }" == ["0", "closed"]
#guard out "print(eval('var q = 1; q + 1'), typeof q, new Function('a', 'b', 'return a * b')(3, 4))" == ["2 number 12"]
#guard out "[a, b] = [1, 2]; ({c: d} = {c: 3}); print(a, b, d)" == ["1 2 3"]
#guard out "function* g() { var x = yield 1; print('got', x); try { yield 2 } finally { print('fin') } } var it = g(); print(it.next().value); print(it.next('a').value); print(JSON.stringify(it.return(7)))" ==
  ["1", "got a", "2", "fin", "{\"value\":7,\"done\":true}"]
#guard out "function* r(n) { for (let i = 0; i < n; i++) yield i; } print([...r(4)].join(), Array.from(r(2)).length)" == ["0,1,2,3 2"]
#guard out "function* a() { yield 1; yield* [2, 3]; return 4 } var s = []; for (var v of a()) s.push(v); print(s.join())" == ["1,2,3"]
#guard out "label: for (var i = 0; i < 3; i++) { if (i == 1) continue label; } try { eval('break;') } catch (e) { print(e.name) }" == ["SyntaxError"]
#guard out "print(2n ** 64n, -7n / 2n, -7n % 2n, typeof 1n, 1n == 1, 2n > 1, 5n & -2n, BigInt('0x10'), (255n).toString(16))" ==
  ["18446744073709551616 -3 -1 bigint true true 4 16 ff"]
#guard out "try { 1n + 1 } catch (e) { print(e.name) }" == ["TypeError"]
#guard out "var o = { a: 1, f: function () { return this === o } }; with (o) { a = 2; print(a, f()) } print(o.a)" == ["2 true", "2"]
#guard out "var log = []; Promise.resolve(1).then(v => log.push('a' + v)); log.push('sync'); async function f(x) { var y = await x; log.push('b' + y); return y + 1 } f(Promise.resolve(2)).then(v => { log.push('c' + v); print(log.join()) })" ==
  ["sync,a1,b2,c3"]
#guard out "async function g() { try { await Promise.reject(new TypeError('no')) } catch (e) { return e.message } } g().then(print); new Promise((res, rej) => rej(5)).catch(e => print('caught', e)).finally(() => print('fin'))" ==
  ["caught 5", "no", "fin"]
#guard out "Promise.all([1, Promise.resolve(2), 3]).then(v => print(v.join()))" == ["1,2,3"]
#guard out "class A { #n = 1; static #k = 5; static { this.s = A.#k } inc() { return ++this.#n } has(o) { return #n in o } } var a = new A(); a.inc(); print(a.inc(), A.s, a.has(a), Object.keys(a).length)" ==
  ["3 5 true 0"]
#guard out "async function* g() { var x = await Promise.resolve(1); yield x; yield x + 1 } var it = g(); it.next().then(r => { print(r.value, r.done); return it.next() }).then(r => print(r.value)).then(() => it.next()).then(r => print(r.done))" ==
  ["1 false", "2", "true"]
#guard out "var m = new Map([[1, 'a'], [NaN, 'b']]); m.set(-0, 'z'); var s = new Set([1, 2, 2, 3]); s.delete(2); print(m.get(NaN), m.get(0), m.size, [...s].join(), [...m.keys()].length, Reflect.ownKeys({a: 1, [Symbol.iterator]: 2}).length)" ==
  ["b z 3 1,3 3 2"]
#guard out "print([1, [2, [3, [4]]]].flat(2).length, 'abc'.padStart(5, '-'), 'a-b-c'.replaceAll('-', '+'), [5, 6].at(-1), Math.hypot(3, 4), Math.clz32(1))" ==
  ["4 --abc a+b+c 6 5 31"]
#guard out "1 +" == ["SyntaxError: unexpected end of input at end of input (offset 3)"]

/-- A script with a budget of `steps`: built-ins take steps for the size they walk
(`charge`, `sizeCost`), so a loop of `charCodeAt` over a long string stops at the budget
instead of running for minutes (WPT wasm/jsapi/js-string/constants.any.js did). -/
def outWith (steps : Nat) (src : String) : List String :=
  match runScript { freshHeap with steps := steps.toUInt64 } src with
  | (.ok, h) => h.out.toList
  | (.threw _ m, h) => h.out.toList ++ ["Uncaught " ++ m]
  | (.syntaxError m, _) => [m]
  | (.halted w, _) => ["halted " ++ w]

-- a String method that walks its receiver takes steps for it: here a non-ASCII string,
-- compared with the cached string at each call (`cachedReceiverCost`), so the loop stops at
-- the budget
#guard outWith 200000 "var s = '\u00e9'.repeat(100000), t = 0; for (var i = 0; i < s.length; i++) t += s.charCodeAt(i); print(t)" ==
  ["halted step budget exhausted"]
#guard outWith 2000000 "var s = 'ab'.repeat(1000), t = 0; for (var i = 0; i < s.length; i++) t += s.charCodeAt(i); print(t)" == ["195000"]
#guard outWith 2000000 "try { 'x'.repeat(2 ** 30) } catch (e) { print(e.name) }" == ["RangeError"]
-- a dense array within `maxDenseArray` takes steps for its size; past the limit it is a RangeError
#guard outWith 100000 "var a = new Array(30000000)" == ["halted step budget exhausted"]
#guard outWith 100000 "var a = [1]; a.length = 30000000" == ["halted step budget exhausted"]
#guard outWith 1000000 "try { new Array(4000000000) } catch (e) { print(e.name) }" == ["RangeError"]
/-! The String methods that index an ASCII string do not walk it (`indexesReceiver`): a
loop of 100 000 `charCodeAt`, `at` and one-unit `slice` calls on a 100 000-character string
ends well within a page's budget (5 M steps). -/
#guard outWith 5000000 "var s = '0'.repeat(100000), t = 0; for (var i = 0; i < s.length; i++) t += s.charCodeAt(i); print(t)" ==
  ["4800000"]
#guard outWith 5000000 "var s = 'ab'.repeat(50000), t = 0; for (var i = 0; i < s.length; i++) t += s.at(i) === s.slice(i, i + 1) ? 1 : 0; print(t)" ==
  ["100000"]
/-! A typed array's `length` reads its record (`indexesReceiver`): a loop of 200 000 elements
bounded by `a.length` ends within a page's budget (with a step for each 4,096 elements at each
`a.length`, it took 9.8 M). A copy to the same element type is the source's bytes
(§23.2.5.1.2 step 10); to another type it converts each element. -/
#guard outWith 5000000 "var a = new Float32Array(200000), t = 0; for (var i = 0; i < a.length; i++) { a[i] = i % 3; t += a[i] } print(t, new Float32Array(a)[199999], a.byteLength)" ==
  ["199999 1 800000"]
#guard out "var f = new Float32Array([1.5, -0.25, 3e38]), g = new Float32Array(f); f[0] = 7; print(g.join(), new Int8Array(new Float32Array([1.7, -1.7, 300])).join(), new Float16Array([1.5, -2, 65504]).join())" ==
  ["1.5,-0.25,3.0000000054977558e+38 1,-1,44 1.5,-2,65504"]

/-! Strings are UTF-16 code units (§6.1.4; `JS/Str.lean`). -/
#guard out "var s = 'a\\u{1F600}b'; print(s.length, s.charCodeAt(1), s.charCodeAt(2), s.codePointAt(1), [...s].length)" ==
  ["4 55357 56832 128512 3"]
#guard out "print('\\uD800'.length, '\\uD800'.charCodeAt(0), String.fromCharCode(0xD83D, 0xDE00) === '\\u{1F600}')" ==
  ["1 55296 true"]
#guard out "var s = '\\u{1F600}'; print(s.slice(0, 1) + s.slice(1) === s, JSON.stringify('\\uD800'), '\\uD800'.isWellFormed())" ==
  ["true \"\\ud800\" false"]

/-! Typed arrays, ArrayBuffer, SharedArrayBuffer, Atomics. -/
#guard out "var TA = Object.getPrototypeOf(Int8Array); print(TA.name, Int16Array.of(1, 2).join(), new Uint8Array([1, 2, 3, 4, 5]).copyWithin(0, 3).join())" ==
  ["TypedArray 1,2 4,5,3,4,5"]
#guard out "var b = new ArrayBuffer(4, { maxByteLength: 8 }); b.resize(8); var c = b.transfer(); print(b.byteLength, b.detached, c.byteLength)" ==
  ["0 true 8"]
#guard out "var a = new Int32Array(new SharedArrayBuffer(8)); Atomics.store(a, 0, 5); print(Atomics.add(a, 0, 2), Atomics.load(a, 0), new BigInt64Array([-1n])[0])" ==
  ["5 7 -1"]

#guard out "var d = new Date(Date.UTC(2026, 10, 9, 3, 4, 5)); print(d.toISOString(), d.getMonth(), d.getDay(), Date.parse(d.toString()) === d.getTime())" ==
  ["2026-11-09T03:04:05.000Z 10 1 true"]


/-! ## Resolved names (`JS/Resolve.lean`): the shapes a slot hint must get right.
Each is a program whose meaning depends on which binding a name means: shadowing, closures in
loops, the temporal dead zone, a function expression's own name, parameters and `var`s of
the same name, class scopes; with `eval` and `with`, the script stays unresolved. -/

#guard out "var x = 1; function f(x) { { let x = 2; print(x) } print(x) } f(3); print(x)" == ["2", "3", "1"]
#guard out "function f() { var r = []; for (let i = 0; i < 3; i++) r.push(() => i); return r.map(g => g()) } print(f())" == ["0,1,2"]
#guard out "function f() { var r = []; for (var i = 0; i < 3; i++) r.push(() => i); return r.map(g => g()) } print(f())" == ["3,3,3"]
#guard out "function f() { try { x; let x = 1 } catch (e) { print(e.name) } } f()" == ["ReferenceError"]
#guard out "function f() { const c = 1; try { c = 2 } catch (e) { print(e.name) } print(c) } f()" == ["TypeError", "1"]
#guard out "var f = function g(n) { return n ? g(n - 1) + 1 : 0 }; print(f(3)); print(typeof g)" == ["3", "undefined"]
#guard out "function f(a, a2) { var a; print(a); a = 5; print(a); return arguments.length } print(f(1, 2, 3))" == ["1", "5", "3"]
#guard out "function f(a, b = a + 1) { var c = b + 1; return [a, b, c].join() } print(f(1))" == ["1,2,3"]
#guard out "class C { static n = 1; m() { return C.n + 1 } } print(new C().m()); print(typeof C)" == ["2", "function"]
#guard out "function f() { var x = 'local'; return (function () { return x + typeof y })(); var y } print(f())" == ["localundefined"]
#guard out "function f() { eval('var z = 7'); return z } print(f())" == ["7"]
#guard out "var o = { p: 1 }; with (o) { var q = p + 1 } print(q)" == ["2"]
#guard out "function f() { let x = 1; { let y = x + 1; { let z = y + 1; return () => x + y + z } } } print(f()())" == ["6"]
#guard out "function f(n) { let s = 0; for (let i = 0; i < n; i++) { let j = i * 2; s += j } return s } print(f(4))" == ["12"]
#guard out "var s = ''; for (var k in { a: 1, b: 2 }) { let v = k + '!'; s += v } print(s)" == ["a!b!"]
#guard out "var s = 0; for (const v of [1, 2, 3]) { s += v } print(s)" == ["6"]
#guard out "function f() { switch (1) { case 1: let a = 'x'; return a } } print(f())" == ["x"]
#guard out "function f() { try { throw 1 } catch (e) { let g = e + 1; return g } } print(f())" == ["2"]
#guard out "function* g() { let i = 0; while (i < 3) yield i++ } print([...g()].join())" == ["0,1,2"]
#guard out "async function f() { let v = await 1; return v + 1 } f().then(x => print(x))" == ["2"]
-- an environment reused after a call: the second call must not see the first call's slots
#guard out "function f(n) { var v; if (n) v = n; return v } print(f(1), f(0))" == ["1 undefined"]
#guard out "function f(n) { let u; if (n > 0) { let w = n; u = w } return u } print(f(1), f(0))" == ["1 undefined"]

/-! `PropMap` against its association-list reading. -/
def propMapSeq : List (Bool × String × Nat) :=
  (List.range 40).flatMap fun i =>
    [(true, s!"k{i % 12}", i), (true, s!"j{i}", i)] ++ (if i % 5 == 0 then [(false, s!"k{i % 12}", 0)] else [])

/-- Apply a sequence of inserts and erases to a `PropMap` and to an association list. -/
def propMapRun (seq : List (Bool × String × Nat)) : PropMap Nat × List (String × Nat) :=
  seq.foldl (fun (m, l) (ins, k, v) =>
    if ins then (m.insert k v, (k, v) :: l.filter (·.1 != k))
    else (m.erase k, l.filter (·.1 != k))) ({}, [])

/-- The map answers as the association list does, for every key that occurs. -/
def propMapAgrees (seq : List (Bool × String × Nat)) : Bool :=
  let (m, l) := propMapRun seq
  (seq.map (·.2.1)).all fun k => m.get? k == (l.find? (·.1 == k)).map (·.2) && m.contains k == (l.any (·.1 == k))

#guard propMapAgrees propMapSeq
#guard (propMapRun propMapSeq).1.size == (propMapRun propMapSeq).2.length


/-! ## `await` and `yield` in conditions, loop tests and expressions -/

-- A block of its own with a `const` before the `await` (the resolver makes it `.blockF`).
#guard out "async function f() { if (1) { const t = 1; let p = await Promise.resolve(9); return p + t } } f().then(print)" == ["10"]
#guard out "async function f(x){ let t = 0; while (await x(t)) t++; return t } f(i => Promise.resolve(i < 3)).then(print)" == ["3"]
#guard out "async function f(){ let n = 0, i = 0; do { n += i; i++ } while (await Promise.resolve(i < 4)); return n } f().then(print)" == ["6"]
#guard out "async function f(){ let s = 0; for (let i = 0; await Promise.resolve(i < 3); i = await Promise.resolve(i + 1)) { if (i == 1) continue; s += i } return s } f().then(print)" == ["2"]
#guard out "async function f(){ let s = ''; for (const v of await Promise.resolve([1, 2])) s += v; return s } f().then(print)" == ["12"]
#guard out "async function f(a){ return a ? await Promise.resolve(1) : 2 } f(true).then(print); f(false).then(print)" == ["2", "1"]
#guard out "async function f(a){ return a && await Promise.resolve(5) } f(true).then(print); f(0).then(print)" == ["0", "5"]
#guard out "var s = ''; function g(){ s += 'g'; return 1 } async function f(){ return [g(), await (s += 'h', 2)] } f().then(v => print(s))" == ["gh"]
#guard out "async function f(){ const x = await Promise.resolve(2) ?? 9; return x } f().then(print)" == ["2"]
#guard out "function* g(){ const r = yield 1; if (r) { yield 2 } else { yield 3 } } var it = g(); it.next(); print(it.next(false).value)" == ["3"]
#guard out "async function f(){ if (await Promise.resolve(true)) { return (await Promise.resolve(1)) + 1 } } f().then(print)" == ["2"]


/-! ## The register machine (`JS/Compile.lean`, `vmLoop`) -/
#guard out "function f(a, b) { return a + b * 2 } print(f(1, 2), f('x', 3))" == ["5 x6"]
#guard out "function f(n) { if (n < 2) return n; return f(n - 1) + f(n - 2) } print(f(15))" == ["610"]
#guard out "function f(n) { var s = 0; for (let i = 0; i < n; i++) { if (i == 2) continue; if (i > 4) break; s += i } return s } print(f(10))" == ["8"]
#guard out "function f() { let x = 1; { let y = x + 1; x = y * 2 } return x } print(f())" == ["4"]
#guard out "function f() { try { return g() } catch (e) { return e.name } function g() { return z; let z = 1 } } print(f())" == ["ReferenceError"]
#guard out "function g() { return z; let z = 1 } try { g() } catch (e) { print(e.name) }" == ["ReferenceError"]
#guard out "function g() { 'use strict'; return this } print(g() === undefined)" == ["true"]
#guard out "function g() { return this } print(g() === globalThis, typeof g.call(5))" == ["true object"]
#guard out "var o = { x: 1, inc(d) { this.x += d; return this.x } }; print(o.inc(2), o.inc(0.5))" == ["3 3.5"]
#guard out "function deep(n) { return n == 0 ? 0 : 1 + deep(n - 1) } print(deep(5000))" == ["5000"]
#guard out "function f(n) { return n == 0 ? 0 : 1 + g(n) } function g(n) { return [n].map(x => f(x - 1))[0] } print(f(100))" == ["100"]
#guard out "function t() { throw 7 } function u() { t() } try { u() } catch (e) { print(e) } function v() { return 1 } print(v())" == ["7", "1"]
#guard out "var o = { get v() { return k(2) } }; function k(x) { return x * 3 } function r() { return o.v + 1 } print(r())" == ["7"]
#guard out "function f() { var a = [1, 2]; a[5] = 3; a.length = 7; return a.length + (a[5] | 0) } print(f())" == ["10"]
#guard out "function f(x) { var y = x; y++; var z = y--; return [x, y, z].join() } print(f(1n)); print(f('2'))" == ["1,1,2", "2,2,3"]
#guard out "function f(o) { return o.a?.b } try { print(f({})) } catch (e) { print('err') }" == ["undefined"]
#guard out "function f() { return typeof undeclared + typeof f } print(f())" == ["undefinedfunction"]
#guard out "let top = 2; function f() { top = top * 2; return top } f(); print(f())" == ["8"]
#guard out "var v = 5; for (var i = 0; i < 3; i++) { v += i } print(v, i)" == ["8 3"]
#guard out "var s = 0; for (let i = 0; i < 3; i++) { for (let j = 0; j < 2; j++) { s += i * j } } print(s)" == ["3"]
#guard out "function g(x) { return x } var t = g; for (var i = 0; i < 2; i++) t = g(g); print(t === g)" == ["true"]
#guard out "function C(x) { this.x = x } C.prototype.m = function () { return this.x * 2 }; print(new C(4).m(), new C(1) instanceof C)" == ["8 true"]
#guard out "class B { constructor(x) { this.x = x } m() { return this.x + 1 } } print(new B(1).m())" == ["2"]
#guard out "class D { v = 3; constructor() { this.w = this.v * 2 } } print(new D().w)" == ["6"]

end L4Factoidal.JS.Tests
