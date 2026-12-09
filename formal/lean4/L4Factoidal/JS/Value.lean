import Std.Data.HashMap
import Std.Data.HashSet
import L4Factoidal.JS.UndoLog
import L4Factoidal.JS.Syntax
import L4Factoidal.JS.Number
import L4Factoidal.JS.Regex
import L4Factoidal.JS.Str
import L4Factoidal.JS.PropMap
import L4Factoidal.WHATWG.Streams

/-!
# L4Factoidal.JS.Value — values, objects, environments, the heap (§6, §9, §10)

- `Value` is the ECMAScript language type (§6.1) without Symbol and BigInt.
  An object is a number: its index in the heap's object arena.
- `Obj` is an ordinary object (§10.1): own properties in a hash map plus their
  insertion order (OrdinaryOwnPropertyKeys, §10.1.11, gives integer keys first;
  `ownKeys` does that), a prototype, `[[Extensible]]`, and what kind of exotic or
  built-in object it is (`Kind`). An Array (§10.4.2) keeps its elements in an
  `Array Value`; `length` is the element count.
- `Env` is a declarative Environment Record (§9.1.1.1): bindings with their
  mutability and initialisation state (the temporal dead zone). Closures hold the
  number of their environment, so a write through a closure is seen by every
  other closure of the same environment (the case that failed in the VerifiedJS
  Core semantics, https://github.com/danbri/factoidal/issues/1252).
- The heap is an arena with no collector yet. The design record gives the plan
  (mark and compact between tasks of the event loop).
-/

namespace L4Factoidal.JS

variable {H : Type}

/-- A property: data (value, writable, enumerable, configurable) or accessor. -/
inductive PropV where
  | data (v : Value) (w e c : Bool)
  | acc (get set : Value) (e c : Bool)
  deriving Inhabited

def PropV.enumerable : PropV → Bool
  | .data _ _ e _ => e
  | .acc _ _ e _ => e

def PropV.configurable : PropV → Bool
  | .data _ _ _ c => c
  | .acc _ _ _ c => c

/-- The built-ins added on 2026-11-09 (`Native.x`). -/
inductive NativeX where
  /-- ArrayBuffer (§25.1.6) accessors: 0 `byteLength`, 1 `maxByteLength`, 2 `resizable`,
  3 `detached`; `resize`; `transfer` and `transferToFixedLength`. -/
  | bufferGetter (which : Nat) | bufferResize | bufferTransfer (fixed : Bool)
  /-- SharedArrayBuffer (§25.2): the constructor, 0 `byteLength`, 1 `maxByteLength`,
  2 `growable`; `grow`; `slice`. -/
  | sharedCtor | sharedGetter (which : Nat) | sharedGrow | sharedSlice
  /-- %TypedArray% (§23.2.1): the constructor (which throws), `from`, `of`, the accessors
  (0 `buffer`, 1 `byteLength`, 2 `byteOffset`, 3 `length`, 4 `@@toStringTag`) and the
  methods that answer a typed array or work on its bytes (`typedMethods`). -/
  | typedArrayCtor | typedFrom | typedOf | typedGetter (which : Nat) | typedMethod (which : Nat)
  /-- A %TypedArray%.prototype method with Array.prototype's steps (`typedGenericNames`). -/
  | typedGeneric (which : Nat)
  /-- Atomics (§25.4) on integer typed arrays, without waiting (`atomicsOps`). -/
  | atomics (op : Nat)
  /-- `String.prototype.isWellFormed` and `toWellFormed` (§22.1.3.10, §22.1.3.32). -/
  | stringIsWellFormed | stringToWellFormed
  /-- Date.prototype methods (§21.4.4, `dateMethodNames`), `Date.UTC`, `Date.parse`. -/
  | dateMethod (k : Nat) | dateUTC | dateParse
  /-- Iterator (§27.1.3): the constructor, `Iterator.from`, the lazy methods that make an
  iterator helper (0 `map`, 1 `filter`, 2 `take`, 3 `drop`, 4 `flatMap`), the eager ones
  (0 `reduce`, 1 `toArray`, 2 `forEach`, 3 `some`, 4 `every`, 5 `find`), and `next` and
  `return` of a helper (and of the wrapper of `Iterator.from`). -/
  | iteratorCtor | iteratorFrom | iterLazy (k : Nat) | iterEager (k : Nat) | helperNext | helperReturn
  /-- `Iterator.concat` (§27.1.3.2.2): a helper of kind 6. -/
  | iteratorConcat
  /-- Explicit resource management: SuppressedError; DisposableStack, its methods (0 dispose,
  1 use, 2 adopt, 3 defer, 4 move) and its `disposed` getter; %IteratorPrototype%[@@dispose];
  the closure `adopt` keeps (bound to the value and the callback). -/
  | suppressedErrorCtor | disposableStackCtor | disposableStackMethod (k : Nat) | disposableStackDisposed
  | iteratorDispose | adoptClosure
  /-- `Error.isError` (§20.5.2.1), `Promise.try` (§27.2.4.8), `RegExp.escape` (§22.2.5.1). -/
  | errorIsError | promiseTry | regexpEscape
  /-- `RegExp.prototype.compile` (Annex B.2.4.1). -/
  | regexpCompile
  /-- `Promise.allKeyed` (`settled` false) and `Promise.allSettledKeyed` (proposal-await-dictionary). -/
  | promiseKeyed (settled : Bool)
  /-- The HTML methods of String.prototype (Annex B.2.2.2 to B.2.2.14), by their place in
  `htmlMethods`. -/
  | stringHtml (k : Nat)
  /-- DataView.prototype's `buffer` (0), `byteLength` (1), `byteOffset` (2) accessors (§25.3.4). -/
  | dataViewGetter (which : Nat)
  /-- A method of Map.prototype (kind 0), Set.prototype (1), WeakMap.prototype (2) or
  WeakSet.prototype (3): the receiver must be a collection of that kind (§24: RequireInternalSlot
  [[MapData]], [[SetData]], [[WeakMapData]], [[WeakSetData]]); `op` indexes `collOps`. -/
  | collMethod (kind op : Nat)
  /-- AsyncDisposableStack (explicit resource management): the constructor, the `disposed`
  getter, the methods (0 disposeAsync, 1 use, 2 adopt, 3 defer, 4 move), a step of
  DisposeResources after an Await (`rejected`: the awaited promise was rejected), and the
  closure that calls a resource's synchronous @@dispose and gives undefined. -/
  | asyncDisposableStackCtor | asyncDsDisposed | asyncDsMethod (k : Nat) | asyncDsStep (rejected : Bool)
  | asyncDsSyncWrap
  /-- Function.prototype[@@hasInstance] (§20.2.3.6): OrdinaryHasInstance(this, V). -/
  | fnHasInstance
  /-- Uint8Array base64 and hex (§23.3.2): 0 fromBase64, 1 fromHex, 2 toBase64, 3 toHex,
  4 setFromBase64, 5 setFromHex. -/
  | u8Base64 (k : Nat)
  /-- The Promise constructor's steps on `this` (the object of a subclass constructor). -/
  | promiseInitOn
  /-- Array.prototype.toLocaleString (`typed` false) and %TypedArray%.prototype.toLocaleString. -/
  | arrayToLocaleString (typed : Bool)
  /-- RegExp.prototype's `[Symbol.match]` (0), `[Symbol.replace]` (1), `[Symbol.search]` (2) and
  `[Symbol.split]` (3), `[Symbol.matchAll]` (4) (§22.2.6.8, .11, .12, .14, .9). -/
  | regexpSym (k : Nat)
  /-- `get [Symbol.species]` of Array, Promise, RegExp, Map, Set, ArrayBuffer and %TypedArray%
  (§23.1.2.5 and the others): the `this` value. -/
  | speciesGetter
  /-- `Array.fromAsync` (ES2026 §23.1.2.2) and the steps of its loop, each a bound native
  function that a promise reaction calls (`fromAsyncStep`: 0 an iterator result, 1 a mapped
  value of the iterator loop, 2 a value of the array-like loop, 3 a mapped value of it,
  4 a rejection that closes the iterator, 5 a rejection, 6 ask the iterator for the next
  value, 7 read the array-like's next index). -/
  | arrayFromAsync | fromAsyncStep (k : Nat)
  /-- The Temporal proposal's decisions (`Temporal.Iso`, `Temporal.Parse`) for the prelude's
  Temporal classes: `n.temporal(op, ...)` (ops listed at the native's case in JS/Interp.lean). -/
  | temporal
  /-- ECMA-402's language tags and `Intl.Locale` (`Intl.Tag`) for the prelude's `Intl`:
  `n.intl(op, ...)` (ops listed at `Intl.Tag.op`). -/
  | intl
  /-- `Iterator.zip` (false) and `Iterator.zipKeyed` (true): a helper of kind 7. -/
  | iteratorZip (keyed : Bool)
  /-- `Promise.race` (0) and `Promise.allSettled` (1) (§27.2.4.5, §27.2.4.2), and the
  function that records one settled element of `allSettled` (0 fulfilled, 1 rejected). -/
  | promiseCombinator (k : Nat) | promiseSettleElement (rejected : Nat)
  /-- `Number.prototype.toExponential` and `toPrecision` (§21.1.3.2, §21.1.3.5). -/
  | numberToExponential | numberToPrecision
  /-- The Set methods of ES2025 (§24.2.4: 0 `union`, 1 `intersection`, 2 `difference`,
  3 `symmetricDifference`, 4 `isSubsetOf`, 5 `isSupersetOf`, 6 `isDisjointFrom`), and
  `Proxy.revocable` with its revoke function (§28.2.2.1). -/
  | setMethod (k : Nat) | proxyRevocable | proxyRevoke
  /-- Array.prototype methods (§23.1.3): 0 `copyWithin`, 1 `reduceRight`, 2 `toReversed`,
  3 `toSorted`, 4 `toSpliced`, 5 `with`. -/
  | arrayMethod (k : Nat)
  /-- `Object.hasOwn` (§20.1.2.13), `Object.groupBy` and `Map.groupBy` (§20.1.2.12,
  §24.1.2.1; `true` for Map), `String.prototype.localeCompare` (§22.1.3.12, code unit order:
  there is no Intl here). -/
  | objectHasOwn | groupBy (map : Bool) | stringLocaleCompare
  /-- `String.prototype.normalize` (§22.1.3.15): NFC, NFD, NFKC or NFKD (`Unicode.Normalization`). -/
  | stringNormalize
  /-- AggregateError (§20.5.7), `Promise.any` (§27.2.4.3) and the function that records one
  rejected element of it. -/
  | aggregateErrorCtor | promiseAny | promiseAnyReject
  /-- StructuredSerializeWithTransfer and StructuredDeserialize (HTML §2.7, `JS.Clone`): a
  host's `n.serialize(value, transfer)` (an ArrayBuffer of bytes) and `n.deserialize(buffer)`,
  for messages between the realms of a page and its dedicated workers. -/
  | cloneSerialize | cloneDeserialize
  /-- `n.runScript(source)`: run a classic script in the realm's global scope (the steps of
  `runScriptM`), for `importScripts` (HTML §10.3.4.2 "import scripts into worker global
  scope"); its exceptions reach the caller. -/
  | classicScript
  /-- `n.runFetched(key)`: run, as `classicScript` does, a classic script whose source the host
  holds and never gives the realm (`HostAns.script`): an element's request for a script of
  another origin, or a worker's imported script. Its exceptions reach the caller, unless the
  host says its errors are muted: then any exception ends the script and the answer is 1
  (HTML "muted errors": the page learns only that it threw); else 0. -/
  | classicScriptHost
  /-- `get Error.prototype.stack` (`false`) and `set Error.prototype.stack` (`true`): the
  accessor of the Error Stack Accessor proposal (test262 feature `error-stack-accessor`). -/
  | errorStack (setter : Bool)
  /-- `for await` (§14.7.5.6, §14.7.5.7), called only by the statements the parser makes for
  it (`forAwaitFn`): 0 GetIterator with the async hint (§7.4.3), 1 `Call(method, iterator)`,
  2 the check that an iterator result is an Object. %AsyncFromSyncIteratorPrototype%
  (§27.1.6.2): 0 `next`, 1 `return`, 2 `throw`; the reactions of
  AsyncFromSyncIteratorContinuation (§27.1.6.4): 3 and 4 make the result object (not done,
  done), 5 closes the sync iterator when its value was a rejected promise. -/
  | forAwait (k : Nat) | asyncFromSync (k : Nat)
  /-- `using` and `await using` declarations (explicit resource management), called only by
  the statements the parser makes for them (`usingFn`, whose first argument is the operation;
  the `k` of the constructor is not used): 0 AddDisposableResource (the list,
  the value, whether `await using`), 1 DisposeResources with the completion of the block
  (the list, whether it threw, the thrown value), 2 the same with the async-dispose hint: a
  promise, or undefined when nothing is to be awaited. -/
  | usingOp (k : Nat)
  /-- The resolving functions that NewPromiseResolveThenableJob makes for a promise that was
  resolved with a thenable (§27.2.2.2, §27.2.1.3): bound to the promise and to the pair's own
  [[AlreadyResolved]] record. `reject`: the reject function. -/
  | promiseThenableFn (reject : Bool)
  /-- What `import(specifier)` calls in a script (§13.3.10 ImportCall, `dynImportName`): a
  promise, rejected with what ToString of the specifier throws, or with a TypeError: no host
  loads a module graph for a script yet. -/
  | dynImport
  /-- A host's `n.setNamedGetter(f)`: `f` becomes the global object's internal slot for the
  host's named properties (`namedGetterKey`, `namedGlobal`). A String key cannot name that
  slot (`strKey`), so the page host sets it through this built-in. -/
  | namedGetterSet
  /-- A host's `n.hostDefined()` and `n.setHostDefined(v)`: the value that the next promise job
  carries (`ColdHeap.hostDefined`; ECMA-262 §9.5.2 HostMakeJobCallback, [[HostDefined]]). -/
  | hostDefinedGet
  | hostDefinedSet
  /-- The URL Pattern Standard for the page object `URLPattern` (`WHATWG/URLPattern.lean`),
  a host's `n.urlPattern(op, ...)`: op 0 `(input, baseURL, ignoreCase)` compiles a pattern
  and answers its record (the eight pattern strings, `hasRegExpGroups`, and hidden: each
  component's compiled regular expression and group names), or throws the TypeError; op 1
  `(record, input, baseURL)` is `exec`: the match result or null. -/
  | urlPattern
  /-- CreateDynamicFunction (§20.2.1.1.1) for %GeneratorFunction% (1), %AsyncFunction% (2) and
  %AsyncGeneratorFunction% (3); `Function` itself is `Native.functionCtor`. -/
  | dynFunction (kind : Nat)
  /-- `Object.prototype.__proto__` (Annex B.2.2.1): the getter (false) and the setter (true). -/
  | protoAccessor (set : Bool)
  /-- `Promise.withResolvers` (§27.2.4.8), and the executor NewPromiseCapability passes to the
  constructor (§27.2.1.5 GetCapabilitiesExecutor), bound to the record it fills. -/
  | promiseWithResolvers | capabilityExecutor
  /-- The Streams Standard's decisions (`WHATWG.Streams`), for the page's stream classes: a
  host's `n.streams(op, ...)`. 0 a new queue-with-sizes; 1 `(q, value, size)`
  EnqueueValueWithSize (RangeError for a size that is not a finite, non-negative number);
  2 `(q)` DequeueValue; 3 PeekQueueValue; 4 ResetQueue; 5 the total size; 6 the count;
  7 `(h)` the high water mark check of ExtractHighWaterMark (RangeError); 8 `(queueTotal,
  byteLength, bytesFilled, elementSize, minimumFill)` the fill plan of a BYOB read: the bytes
  to copy, as `-(bytes) - 1` when the read is then ready. -/
  | streams
  /-- `Symbol.for` and `Symbol.keyFor` (§20.4.2.2, §20.4.2.6: the GlobalSymbolRegistry, a
  hidden object of the realm); `String.raw` (§22.1.2.4). -/
  | symbolFor | symbolKeyFor | stringRaw
  /-- WeakRef (§26.1): the constructor and `deref`. FinalizationRegistry (§26.2): the
  constructor, `register` (0) and `unregister` (1). The heap has no collector, so a target is
  never collected and a cleanup callback is never called: what ECMA-262 allows of an
  implementation that keeps every object alive. -/
  | weakRefCtor | weakRefDeref | finRegCtor | finRegMethod (k : Nat)
  /-- `getOrInsert` and `getOrInsertComputed` of Map and WeakMap (the upsert proposal). -/
  | mapUpsert (computed weak : Bool)
  /-- A test host's `$262.createRealm()` (Test262 `INTERPRETING.md`): the `$262` object of the
  next realm the host made in advance (`ColdHeap.spareRealms`), or a TypeError when none is
  left; and `$262.gc()`, which does nothing (the heap has no collector). Only a host that puts
  them on its own objects gives them to scripts; a page never has them. -/
  | realmTake | gcNoop
  deriving BEq, Repr, Inhabited

/-- The built-in functions (§19 to §28 for the subset). -/
inductive Native where
  | print | isNaN | isFinite | parseInt | parseFloat
  | objectCtor | objectKeys | objectGetPrototypeOf | objectCreate | objectDefineProperty
  | objectGetOwnPropertyNames | objectIs | objectFreeze | objectIsFrozen | objectSetPrototypeOf
  | objectGetOwnPropertyDescriptor | objectPreventExtensions | objectIsExtensible
  | objectProtoHasOwnProperty | objectProtoToString | objectProtoValueOf
  | objectProtoIsPrototypeOf | objectProtoPropertyIsEnumerable | objectProtoToLocaleString
  | objectProtoDefineGetter | objectProtoDefineSetter | objectProtoLookupGetter | objectProtoLookupSetter
  | functionCtor | functionProtoCall | functionProtoApply | functionProtoBind
  | functionProtoToString | functionProto
  | arrayCtor | arrayIsArray | arrayPush | arrayPop | arrayShift | arrayUnshift | arraySlice
  | arraySplice | arrayJoin | arrayToString | arrayIndexOf | arrayLastIndexOf | arrayMap
  | arrayForEach | arrayFilter | arrayReduce | arrayConcat | arrayReverse | arraySort
  | arraySome | arrayEvery | arrayIncludes | arrayFind | arrayFindIndex | arrayFill
  | stringCtor | stringFromCharCode | stringCharAt | stringCharCodeAt | stringIndexOf
  | stringLastIndexOf | stringSlice | stringSubstring | stringSubstr | stringToUpperCase
  | stringToLowerCase | stringTrim | stringSplit | stringConcat | stringToString
  | stringIncludes | stringStartsWith | stringEndsWith | stringRepeat
  | numberCtor | numberToString | numberValueOf | numberToFixed | numberIsInteger
  | booleanCtor | booleanToString | booleanValueOf
  | errorCtor (kind : Nat) | errorToString
  | mathFloor | mathCeil | mathAbs | mathMax | mathMin | mathPow | mathSqrt | mathRound
  | mathRandom | mathSin | mathCos | mathTan | mathAtan | mathAtan2 | mathLog | mathExp
  | mathTrunc | mathSign
  | jsonStringify
  | throwTypeError
  | eval | symbolCtor | symbolToString | symbolDescription | symbolValueOf
  | objectGetOwnPropertySymbols | objectAssign | objectEntries | objectValues
  | arrayValues | arrayKeys | arrayEntries | arrayFrom | arrayOf | stringIterator
  | iterNext | iterSelf | dateNow
  | functionHasInstance
  | genNext | genReturn | genThrow
  | bigintCtor | bigintToString | bigintValueOf
  /-- `BigInt.asIntN` (signed) and `BigInt.asUintN` (§21.2.2.1, §21.2.2.2). -/
  | bigintAsN (signed : Bool)
  | promiseCtor | promiseThen | promiseCatch | promiseFinally | promiseResolveStatic
  | promiseRejectStatic | promiseAll | promiseResolveFn | promiseRejectFn | promiseReactionJob
  | promiseThenableJob | promiseAllElement | promiseFinallyF | promiseFinallyR | promiseValueThunk
  | promiseThrower | asyncResume
  | agenNext | agenReturn | agenThrow | agenResume
  | mapCtor (kind : Nat) | mapGet | mapSet | mapHas | mapDelete | mapClear | mapSize | mapForEach
  | mapIter (mode : Nat) | setAdd
  | reflect (op : Nat)
  | objectDefineProperties | objectSeal | objectIsSealed | objectGetOwnPropertyDescriptors
  | objectFromEntries
  | arrayFlat | arrayFlatMap | arrayAt | arrayFindLast | arrayFindLastIndex
  | stringPadStart | stringPadEnd | stringAt | stringCodePointAt | stringTrimStart | stringTrimEnd
  | stringReplace | stringReplaceAll | stringFromCodePoint
  | numberIsFinite | numberIsNaN | numberIsSafeInteger
  | math1 (op : Nat) | mathHypot | mathImul | mathClz32
  /-- RegExp (§22.2) and the String methods that take one. -/
  | regexpCtor | regexpExec | regexpTest | regexpToString | regexpGetter (which : Nat)
  | stringMatch | stringMatchAll | stringSearch
  /-- Proxy (§28.2). -/
  | proxyCtor
  /-- JSON.parse (§25.5.1), without a reviver. -/
  | jsonParse
  /-- ArrayBuffer (§25.1) and the typed arrays (§23.2): `ty` numbers the element type
  (`typedNames`). -/
  | bufferCtor | bufferSlice | bufferIsView
  | typedCtor (ty : Nat) | typedSet | typedSubarray | typedFill
  /-- DataView (§25.3): the constructor, and `get`/`set` of element type `ty` (the
  `typedNames` numbering: 9 BigInt64, 10 BigUint64, 11 Float16). -/
  | dataViewCtor | dataViewGet (ty : Nat) | dataViewSet (ty : Nat)
  /-- `Date` as a constructor and `Date.prototype.getTime` (the host's clock). -/
  | dateCtor | dateGetTime
  /-- `performance.now()`: the host's clock in ms. -/
  | perfNow
  /-- encodeURIComponent, decodeURIComponent (§19.2.6), Annex B escape, unescape (§B.2.1),
  encodeURI, decodeURI (§19.2.6); 0, 1, 2, 3, 4, 5. -/
  | uriFn (which : Nat)
  /-- A native of the embedding host: `HeapOf.hostCall` with this number. -/
  | host (k : Nat)
  /-- The built-ins added on 2026-11-09 (`NativeX`): one constructor, so that `Native`
  stays under the runtime's limit on constructor tags. -/
  | x (op : NativeX)
  deriving BEq, Repr, Inhabited

/-- What a running function sees. -/
structure Ctx where
  env : Nat
  thisV : Value
  strict : Bool
  newTarget : Value := .undef
  /-- `[[HomeObject]]` of the running method, for `super`. -/
  home : Value := .undef
  /-- The running function object (a class constructor's fields). -/
  fnObj : Value := .undef
  /-- The number of arguments of the running call (`Expr.argCount`). -/
  argc : Nat := 0
  deriving Inhabited

inductive BindMode where
  /-- Initialise in this environment (let, const, parameters, catch). -/
  | declare (env : Nat) (mutable : Bool)
  /-- PutValue to a name already declared (var). -/
  | var
  /-- An assignment pattern (§13.15.5). -/
  | assign
  deriving Inhabited

/-- Completions while unwinding a generator's frames. -/
inductive GCompl where
  | ret (v : Value)
  | throw (v : Value)
  | brk (l : Option String)
  | cont (l : Option String)

/-- A suspended generator's control state (§27.5): the stack of what is left to
run, top first. The body runs on this machine only around a `yield`; code with
no `yield` runs in the ordinary evaluator. -/
inductive GFrame where
  /-- The rest of a statement list. -/
  | block (ctx : Ctx) (ss : List Stmt)
  /-- A `while` loop: test, then the body. -/
  | loopW (ctx : Ctx) (labels : List String) (c : Expr) (body : Stmt)
  /-- A `do`-`while` loop after its body: test, then the body again. -/
  | loopDo (ctx : Ctx) (labels : List String) (body : Stmt) (c : Expr)
  /-- A `for` loop: update (unless first), test, then the body. -/
  | loopFor (ctx : Ctx) (labels : List String) (perIter : List String) (test update : Option Expr)
      (body : Stmt) (first : Bool)
  /-- A `for`-`of` loop over an iterator. -/
  | loopOf (ctx : Ctx) (labels : List String) (kind : Option DeclKind) (target : Pat) (it : Value)
      (body : Stmt)
  /-- A `try` statement; `phase` 0 in the block, 1 in the handler. -/
  | tryF (ctx : Ctx) (param : Option Pat) (handler : Option (List Stmt)) (fin : Option (List Stmt))
      (phase : Nat)
  /-- A completion that waits for a `finally` block to end normally. -/
  | pending (c : GCompl)
  /-- Where the value sent by `next(v)` goes: a pattern, or nowhere. -/
  | resume (ctx : Ctx) (target : Option (Pat × BindMode))
  /-- `yield*`: the inner iterator. -/
  | delegate (ctx : Ctx) (it : Value) (target : Option (Pat × BindMode))


/-- What the caller of a generator sends (§27.5.3.3, §27.5.3.4). -/
inductive GInput where
  | send (v : Value)
  | throwV (v : Value)
  | retV (v : Value)

/-- What a generator step ends with. -/
inductive GOut where
  | yielded (v : Value) (frames : List GFrame)
  /-- An `await` in an async generator. -/
  | awaited (v : Value) (frames : List GFrame)
  | done (v : Value)

/-- A key of a Map or Set under SameValueZero (§7.2.11): `+0` and `-0` are one key,
every NaN is one key. Hashed, so a lookup does not scan the entries. -/
inductive VKey where
  | undef | null
  | bool (b : Bool)
  | num (bits : UInt64)
  | str (s : String)
  | obj (id : Nat)
  | sym (id : Nat)
  | big (i : Int)
  deriving BEq, Hashable, Inhabited

def VKey.of : Value → VKey
  | .undef => .undef
  | .null => .null
  | .bool b => .bool b
  | .num x => .num (if x == 0 then (0 : Float).toBits else if x.isNaN then 0x7FF8000000000000 else x.toBits)
  | .str s => .str s
  | .obj i => .obj i
  | .sym i => .sym i
  | .big i => .big i
  | .hole | .fl => .undef

/-- The typed array element types: name, bytes per element. -/
def typedNames : Array (String × Nat) :=
  #[("Int8Array", 1), ("Uint8Array", 1), ("Uint8ClampedArray", 1), ("Int16Array", 2), ("Uint16Array", 2),
    ("Int32Array", 4), ("Uint32Array", 4), ("Float32Array", 4), ("Float64Array", 8),
    ("BigInt64Array", 8), ("BigUint64Array", 8), ("Float16Array", 2)]

/-- The element types whose values are BigInts (§23.2: `BigInt64Array`, `BigUint64Array`). -/
def typedIsBig (ty : Nat) : Bool := ty == 9 || ty == 10

inductive Kind where
  | ordinary
  | array (elems : Array Value)
  /-- A function object (§10.2) and the environment it closes over. An arrow
  function captured `thisV` and `newTarget`; `home` is `[[HomeObject]]` (a
  method's object, for `super`); `fields` are a class constructor's instance
  fields (§15.7.10: name and initialiser). -/
  | closure (f : FunDef) (env : Nat) (thisV newTarget home : Value)
      (fields : Array (String × Value))
  /-- An Array or String Iterator (§23.1.5, §22.1.5): the iterated object
  (`undefined` once done), the next index, and the kind (0 values, 1 keys,
  2 entries, 3 string code points). -/
  | iter (target : Value) (idx : Nat) (mode : Nat)
  /-- A generator object (§27.5): its frames and state (0 suspended at the start,
  1 suspended at a yield, 2 running, 3 completed). -/
  | gen (frames : List GFrame) (state : Nat)
  /-- A Map, Set, WeakMap or WeakSet (§24): entries in insertion order; a deleted
  entry is `none` so that live iterators keep their place (§24.1.3.5). `kind`: 0 Map,
  1 Set, 2 WeakMap, 3 WeakSet. -/
  | coll (kind : Nat) (entries : Array (Option (Value × Value))) (index : Std.HashMap VKey Nat)
  /-- A Promise (§27.2.6): state (0 pending, 1 fulfilled, 2 rejected), result,
  reactions (on fulfilled, on rejected, derived promise or `undefined`, the host's value of
  the job, `ColdHeap.hostDefined` at PerformPromiseThen), and whether
  a resolving function has been called (`[[AlreadyResolved]]`, kept per promise). -/
  | promise (state : Nat) (result : Value) (reactions : Array (Value × Value × Value × Value)) (locked : Bool)
  /-- A running async function (§27.7): its frames and the promise it returns. -/
  | coro (frames : List GFrame) (promise : Nat)
  /-- An async generator (§27.6): frames, state (0 start, 1 suspended at a yield,
  2 running or awaiting, 3 completed) and the queue of requests with their promises. -/
  | agen (frames : List GFrame) (state : Nat) (queue : Array (GInput × Nat))
  | native (id : Native)
  | bound (target thisV : Value) (args : Array Value)
  /-- A RegExp object (§22.2.6): the compiled pattern, its source and flags. -/
  | regexp (re : Re.Compiled) (source flags : String)
  /-- A Proxy exotic object (§10.5): its target and handler (`null` once revoked). -/
  | proxy (target handler : Value)
  /-- An ArrayBuffer (§25.1): its bytes. -/
  | buffer (bytes : ByteArray)
  /-- A typed array (§10.4.5): the element type (`typedNames`), the ArrayBuffer object,
  the byte offset and the element count. -/
  | typed (ty : Nat) (buf : Nat) (off len : Nat)
  /-- A DataView (§25.3): the ArrayBuffer object, the byte offset and the byte length. -/
  | dataView (buf : Nat) (off len : Nat)
  /-- A Boolean, Number or String object (`[[BooleanData]]` etc.). -/
  | prim (v : Value)
  | error
  | args
  /-- The queue of a stream's controller (Streams Standard §8.1 queue-with-sizes), made and
  used only by the built-in `NativeX.streams`; a page never holds one. -/
  | queue (q : L4Factoidal.WHATWG.Streams.SizedQueue Value)
  deriving Inhabited

structure Obj where
  props : PropMap PropV := {}
  keys : Array String := #[]
  proto : Value := .null
  kind : Kind := .ordinary
  extensible : Bool := true
  deriving Inhabited

structure Binding where
  v : Value
  mutable : Bool := true
  init : Bool := true
  deriving Inhabited

/-- An environment record: bindings in slots. `names[i]` is the name of slot `i`; a function's
environment shares its names array with the other activations of the function
(`FunInfo.layout`). A slot holds `Value.hole` while its binding is not initialised. -/
structure Env where
  names : Array String := #[]
  vals : Array Value := #[]
  /-- The slots whose bindings are immutable (`const`, a function expression's own name). -/
  immut : Array Nat := #[]
  /-- Name to slot, once the record has many names (the global record). -/
  index : Option (Std.HashMap String Nat) := none
  /-- The enclosing environment; the global environment, number 0, has none. -/
  parent : Nat := 0
  /-- The binding object of an Object Environment Record (§9.1.1.2, `with`). -/
  withObj : Option Nat := none
  deriving Inhabited

/-- The first index at or after `i` where `names` has `x`; `names.size` when it does not. -/
def Env.scan (names : Array String) (x : String) (i : Nat) : Nat :=
  if h : i < names.size then
    if names[i] == x then i else scan names x (i + 1)
  else names.size
termination_by names.size - i
decreasing_by simp_wf; omega

/-- The slot of a name in this record; `names.size` when absent. -/
def Env.slotN (e : Env) (x : String) : Nat :=
  match e.index with
  | some m => (m.get? x).getD e.names.size
  | none => Env.scan e.names x 0

/-- `slotN` with no `Option` from the index (`Std.HashMap.getD`): the global record is indexed, and
each read of a global name was a `some`. -/
def Env.slotNFast (e : Env) (x : String) : Nat :=
  match e.index with
  | some m => m.getD x e.names.size
  | none => Env.scan e.names x 0

/-- **Kind: refinement.** `slotNFast` answers as `slotN` for every record and name. -/
@[csimp] theorem Env.slotN_eq_fast : @Env.slotN = @Env.slotNFast := by
  funext e x
  unfold Env.slotN Env.slotNFast
  cases e.index with
  | none => rfl
  | some m => simp only [PropMap.getD_eq_get?_getD]

#print axioms Env.slotN_eq_fast

def Env.slot? (e : Env) (x : String) : Option Nat :=
  let i := e.slotN x
  if i == e.names.size then none else some i

def Env.has (e : Env) (x : String) : Bool := e.slotN x != e.names.size

def Env.mutableAt (e : Env) (i : Nat) : Bool := e.immut.isEmpty || !e.immut.contains i

/-- The binding of a name, as a record (`Binding`). -/
def Env.get? (e : Env) (x : String) : Option Binding :=
  match e.slot? x with
  | some i => match e.vals.getD i .undef with
    | .hole => some { v := .undef, mutable := e.mutableAt i, init := false }
    | v => some { v, mutable := e.mutableAt i, init := true }
  | none => none

/-! ### The scope chain of a global name, as the global name cache keeps it -/

/-- One environment of a scope chain: the two fields `Env.slotN` reads. -/
structure GHop where
  names : Array String
  index : Option (Std.HashMap String Nat)

/-- `Env.slotN` of an environment with these names and this index. -/
def GHop.slotN (p : GHop) (x : String) : Nat :=
  match p.index with
  | some m => (m.get? x).getD p.names.size
  | none => Env.scan p.names x 0

/-- A hop where the name is absent (its proof is erased in the compiled program). -/
abbrev GHopOk (x : String) := { p : GHop // p.slotN x = p.names.size }

/-- An entry of `HeapOf.globalChain`: the scope chain a read of the global name `x` walked,
from the site's environment to environment 0, with the name absent from each. -/
inductive GEntry where
  | none
  | chain (x : String) (hops : List (GHopOk x))

instance : Inhabited GEntry := ⟨.none⟩

/-- Records with more names than this keep an index (`Env.index`). -/
def envIndexed : Nat := 24

/-- Declare or replace a binding. The new binding takes the next slot. -/
def Env.put (e : Env) (x : String) (b : Binding) : Env :=
  let val := if b.init then b.v else .hole
  match e.slot? x with
  | some i =>
    let immut :=
      if b.mutable then (if e.immut.contains i then e.immut.filter (· != i) else e.immut)
      else if e.immut.contains i then e.immut else e.immut.push i
    { e with vals := e.vals.set! i val, immut }
  | none =>
    let i := e.names.size
    let names := e.names.push x
    let vals := e.vals.push val
    let immut := if b.mutable then e.immut else e.immut.push i
    let index :=
      match e.index with
      | some m => some (m.insert x i)
      | none =>
        if names.size > envIndexed then
          some ((names.zipIdx).foldl (fun m (n, k) => m.insert n k) {})
        else none
    { e with names, vals, immut, index }

/-- The intrinsics of the realm (§9.3). -/
structure Realm where
  globalObj : Nat := 0
  objectProto : Nat := 0
  functionProto : Nat := 0
  arrayProto : Nat := 0
  stringProto : Nat := 0
  numberProto : Nat := 0
  booleanProto : Nat := 0
  /-- Error, EvalError, RangeError, ReferenceError, SyntaxError, TypeError, URIError. -/
  errorProtos : Array Nat := #[]
  throwTypeError : Nat := 0
  symbolProto : Nat := 0
  iterProto : Nat := 0
  arrayIterProto : Nat := 0
  evalFn : Nat := 0
  generatorProto : Nat := 0
  bigintProto : Nat := 0
  promiseProto : Nat := 0
  promiseCtor : Nat := 0
  asyncGenProto : Nat := 0
  regexpProto : Nat := 0
  bufferProto : Nat := 0
  /-- The prototype of each typed array type (`typedNames`). -/
  typedProtos : Array Nat := #[]
  dataViewProto : Nat := 0
  dateProto : Nat := 0
  sharedBufferProto : Nat := 0
  /-- %TypedArray% (§23.2.1), the constructor every typed array constructor inherits. -/
  typedArrayCtor : Nat := 0
  /-- %IteratorHelperPrototype% and %WrapForValidIteratorPrototype% (§27.1.2.1, §27.1.3.2.1.1). -/
  iterHelperProto : Nat := 0
  wrapIterProto : Nat := 0
  aggregateErrorProto : Nat := 0
  /-- %SuppressedError.prototype% and %DisposableStack.prototype% (explicit resource management). -/
  suppressedErrorProto : Nat := 0
  disposableStackProto : Nat := 0
  /-- %GeneratorFunction.prototype%, %AsyncGeneratorFunction.prototype% and
  %AsyncFunction.prototype% (§27.3.3, §27.4.3, §27.7.3): the [[Prototype]] of generator,
  async generator and async functions (0 before the realm has them: Function.prototype). -/
  genFnProto : Nat := 0
  asyncGenFnProto : Nat := 0
  asyncFnProto : Nat := 0
  deriving Inhabited

/-- The [[Prototype]] of a function object made from source (OrdinaryFunctionCreate's
`functionPrototype`, §10.2.3, as InstantiateGeneratorFunctionObject and the others choose it):
%GeneratorFunction.prototype%, %AsyncGeneratorFunction.prototype%, %AsyncFunction.prototype%,
else %Function.prototype%; Function.prototype also while the realm does not have the others yet. -/
def Realm.closureProtoRaw (r : Realm) (gen async : Bool) : Nat :=
  if gen then (if async then r.asyncGenFnProto else r.genFnProto)
  else if async then r.asyncFnProto else r.functionProto

/-- An intrinsic's slot, or Function.prototype while the slot is still 0. -/
def Realm.orFn (r : Realm) (p : Nat) : Nat := if p = 0 then r.functionProto else p

def Realm.closureProto (r : Realm) (gen async : Bool) : Nat := r.orFn (r.closureProtoRaw gen async)

/-- The error constructors, by their index in `Realm.errorProtos`. -/
def errorNames : Array String :=
  #["Error", "EvalError", "RangeError", "ReferenceError", "SyntaxError", "TypeError", "URIError"]

/-- A realm of the heap (§9.3) while another one runs: its intrinsics and its global
environment record, which is environment 0 while it runs (`ColdHeap.realms`). -/
structure SavedRealm where
  realm : Realm := {}
  env0 : Env := {}
  /-- What the host keeps for the realm: a test host's `$262` object of it. -/
  host : Value := .undef
  deriving Inhabited

inductive ErrKind where
  | error | eval | range | reference | syntax | type | uri
  deriving BEq, Repr, Inhabited

def ErrKind.idx : ErrKind → Nat
  | .error => 0 | .eval => 1 | .range => 2 | .reference => 3 | .syntax => 4 | .type => 5 | .uri => 6

/-- The well-known symbols (§6.1.5.1), numbered by their place here. -/
def wellKnown : Array String :=
  #["iterator", "asyncIterator", "hasInstance", "toPrimitive", "toStringTag", "unscopables",
    "isConcatSpreadable", "species", "match", "matchAll", "replace", "search", "split", "dispose", "asyncDispose"]

def symIterator : Nat := 0
def symHasInstance : Nat := 2
def symToPrimitive : Nat := 3
def symToStringTag : Nat := 4
/-- Symbol.dispose (explicit resource management). -/
def symDispose : Nat := 13

/-- The property key of a Symbol: a string that starts with U+10FFFF. Source text
can make such a string (`"\u{10FFFF}0"`), and it would then name the same
property as the Symbol: a known limit of this encoding (record, section 5). -/
def symMark : Char := Char.ofNat 0x10FFFF
def symKey (id : Nat) : String := String.singleton symMark ++ toString id
def isSymKey (k : String) : Bool := k.front == symMark
def symOfKey? (k : String) : Option Nat :=
  if isSymKey k then (k.drop 1).toString.toNat? else none

/-- A host's answer to a call of one of its natives (`Native.host`): a value, a list of
integers (made an Array), or a `TypeError` with this message. -/
inductive HostAns where
  | val (v : Value)
  | ints (xs : Array Int)
  /-- A new ArrayBuffer with these bytes. -/
  | bytes (b : ByteArray)
  | err (msg : String)
  /-- Write into the ArrayBuffer that was argument `arg` (offset, bytes; a write that does
  not fit is skipped), then answer `ans`. -/
  | writes (arg : Nat) (ws : Array (Nat × ByteArray)) (ans : HostAns)
  /-- Detach the ArrayBuffer that was argument `arg` (§25.1.3.5 DetachArrayBuffer: its
  bytes become empty and its `byteLength` 0); answers `undefined`. -/
  | detach (arg : Nat)
  /-- A classic script's source for the engine to run, and whether its errors are muted
  (`Native.classicScriptHost`). As a value it is `undefined`: the source never becomes a value
  of the realm. -/
  | script (src : String) (muted : Bool)
  deriving Inhabited

/-- An argument of a host's native: a value, or the bytes of an ArrayBuffer or of a typed
array's view. -/
inductive HostArg where
  | val (v : Value)
  | bytes (b : ByteArray)
  deriving Inhabited

/-- The fields of the heap that change rarely. They live apart from the hot fields of
`HeapOf`, so that a change of a hot field (the step count on every call and loop iteration,
the environment and object arrays) copies a small record, not all of these. -/
structure ColdHeap (H : Type) where
  /-- The scope chain of each site of the global name cache, checked at each use against the
  environments (`HeapOf.chainHit`): with it, a read does not walk the environments by name. In
  the cold record: it changes only when a site misses, and a field of the hot record is copied at
  every change of the heap. -/
  globalChain : Array GEntry := Array.replicate globalCacheSize .none
  out : Array String := #[]
  /-- The last string decoded for a regular expression, and its units (`cachedChars`). -/
  reCache : Option (String × Array Char) := none
  rng : UInt64 := 0x2545F4914F6CDD1D
  /-- The job queue (§9.5 HostEnqueuePromiseJob): a function and its arguments.
  In a page these are the microtasks of the Lean event loop (record, section 6). -/
  jobs : Array (Value × Array Value) := #[]
  /-- The host's value for the jobs that a script queues now (ECMA-262 §9.5.2 HostMakeJobCallback:
  the JobCallback's [[HostDefined]]; HTML §8.1.6.3 keeps the incumbent settings object in it).
  A promise reaction takes it at PerformPromiseThen and its job runs with it set
  (§9.5.3 HostCallJobCallback), then the value before. A page host keeps the document of the
  running script in it (`n.setHostDefined`), so a callback that an auxiliary window's script
  leaves behind runs with that window's document. `undefined`: none. -/
  hostDefined : Value := .undef
  jobHead : Nat := 0
  /-- Jobs run in total (a host counts its microtasks with it). -/
  jobsRun : Nat := 0
  /-- HTML's "about-to-be-notified rejected promises list" (HostPromiseRejectionTracker, ECMA-262
  §27.2.1.9; HTML §8.1.5.7): the promises rejected while they had no reaction (operation
  "reject", `settlePromise`), less those that got one since (operation "handle", `performThen`).
  A host takes it after a microtask checkpoint (`takeRejected`). At most `maxRejected` entries. -/
  rejected : Array Nat := #[]
  /-- The most objects, and the most environment records, a heap may hold (`HeapOf.full`):
  past it a script is stopped (`Abrupt.halt`), as at the end of its step budget. The heap has
  no collector, so a page that makes objects for ever (a timer that polls through promises)
  grew until the operating system ended the process; 2^23 objects are 2 to 4 GiB. -/
  maxObjs : Nat := 8388608
  /-- The environment of the function (not an arrow function) whose parameters are being
  bound, while their expressions run; 0 otherwise. Direct eval code there may not declare
  `var arguments` (EvalDeclarationInstantiation). -/
  paramEnv : Nat := 0
  realm : Realm := {}
  /-- Every realm of the heap (§9.3), by number, when a host made more than one (empty
  otherwise: a page has one realm and pays nothing). The entry of the running realm
  (`curRealm`) is stale while it runs: its state is `realm` and environment 0. -/
  realms : Array SavedRealm := #[]
  curRealm : Nat := 0
  /-- The [[Realm]] of each function object (§10.2, §10.3) that a realm other than realm 0 made;
  a function not here is realm 0's. A call of a function of another realm runs in that realm
  (PrepareForOrdinaryCall, §10.2.1.1, and the same for built-ins, §10.3.1). -/
  fnRealm : Std.HashMap Nat Nat := {}
  /-- Realms the host made that no script has taken yet (`NativeX.realmTake`). -/
  spareRealms : Array Nat := #[]
  /-- The `import()` calls (§13.3.10, HostLoadImportedModule §16.2.1.10) waiting for the host:
  the specifier, the `type` import attribute (or ""), and the promise to settle. `none` when
  the host loads no modules for scripts (`import()` then answers a rejected promise). -/
  importQueue : Option (Array (String × String × Nat)) := none
  /-- The host supports no `type` import attribute (HTML: a page host with no JSON or CSS
  modules): an `import()` that names one is rejected with a TypeError in the call, before any
  queued job runs (HostLoadImportedModule's validation of the attributes). -/
  importNoTypes : Bool := false
  /-- The description of each Symbol; the well-known ones first (`wellKnown`). -/
  syms : Array String := wellKnown.map ("Symbol." ++ ·)
  /-- The host's state; `none` while one of its natives runs (taken out, so the host
  changes it in place). -/
  host : Option H := none
  /-- The host's natives: `hostCall state k args steps`, with the steps left in the
  budget (`steps`), so a host can tell how far the script has run. -/
  hostCall : H → Nat → Array HostArg → Nat → H × HostAns := fun h _ _ _ => (h, .val .undef)
  /-- The register machine (`JS/Compile.lean`, `vmLoop`) runs the functions and top-level loops it
  compiled. Off, every function runs in the evaluator: the reference for theorems about the
  machine, and the other half of the on-and-off differential test. A parameter of the run. -/
  useVm : Bool := true
  /-- The undo logs of the object and environment arrays (`UndoLog`), kept while an action of a
  page that may make a sync request runs, so that the action can be undone (`undoTo`) without a
  copy of the heap: each write of a cell that was there when the action began logs its old value
  once (`noteObj`, `noteEnv`). Off (`base` 0) otherwise, where a write pays one comparison. -/
  undoObjs : UndoLog Obj := {}
  undoEnvs : UndoLog Env := {}

/-- The heap, with the state `H` of the host that embeds the engine. A page host keeps
its DOM arena and event loop here (`WasmVM.Hosts.LeanJS`), so a native of the page
(`Native.host k`) reads and changes them at the call; the engine itself never looks
inside `H`. `Heap` is the heap with no host.

The counters are machine integers held in the record itself: no boxing, and no reference
counts to update when the record changes. -/
structure HeapOf (H : Type) extends ColdHeap H where
  objs : Array Obj := #[]
  envs : Array Env := #[{}]
  /-- Environments whose slots can be reused (`callClosure`, `FunInfo.frameLocal`). -/
  envFree : Array Nat := #[]
  /-- The register machine's registers and float registers, kept here between runs, and the
  first free register. -/
  vmRegs : Array Value := #[]
  vmF : FloatArray := .empty
  vmTop : Nat := 0
  /-- The slot of a name in the global object's property map, by a hash of the name; checked
  at each use (the name in that slot). Starts out empty. -/
  globalCache : Array Nat := Array.replicate globalCacheSize 0
  /-- Steps left before the script is stopped (an interrupt, not an exception). -/
  steps : UInt64 := 1000000000
  depth : UInt32 := 0
  maxDepth : UInt32 := 400

instance : Inhabited (HeapOf H) := ⟨{}⟩

/-- The logging branch of `noteObj`: the write of object `id` is logged. Not inlined: `noteObj`
is expanded at every write of the heap (144 sites in the evaluator), and this branch takes the
cold record apart and builds it again; as a call it is in the program once. The log is taken out
of the heap while it grows, so it is changed in place. -/
@[noinline] def HeapOf.noteObjOn (h : HeapOf H) (objs : Array Obj) (id : Nat) : HeapOf H × Array Obj :=
  let L := h.undoObjs
  let h := { h with undoObjs := {} }
  let (L, objs) := L.noteAt objs id
  ({ h with undoObjs := L }, objs)

/-- The logging branch of `noteEnv`, as `noteObjOn`. -/
@[noinline] def HeapOf.noteEnvOn (h : HeapOf H) (envs : Array Env) (e : Nat) : HeapOf H × Array Env :=
  let L := h.undoEnvs
  let h := { h with undoEnvs := {} }
  let (L, envs) := L.noteAt envs e
  ({ h with undoEnvs := L }, envs)

/-- Before a write of object `id` of `objs` (the object array, taken out of `h`): log its old
value when an undo log is kept (`ColdHeap.undoObjs`). With no log (`base` 0) this is one
comparison; with one, the call of `noteObjOn`. -/
@[inline] def HeapOf.noteObj (h : HeapOf H) (objs : Array Obj) (id : Nat) : HeapOf H × Array Obj :=
  if id < h.undoObjs.base then h.noteObjOn objs id else (h, objs)

/-- **Kind: refinement.** `noteObj` is the definition it had before its logging branch became
the function `noteObjOn`: the same heap and array for every heap, array and index. Does not say
anything about speed or code size. -/
theorem HeapOf.noteObj_eq (h : HeapOf H) (objs : Array Obj) (id : Nat) :
    h.noteObj objs id =
      if id < h.undoObjs.base then
        let L := h.undoObjs
        let h := { h with undoObjs := {} }
        let (L, objs) := L.noteAt objs id
        ({ h with undoObjs := L }, objs)
      else (h, objs) := rfl

/-- Before a write of environment `e` of `envs` (taken out of `h`): as `noteObj`. -/
@[inline] def HeapOf.noteEnv (h : HeapOf H) (envs : Array Env) (e : Nat) : HeapOf H × Array Env :=
  if e < h.undoEnvs.base then h.noteEnvOn envs e else (h, envs)

/-- **Kind: refinement.** `noteEnv` is the definition it had before its logging branch became
the function `noteEnvOn`. Does not say anything about speed or code size. -/
theorem HeapOf.noteEnv_eq (h : HeapOf H) (envs : Array Env) (e : Nat) :
    h.noteEnv envs e =
      if e < h.undoEnvs.base then
        let L := h.undoEnvs
        let h := { h with undoEnvs := {} }
        let (L, envs) := L.noteAt envs e
        ({ h with undoEnvs := L }, envs)
      else (h, envs) := rfl

/-- Begin an action that may be undone: from here each write of an object or environment that
exists now logs its old value once. -/
def HeapOf.undoBegin (h : HeapOf H) : HeapOf H :=
  { h with undoObjs := UndoLog.start h.objs.size, undoEnvs := UndoLog.start h.envs.size }

/-- End the action: the logs are dropped (what they held, the old values of the cells the
action wrote, is freed). Nothing to do when no log is kept. -/
def HeapOf.undoEnd (h : HeapOf H) : HeapOf H :=
  if h.undoObjs.base == 0 && h.undoEnvs.base == 0 then h else { h with undoObjs := {}, undoEnvs := {} }

/-- The heap from before an action, without its object and environment arrays: with the logs of
the action (`undoTo`) it is the whole heap from before. The arrays stay with the running heap
only, so its writes change them in place. -/
def HeapOf.undoShell (h : HeapOf H) : HeapOf H := { h with objs := #[], envs := #[] }

/-- Undo an action: `shell` (`undoShell` of the heap from before it) with the arrays of `now`
(the heap at the end of the action, with the logs from `undoBegin`) put back as they were
(`UndoLog.restore_of_inv`). Costs the cells the action wrote and added. -/
def HeapOf.undoTo (shell now : HeapOf H) : HeapOf H :=
  let objs := now.objs
  let envs := now.envs
  let lo := now.undoObjs
  let le := now.undoEnvs
  { shell with objs := lo.restore objs, envs := le.restore envs, undoObjs := {}, undoEnvs := {} }

/-- The heap is over its size: more objects, or more environment records, than `maxObjs`. -/
@[inline] def HeapOf.full (h : HeapOf H) : Bool := h.objs.size > h.maxObjs || h.envs.size > h.maxObjs

abbrev Heap := HeapOf Unit

/-- Why evaluation stopped early: a thrown value, or the host stopped it. -/
inductive Abrupt where
  | throw (v : Value)
  | halt (why : String)
  deriving Inhabited

abbrev JSM (H : Type) := EStateM Abrupt (HeapOf H)

/-- How a run executes, not what it computes: which fast tiers of the evaluator are on. It is a
parameter of the evaluator's functions and not a field of the heap, so that a run with a tier on
and the reference run start from the same heap and can end in the same heap
(`JS/FuelMonoAll.lean`, `tier_refines`). -/
class Mode where
  /-- Tier 1 (`Tier1` in `JS/Interp.lean`): guarded fast paths inside the evaluator's arms. -/
  tier1 : Bool

/-- The engine: every tier on. The instance a caller gets when it names none. -/
instance (priority := low) Mode.engine : Mode := ⟨true⟩

/-- The reference: the evaluator with no tier on. -/
@[reducible] def Mode.ref : Mode := ⟨false⟩

/-- Statement completions (§6.2.4) other than throw. -/
inductive Compl where
  | normal
  | ret (v : Value)
  | brk (label : Option String)
  | cont (label : Option String)
  deriving Inhabited


/-! ## Pure operations -/

def typeOfKind : Kind → String
  | .closure .. | .native _ | .bound .. => "function"
  | _ => "object"

def Kind.callable : Kind → Bool
  | .closure .. | .native _ | .bound .. => true
  | _ => false

/-- IsStrictlyEqual (§7.2.15). -/
def strictEq : Value → Value → Bool
  | .undef, .undef => true
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a == b
  | .str a, .str b => a == b
  | .obj a, .obj b => a == b
  | .sym a, .sym b => a == b
  | .big a, .big b => a == b
  | _, _ => false

/-- SameValue (§7.2.10): NaN is NaN, +0 is not -0. -/
def sameValue : Value → Value → Bool
  | .num a, .num b => (a.isNaN && b.isNaN) || (a == b && isNegZero a == isNegZero b)
  | a, b => strictEq a b

/-- The fields of a Property Descriptor (§6.2.6) that are present. -/
structure Desc where
  value : Option Value := none
  writable : Option Bool := none
  get : Option Value := none
  set : Option Value := none
  enumerable : Option Bool := none
  configurable : Option Bool := none

/-- ValidateAndApplyPropertyDescriptor (§10.1.6.3), step 5: may the property `cur` be
redefined with the descriptor `d`? A configurable property may always. One that is not may
not become configurable, change its enumerability or its kind (data or accessor); an accessor
keeps its functions, and a data property that is not writable keeps its value and stays not
writable. A descriptor that asks for no change is always accepted. -/
def Desc.allowedOn (d : Desc) (cur : PropV) : Bool :=
  if cur.configurable then true
  else if d.configurable == some true then false
  else if (match d.enumerable with | some e => e != cur.enumerable | none => false) then false
  else
    match cur with
    | .acc g s _ _ =>
      !(d.value.isSome || d.writable.isSome) &&
      (match d.get with | some x => sameValue x g | none => true) &&
      (match d.set with | some x => sameValue x s | none => true)
    | .data v w _ _ =>
      !(d.get.isSome || d.set.isSome) &&
      (w || (d.writable != some true && (match d.value with | some x => sameValue x v | none => true)))

/-- A Proxy's [[DefineOwnProperty]] after its trap answered true (§10.5.6 steps 10 to 16):
does the answer agree with the target? `ext`: the target is extensible; `td`: the target's own
property now. A property the target lacks needs an extensible target and may not be asked to
be non-configurable; one it has must be compatible with the descriptor
(IsCompatiblePropertyDescriptor, which is `Desc.allowedOn` on an existing property), may not be
asked to be non-configurable while it is configurable, and a non-configurable writable data
property may not be asked to become read-only. -/
def proxyDefineOk (ext : Bool) (d : Desc) (td : Option PropV) : Bool :=
  let cfgFalse := d.configurable == some false
  match td with
  | none => ext && !cfgFalse
  | some p =>
    d.allowedOn p && !(cfgFalse && p.configurable) &&
      !(match p with | .data _ w _ c => !c && w && d.writable == some false | _ => false)

/-- OrdinarySetPrototypeOf (§10.1.2.1) steps 2 to 8, and SetImmutablePrototype (§10.4.7.2):
may the prototype of the object `o`, now `cur`, become `v`? `chain`: the objects on `v`'s
prototype chain as step 8 walks it (it stops at null and at a Proxy). The same value is always
accepted; otherwise an immutable prototype exotic object refuses, an object that is not
extensible refuses, and a change that would make a cycle refuses. -/
def protoChangeAllowed (o : Nat) (cur v : Value) (extensible immutable : Bool) (chain : List Nat) : Bool :=
  if sameValue v cur then true
  else if immutable || !extensible then false
  else !chain.contains o

/-- Two lowercase hexadecimal digits, and four. -/
def hexLower (n width : Nat) : String :=
  let ds := Nat.toDigits 16 n
  String.ofList ((List.replicate (width - ds.length) '0') ++ ds)

/-- EncodeForRegExpEscape (§22.2.5.1.1): a syntax character or `/` gets a backslash; a control
escape is its letter; the other punctuators, white space and line terminators are `\xNN` or
`\uNNNN`; anything else stays. -/
def encodeForRegExpEscape (c : Char) : String :=
  let n := c.toNat
  if "^$\\.*+?()[]{}|/".toList.contains c then "\\" ++ String.singleton c
  else if n == 9 then "\\t" else if n == 10 then "\\n" else if n == 11 then "\\v"
  else if n == 12 then "\\f" else if n == 13 then "\\r"
  else if ",-=<>#&!%:;@~'`\"".toList.contains c ||
      [0x20, 0xA0, 0x1680, 0x202F, 0x205F, 0x3000, 0xFEFF, 0x2028, 0x2029].contains n ||
      (0x2000 ≤ n && n ≤ 0x200A) then
    if n ≤ 0xFF then "\\x" ++ hexLower n 2 else "\\u" ++ hexLower n 4
  -- a lone surrogate (held as U+10F000 + its offset, `Str.loneChar`) as its \uXXXX escape
  else if 0x10F000 ≤ n && n < 0x10F800 then "\\u" ++ hexLower (n - 0x10F000 + 0xD800) 4
  else String.singleton c

/-- RegExp.escape (§22.2.5.1): a leading ASCII letter or digit becomes `\xNN` (so the result
never continues an escape or a back reference before it), every other code point is
`encodeForRegExpEscape`d. -/
def regexpEscapeStr : List Char → String
  | [] => ""
  | c :: cs =>
    (if c.isDigit || (c.isAlpha && c.toNat < 128) then "\\x" ++ hexLower c.toNat 2 else encodeForRegExpEscape c) ++
      String.join (cs.map encodeForRegExpEscape)

/-- SameValueZero (§7.2.11). -/
def sameValueZero : Value → Value → Bool
  | .num a, .num b => (a.isNaN && b.isNaN) || a == b
  | a, b => strictEq a b

def Value.isObj : Value → Bool
  | .obj _ => true
  | _ => false

/-- ToBoolean (§7.1.2). -/
def toBool : Value → Bool
  | .undef | .null => false
  | .bool b => b
  | .num n => !(n == 0 || n.isNaN)
  | .str s => !s.isEmpty
  | .obj _ => true
  | .sym _ => true
  | .big i => i != 0
  | .hole | .fl => false

/-- An Array element that is absent (`Value.hole`; `Obj.getOwn`). -/
def Value.isHole : Value → Bool
  | .hole => true
  | _ => false

/-- An Array's elements with each absent one read as `undefined`, for a built-in that takes the
elements as values; the array itself when it has no absent element. -/
def holesAsUndef (es : Array Value) : Array Value :=
  if es.any Value.isHole then es.map fun v => if v.isHole then .undef else v else es

theorem holesAsUndef_size (es : Array Value) : (holesAsUndef es).size = es.size := by
  unfold holesAsUndef; split <;> simp

/-- No absent element survives `holesAsUndef`: a built-in that reads its elements this way never
hands a script `Value.hole` (which in a binding means "not initialised"). -/
theorem holesAsUndef_noHole (es : Array Value) : ∀ v ∈ holesAsUndef es, v.isHole = false := by
  intro v hv
  unfold holesAsUndef at hv
  split at hv
  · simp only [Array.mem_map] at hv
    obtain ⟨w, _, rfl⟩ := hv
    cases w <;> simp_all [Value.isHole]
  · rename_i h
    simp only [Array.any_eq_true, not_exists, Bool.not_eq_true] at h
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hv
    exact h i hi

def HeapOf.obj (h : HeapOf H) (id : Nat) : Obj := h.objs.getD id default

/-- The private key that marks an Array exotic object whose elements left the fast form
(`Kind.array`) for ordinary properties: `Object.freeze`, or an index defined with attributes
that are not all true. No String value has this key (`strKey` never makes a private key,
`JS/Theorems.lean`: `strKey_ne_arrayMarkKey`), and `Obj.ownKeys` leaves private keys out, so
scripts never see it. -/
def arrayMarkKey : String := privKey " array"

/-- IsArray (§7.2.2) of an object that is not a Proxy: an Array in the fast form, or an Array
that left it (marked with `arrayMarkKey`). -/
def Obj.isArray (o : Obj) : Bool :=
  match o.kind with
  | .array _ => true
  | .ordinary => o.props.contains arrayMarkKey
  | _ => false

/-- Mark an object as an Array exotic object whose elements are ordinary properties (called
where an Array leaves the fast form). The mark is a private, read-only data property. -/
def Obj.markArray (o : Obj) : Obj :=
  if o.props.contains arrayMarkKey then o
  else { o with props := o.props.insert arrayMarkKey (.data (.bool true) false false false),
                keys := o.keys.push arrayMarkKey }

/-- Kind: invariant. Says: marking never changes the kind of an object (so every match on the
kind treats a marked Array as it treated the unmarked object). -/
theorem Obj.markArray_kind (o : Obj) : o.markArray.kind = o.kind := by
  unfold Obj.markArray; split <;> rfl

/-- Kind: invariant. Says: an Array in the fast form is an Array. -/
theorem Obj.isArray_array (o : Obj) (es : Array Value) : ({ o with kind := .array es } : Obj).isArray = true := rfl

#guard ({ kind := .ordinary } : Obj).markArray.isArray
#guard !({ kind := .ordinary } : Obj).isArray
#guard (({ kind := .ordinary } : Obj).markArray.markArray.keys.size == 1)

/-- An own property, with the Array exotic `length` and index properties. -/
def Obj.getOwn (o : Obj) (key : String) : Option PropV :=
  match o.kind with
  | .array es =>
    if key == "length" then some (.data (.num (Float.ofNat es.size)) true false false)
    else match arrayIndex? key with
      | some i =>
        if h : i < es.size then
          -- `Value.hole`: an absent element (a deleted index, or a gap a write past the end left)
          match es[i] with
          | .hole => none
          | v => some (.data v true true true)
        else o.props.get? key
      | none => o.props.get? key
  | .prim (.str s) =>
    if key == "length" then some (.data (.num (Float.ofNat (Str.jsLength s))) false false false)
    else match arrayIndex? key with
      | some i => match Str.unitStrAt? s i with
        | some c => some (.data (.str c) false true false)
        | none => o.props.get? key
      | none => o.props.get? key
  | _ => o.props.get? key

/-- The keys of `props` in insertion order. A `delete` leaves its key in `keys` (and
removing it there would cost a scan), so a key can be stale and, if added back, appear
twice: the last occurrence is the one that counts. When the sizes agree there is nothing
stale, and this is `keys` itself. -/
def Obj.liveKeys (o : Obj) : Array String :=
  if o.keys.size == o.props.size then o.keys else
  let (out, _) : Array String × Std.HashSet String :=
    o.keys.foldr (fun k (acc, seen) =>
      if seen.contains k || !o.props.contains k then (acc, seen)
      else (acc.push k, seen.insert k)) (#[], {})
  out.reverse

/-- The own keys in order (§10.1.11): array indices, then the rest by insertion. -/
def Obj.ownKeys (o : Obj) : Array String :=
  let idx := match o.kind with
    | .array es => ((List.range es.size).filter fun i => !(es[i]!).isHole).toArray.map toString
    | .prim (.str s) => (List.range (Str.jsLength s)).toArray.map toString
    | _ => #[]
  let ks := o.liveKeys.filter fun k => !isPrivKey k
  let (ints, rest) := ks.partition fun k => (arrayIndex? k).isSome
  let ints := (ints.toList.mergeSort fun a b => (arrayIndex? a).getD 0 ≤ (arrayIndex? b).getD 0).toArray
  let extra := match o.kind with
    | .array _ => #["length"]
    | .prim (.str _) => #["length"]
    | _ => #[]
  let (syms, strs) := rest.partition isSymKey
  idx ++ ints ++ extra ++ strs ++ syms

-- The Array mark is never an own key a script sees.
#guard ({ kind := .ordinary } : Obj).markArray.ownKeys.size == 0
/-- An absent element is not an own property: `delete`, a gap and an elision read through the
prototype (§10.4.2, §13.2.4.1). -/
theorem getOwn_hole (o : Obj) (es : Array Value) (k : String) (i : Nat) (hk : o.kind = .array es)
    (hl : k ≠ "length") (hi : arrayIndex? k = some i) (h : i < es.size) (hh : es[i] = .hole) :
    o.getOwn k = none := by
  unfold Obj.getOwn
  rw [hk]
  simp [hl, hi, h, hh]

/-- The own string keys (no Symbols), in order. -/
def Obj.ownStrKeys (o : Obj) : Array String := o.ownKeys.filter (!isSymKey ·)

/-- Find a property on the prototype chain (`fuel` bounds the chain). -/
def HeapOf.findProp (h : HeapOf H) (id : Nat) (key : String) : Nat → Option PropV
  | 0 => none
  | fuel + 1 =>
    let o := h.obj id
    match o.getOwn key with
    | some p => some p
    | none => match o.proto with
      | .obj p => h.findProp p key fuel
      | _ => none

/-- The value of a data property found on the prototype chain, for the common kinds of
object, without building a `PropV`; `Value.hole` when the general path must decide (an accessor,
an exotic own key, or a miss). It gives the value of `findProp` on these objects: the
ordinary kinds keep their properties in `props` alone (`Obj.getOwn`), and an Array or
String exotic object is only skipped for keys that cannot be an index or `length`. -/
def HeapOf.fastGet (h : HeapOf H) (id : Nat) (key : String) : Nat → Value
  | 0 => .hole
  | fuel + 1 =>
    let o := h.objs.getD id default
    -- A String wrapper (`String.prototype` among them) has the same exotic keys as an Array
    -- (`length` and indexes, which start with a digit); other wrappers have none (`Obj.getOwn`).
    -- Until 2026-11-27 every wrapper was refused, so each method read on a string
    -- (`s.charCodeAt`) took the general path.
    let kindOk := match o.kind with
      | .proxy .. | .typed .. => false
      | .array _ | .prim (.str _) => key != "length" && !key.front.isDigit
      | _ => true
    if !kindOk then .hole else
    match o.props.get? key with
    | some (.data v ..) => v
    | some _ => .hole
    | none =>
      -- a private name is never inherited (PrivateGet, §7.3.32): the general path refuses it
      if isPrivKey key then .hole else
      match o.proto with
      | .obj p => h.fastGet p key fuel
      | _ => .hole

/-- A string's `length` (§6.1.4, `Str.jsLength`). A string that is not ASCII is walked to count
its units, unless it is the string whose units `reCache` holds (a loop such as
`for (i = 0; i < s.length; i++) s.charCodeAt(i)`): then the count is that array's size, and the
walk is one comparison of the two strings. -/
def HeapOf.strLength (h : HeapOf H) (s : String) : Nat :=
  if Str.isAscii s then s.length else
  match h.reCache with
  | some (t, cs) => if t == s then cs.size else Str.jsLength s
  | none => Str.jsLength s

/-- `fastGet` from a value: an object, or a string's prototype. -/
@[inline] def HeapOf.fastGetV (h : HeapOf H) (v : Value) (key : String) : Value :=
  match v with
  | .obj id =>
    if key == "length" then
      match (h.objs.getD id default).kind with
      | .array es => .num (Float.ofNat es.size)
      | .proxy .. | .typed .. | .prim _ => .hole
      | _ => h.fastGet id key 1000
    else h.fastGet id key 1000
  | .str s =>
    if key == "length" then .num (Float.ofNat (h.strLength s))
    else if key.front.isDigit then .hole
    else h.fastGet h.realm.stringProto key 1000
  | _ => .hole

/-- `@@unscopables` of a `with` object names `name` with a true data value. -/
def HeapOf.unscopable (h : HeapOf H) (o : Nat) (name : String) : Bool :=
  match h.findProp o (String.singleton (Char.ofNat 0x10FFFF) ++ "5") 1000 with
  | some (.data (.obj u) ..) =>
    match h.findProp u name 1000 with
    | some (.data v ..) => toBool v
    | _ => false
  | _ => false

/-- The binding of a name: the number of the environment that holds it, walking out from
environment `e`. -/
def HeapOf.findEnv (h : HeapOf H) (name : String) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, e =>
    let env := h.envs.getD e default
    if env.has name then some e
    else match env.withObj with
      | some o =>
        if (h.findProp o name 1000).isSome && !h.unscopable o name then some e
        else if e == 0 then none else h.findEnv name fuel env.parent
      | none => if e == 0 then none else h.findEnv name fuel env.parent

/-- `a == b` on key arrays, `true` at once when both are the same array in memory
(`withPtrEq`); the logical value is `a == b`. -/
@[inline] def sameKeys (a b : Array String) : Bool :=
  withPtrEq a b (fun _ => a == b) (fun h => by subst h; exact beq_self_eq_true a)

/-- Two environment indexes with the same entries, in the same order. -/
def idxEq : Option (Std.HashMap String Nat) → Option (Std.HashMap String Nat) → Bool
  | none, none => true
  | some a, some b => a.toList == b.toList
  | _, _ => false

theorem idxEq_refl (a : Option (Std.HashMap String Nat)) : idxEq a a = true := by
  cases a <;> simp [idxEq]

/-- `idxEq`, with the answer `true` at once when both are the same object in memory. -/
@[inline] def sameIdx (a b : Option (Std.HashMap String Nat)) : Bool :=
  withPtrEq a b (fun _ => idxEq a b) (fun h => by subst h; exact idxEq_refl a)

/-- Every environment from `e` outward to environment 0 has the names and index of the next hop,
no binding object (`with`), and so not the name. -/
def HeapOf.chainOk (h : HeapOf H) (x : String) : List (GHopOk x) → Nat → Bool
  | [], _ => false
  | p :: ps, e =>
    let env := h.envs.getD e default
    env.withObj.isNone && sameKeys env.names p.1.names && sameIdx env.index p.1.index &&
      (e == 0 || h.chainOk x ps env.parent)

/-- The site's scope chain holds for a read of `x` from environment `env`. -/
@[inline] def HeapOf.chainHit (h : HeapOf H) (env : Nat) (x : String) (site : Nat) : Bool :=
  match h.globalChain[site]! with
  | .chain y hops => y == x && decide (hops.length < 100000) && h.chainOk y hops env
  | .none => false

/-- The scope chain from `e` to environment 0, when the name is absent from every environment on
it and none is a `with` object's; `none` otherwise or past `fuel` environments. -/
def HeapOf.mkChainGo (h : HeapOf H) (x : String) : Nat → Nat → List (GHopOk x) → Option (List (GHopOk x))
  | 0, _, _ => none
  | fuel + 1, e, acc =>
    let env := h.envs.getD e default
    if env.withObj.isSome then none else
    let p : GHop := ⟨env.names, env.index⟩
    if hp : p.slotN x = p.names.size then
      if e == 0 then some (⟨p, hp⟩ :: acc).reverse
      else h.mkChainGo x fuel env.parent (⟨p, hp⟩ :: acc)
    else none

/-- `mkChainGo` from no hops: a loop with the hops so far, in a fixed number of frames. -/
def HeapOf.mkChain (h : HeapOf H) (x : String) (fuel e : Nat) : Option (List (GHopOk x)) :=
  h.mkChainGo x fuel e []

/-- After the general path read or wrote the global name `x` at a site: when no environment from
`env` outward has the name, the cache learns its slot in the global object and the scope chain. -/
def HeapOf.globalLearn (h : HeapOf H) (site env : Nat) (x : String) : HeapOf H :=
  if (h.findEnv x 100000 env).isNone then
    match (h.obj h.realm.globalObj).props.slot? x with
    | some slot =>
      let e : GEntry := match h.mkChain x 64 env with
        | some hops => .chain x hops
        | none => .none
      let gc := h.globalCache
      let gh := h.globalChain
      let h := { h with globalCache := #[], globalChain := #[] }
      { h with globalCache := gc.setIfInBounds site slot, globalChain := gh.setIfInBounds site e }
    | none => h
  else h

/-- The environment `hops` up from `e`. -/
def HeapOf.envUp (h : HeapOf H) : Nat → Nat → Nat
  | 0, e => e
  | k + 1, e => h.envUp k (h.envs.getD e default).parent

end L4Factoidal.JS
