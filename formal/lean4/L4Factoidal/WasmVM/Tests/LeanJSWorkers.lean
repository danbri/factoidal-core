import L4Factoidal.WasmVM.Hosts.LeanJSWorkers
import L4Factoidal.DOM.OfHtml

/-!
# Dedicated workers on BubblePopJS

`Hosts.LeanJSWorkers`, checked at build time: a page makes a worker; its script is asked of
the embedder (one fetch, with the script it imports); messages go both ways through the
structured clone; the worker's scope has no DOM; a timer in the worker runs at its time on
the page's clock; an error not handled in the worker reaches the Worker object; terminate
stops it; and a page with no worker has no worker state.
-/
namespace L4Factoidal.WasmVM.Tests.LeanJSWorkers
open L4Factoidal L4Factoidal.WasmVM.Hosts

def page : String := "<!doctype html><script>" ++
  "const w = new Worker('w.js', {name: 'n'});" ++
  "w.onmessage = e => { console.log('got', JSON.stringify(e.data.v), e.data.m instanceof Map, e.data.m.get(1), Date.now());" ++
  "  if (e.data.v === 'bye') { w.terminate(); w.postMessage('after'); } };" ++
  "w.onerror = e => { console.log('error', e.message); e.preventDefault(); };" ++
  "w.postMessage({n: 2});</script>"

def worker : String :=
  "importScripts('lib.js');" ++
  "console.log('scope', typeof document, typeof window, self.constructor.name, name, location.pathname, lib);" ++
  "onmessage = e => {" ++
  "  if (e.data === 'after') { console.log('ran after terminate'); return; }" ++
  "  postMessage({v: e.data.n * 21, m: new Map([[1, 'one']])});" ++
  "  setTimeout(() => { postMessage({v: 'late', m: new Map()}); throw new Error('boom'); }, 40);" ++
  "  setTimeout(() => postMessage({v: 'bye', m: new Map()}), 60); };"

def scriptsOf (dom : DOM.Dom) : Array (Nat × String) :=
  ((dom.treeOrder 0).toList.filter fun k => DOM.Dom.isHtmlElement (dom.get k) "script").toArray.map
    fun k => (k, (dom.textContent k).getD "")

/-- The page started, its worker's scripts given as the embedder would, and the loop run
until it is quiet: the page's console lines, the fetch rounds, and the workers left. -/
def run : Except String (List String × List (List String) × Nat) := do
  let base ← LeanJS.prepareSource
  let dom := DOM.parseHtmlDocument page
  let s := LeanJS.start base dom "http://t.test/p.html" (scriptsOf dom) {} {} { instructionsPerMs := 1000000000000 }
  let e := LeanJSWorkers.engine
  let mut a : LeanJSWorkers.Agents := LeanJSWorkers.pump { page := s, base := some base }
  let mut rounds := []
  for _ in [0:4] do
    if a.w.loads.isEmpty then break
    rounds := rounds ++ [a.w.loads.toList]
    let got := a.w.loads.map fun u =>
      (u, if u.endsWith "/w.js" then some worker else if u.endsWith "/lib.js" then some "var lib = 'lib';" else none)
    a := LeanJSWorkers.give a got
    a := (e.settle a 1000 100000 LeanJSWorkers.Agents.waits).1
  return (a.page.logs.toList, rounds, a.w.list.size)

#guard match run with
  | .ok (logs, rounds, left) =>
    rounds == [["http://t.test/w.js"], ["http://t.test/lib.js"]] && left == 0 &&
    logs == ["[worker 1] scope undefined undefined DedicatedWorkerGlobalScope n /w.js lib",
      "got 42 true one 0", "got \"late\" true undefined 40", "error Error: boom", "got \"bye\" true undefined 60"]
  | .error _ => false

-- Math.random in workers (each seeded from its own entropy by `WebApi.mathRandomSeed`) is
-- tested in labs/demos/foafnaut/workers_test.ts on the native library: the seed is a
-- SHA-256 by HACL*, which Lean's interpreter of `#guard` cannot call.

-- a page that makes no worker: no worker state, no fetch
#guard match (do
    let base ← LeanJS.prepareSource
    let dom := DOM.parseHtmlDocument "<script>console.log(typeof Worker)</script>"
    let s := LeanJS.start base dom "http://t.test/q.html" (scriptsOf dom) {} {} {}
    let a := LeanJSWorkers.pump { page := s, base := some base }
    return (a.page.logs.toList, a.page.wkIdle, a.w.list.size, a.w.loads.size) : Except String _) with
  | .ok (logs, idle, n, loads) => logs == ["function"] && idle && n == 0 && loads == 0
  | .error _ => false

/-! ### Requests in a worker (`Net.Xhr` under the owner's policy)

A worker's async `XMLHttpRequest`, a sync one (its start undone and run again with the
answer) and `fetch`: each reaches the embedder as one of the page's requests, the
cross-origin one with the page's origin, and their answers come back to the worker. -/

def netPage : String := "<!doctype html><script>const w = new Worker('nw.js'); w.onmessage = e => console.log(e.data);</script>"

def netWorker : String :=
  "const x = new XMLHttpRequest(); x.open('GET', 'd.txt');" ++
  "x.onload = () => postMessage('async ' + x.status + ' ' + x.responseText); x.send();" ++
  "const y = new XMLHttpRequest(); y.open('GET', 'http://b.test/s', false); y.send();" ++
  "postMessage('sync ' + y.status + ' ' + y.responseText);" ++
  "fetch('e.txt').then(r => r.text()).then(t => postMessage('fetch ' + t));" ++
  "console.log(typeof XMLHttpRequest, 'responseXML' in y, typeof document);"

def netAnswer (w : Net.PageFetch.Wire) : Net.PageFetch.Answer :=
  if w.url == "http://b.test/s" then
    { status := 200, headers := [("access-control-allow-origin", "http://a.test")], body := "S".toUTF8, url := w.url }
  else { status := 200, headers := [("content-type", "text/plain")], body := (if w.url.endsWith "d.txt" then "D" else "E").toUTF8, url := w.url }

/-- The page's console, and each request the embedder was told (URL, `Origin` field). -/
def runNet : Except String (List String × List (String × Option String) × Nat) := do
  let base ← LeanJS.prepareSource
  let dom := DOM.parseHtmlDocument netPage
  let s := LeanJS.start base dom "http://a.test/p.html" (scriptsOf dom) { network := true, pageAddress := "127.0.0.1" } {}
    { instructionsPerMs := 1000000000000 }
  let e := LeanJSWorkers.engine
  let mut a : LeanJSWorkers.Agents := LeanJSWorkers.pump { page := s, base := some base }
  let mut seen : List (String × Option String) := []
  for _ in [0:8] do
    if !a.w.loads.isEmpty then
      a := LeanJSWorkers.give a (a.w.loads.map fun u => (u, if u.endsWith "/nw.js" then some netWorker else none))
    let net := a.page.host.web.net
    if net.outbox.isEmpty then break
    a := { a with page := LeanJSWorkers.setNet a.page { net with outbox := #[] } }
    seen := seen ++ net.outbox.toList.map fun w => (w.url, Net.PageFetch.headerGet w.headers "origin")
    let (a', _) := LeanJSWorkers.giveNet a (net.outbox.map fun w => (w.id, netAnswer w))
    a := (e.settle (LeanJSWorkers.pump a') 1000 100000 LeanJSWorkers.Agents.waits).1
  return (a.page.logs.toList, seen, a.w.routes.size)

#guard match runNet with
  | .ok (logs, seen, routes) =>
    logs == ["[worker 1] function false undefined", "sync 200 S", "async 200 D", "fetch E"] &&
    seen == [("http://b.test/s", some "http://a.test"), ("http://a.test/d.txt", none), ("http://a.test/e.txt", none)] &&
    routes == 0
  | .error _ => false

/-- Drive the same DNS, HTTP and cancel effects as the native window, without a socket.
The worker starts only from a served JavaScript entry and fetches from its separate realm. -/
def runNativeEntry : Except String (List String × List (String × Bool) × Nat) := do
  let base ← LeanJS.prepareSource
  let dom := DOM.parseHtmlDocument
    ("<!doctype html><script>" ++
      "new Worker('/abandoned.js').terminate();" ++
      "const w = new Worker('/worker.js'); w.onmessage = ev => console.log(ev.data);" ++
      "w.postMessage('hello');</script>")
  let s := LeanJS.start base dom "https://a.test/page" (scriptsOf dom) { network := true } {}
    { instructionsPerMs := 1000000000000 }
  let e := LeanJSWorkers.engine
  let mut a : LeanJSWorkers.Agents := LeanJSWorkers.pump { page := s, base := some base }
  let mut seen : List (String × Bool) := []
  for _ in [0:12] do
    a := LeanJSWorkers.emitEntries a
    let net := a.page.host.web.net
    if net.outbox.isEmpty then break
    a := { a with page := LeanJSWorkers.setNet a.page { net with outbox := #[] } }
    seen := seen ++ net.outbox.toList.map fun w => (w.url, w.resolve)
    let answers := net.outbox.map fun w =>
      let r : Net.PageFetch.Answer :=
        if w.resolve then { addresses := ["93.184.215.14"] }
        else if w.url.endsWith "/worker.js" then
          { status := 302, headers := [("Location", "/new/entry.js")] }
        else if w.url.endsWith "/new/entry.js" then
          {
            status := 200
            url := w.url
            headers := [("content-type", "text/javascript")]
            body := ("importScripts('lib.js'); onmessage = ev => { importScripts('runtime.js');" ++
              "fetch('data').then(r => r.text()).then(t => " ++
              "postMessage([typeof document, location.pathname, ev.data, t, libValue, runtimeValue].join(':'))); };").toUTF8 }
        else if w.url.endsWith "/new/lib.js" then
          { status := 200, headers := [("content-type", "text/javascript")], body := "var libValue = 'lib';".toUTF8 }
        else if w.url.endsWith "/new/runtime.js" then
          { status := 200, headers := [("content-type", "text/javascript")], body := "var runtimeValue = 'runtime';".toUTF8 }
        else { status := 200, url := w.url, headers := [("content-type", "text/plain")], body := "reply".toUTF8 }
      (w.id, r)
    let (a', rest) := LeanJSWorkers.giveEntries a answers
    let (a', _) := LeanJSWorkers.giveNet a' rest
    a := (e.settle (LeanJSWorkers.pump a') 1000 100000 LeanJSWorkers.Agents.waits).1
  return (a.page.logs.toList, seen, a.w.entries.size + a.w.importTransfers.size + a.w.routes.size)

#guard match runNativeEntry with
  | .ok (logs, seen, left) =>
    logs == ["undefined:/new/entry.js:hello:reply:lib:runtime"] &&
    seen.filter (!·.2) == [("https://a.test/worker.js", false), ("https://a.test/new/entry.js", false),
      ("https://a.test/new/lib.js", false), ("https://a.test/new/runtime.js", false), ("https://a.test/new/data", false)] &&
    seen.all (!·.1.endsWith "/abandoned.js") && left == 0
  | .error _ => false

/-- A second worker receives its own response policies. A script already fetched for a
different worker must never get into this realm through the shared entry table. -/
def runNativeImportSeparation : Except String (List String × List String) := do
  let base ← LeanJS.prepareSource
  let dom := DOM.parseHtmlDocument
    ("<script>const first = new Worker('/cached.js'); first.onmessage = () => {" ++
      "const second = new Worker('/confined.js'); second.onmessage = ev => console.log(ev.data);" ++
      "};</script>")
  let s := LeanJS.start base dom "https://a.test/page" (scriptsOf dom) { network := true } {}
    { instructionsPerMs := 1000000000000 }
  let e := LeanJSWorkers.engine
  let mut a : LeanJSWorkers.Agents := LeanJSWorkers.pump { page := s, base := some base }
  let mut seen : List String := []
  for _ in [0:8] do
    a := LeanJSWorkers.emitEntries a
    let net := a.page.host.web.net
    if net.outbox.isEmpty then break
    a := { a with page := LeanJSWorkers.setNet a.page { net with outbox := #[] } }
    seen := seen ++ (net.outbox.filter (!·.resolve)).toList.map (·.url)
    let answers := net.outbox.map fun w =>
      let r : Net.PageFetch.Answer :=
        if w.resolve then { addresses := ["93.184.215.14"] }
        else if w.url.endsWith "/cached.js" then
          { status := 200, headers := [("content-type", "text/javascript")], body := "postMessage('cached');".toUTF8 }
        else
          {
            status := 200
            headers := [("content-type", "text/javascript"), ("content-security-policy", "script-src 'none'")]
            body := ("try { importScripts('/cached.js'); postMessage('cache bypass'); }" ++
              "catch (error) { postMessage('isolated:' + error.name); }").toUTF8 }
      (w.id, r)
    let (a', _) := LeanJSWorkers.giveEntries a answers
    a := (e.settle (LeanJSWorkers.emitEntries a') 1000 100000 LeanJSWorkers.Agents.waits).1
  return (a.page.logs.toList, seen)

#guard match runNativeImportSeparation with
  | .ok (logs, seen) =>
    logs == ["isolated:NetworkError"] && seen == ["https://a.test/cached.js", "https://a.test/confined.js"]
  | .error _ => false

end L4Factoidal.WasmVM.Tests.LeanJSWorkers
