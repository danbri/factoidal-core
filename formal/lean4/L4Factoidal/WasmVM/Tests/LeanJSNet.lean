import L4Factoidal.WasmVM.Hosts.LeanJS
import L4Factoidal.DOM.OfHtml

/-!
# XMLHttpRequest on BubblePopJS

`Net.Xhr` and the glue of `prelude.js`, checked at build time: a page's request is asked of the
embedder, the answer arrives as a task, and the events, state and text are the standard's.
A cross-origin answer without CORS is not visible; a local target from a public page never reaches
the embedder; `abort` and `timeout` give their events; and a host that did not turn the
network on has no `XMLHttpRequest` at all.
-/
namespace L4Factoidal.WasmVM.Tests.LeanJSNet
open L4Factoidal L4Factoidal.WasmVM.Hosts L4Factoidal.Net.PageFetch

def scriptsOf (dom : DOM.Dom) : Array (Nat × String) :=
  ((dom.treeOrder 0).toList.filter fun k => DOM.Dom.isHtmlElement (dom.get k) "script").toArray.map
    fun k => (k, (dom.textContent k).getD "")

def startPage (src : String) (network : Bool := true) (url : String := "http://a.test/p.html") : Except String LeanJS.Session := do
  let base ← LeanJS.prepareSource
  let dom := DOM.parseHtmlDocument ("<!doctype html><script>" ++ src ++ "</script>")
  return LeanJS.start base dom url (scriptsOf dom) { network } {} { instructionsPerMs := 1000000000000 }

/-- A public address the test resolver gives every name (`Wire.resolve`). -/
def publicAddr : String := "93.184.215.14"

/-- Give every waiting request of the page's outbox its answer, then run the loop. A
resolve-only request (the page is not local) is answered with `publicAddr` (or with what
`a` gives when it lists addresses), and the request it was for is answered next. -/
def answerAll (s : LeanJS.Session) (a : Wire → Answer) : LeanJS.Session := Id.run do
  let e := LeanJS.engine
  let mut net := s.host.web.net
  let mut loop := s.host.loop
  for _ in [0:8] do
    let wires := net.outbox
    if wires.isEmpty then break
    net := { net with outbox := #[] }
    for w in wires do
      let ans := if w.resolve then (let r := a w; if r.addresses.isEmpty then { addresses := [publicAddr] } else r) else a w
      let (n', cb) := Net.Xhr.give net w.id ans
      net := n'
      if let some c := cb then loop := loop.queueTask .networking c
  let s := s.setHost { s.host with web := { s.host.web with net }, loop }
  return (e.settle s 1000).1

def logOf (s : LeanJS.Session) : List String := s.host.dom.logs.toList

/-- A page script that logs each event of one XHR by name and readyState. -/
def track : String :=
  "const x = new XMLHttpRequest(); const log = (m) => console.log(m);" ++
  "x.onreadystatechange = () => log('rs ' + x.readyState);" ++
  "for (const t of ['loadstart','progress','load','loadend','error','abort','timeout'])" ++
  "  x.addEventListener(t, e => log(t + ' ' + e.loaded + ' ' + x.readyState + ' ' + x.status));"

def sameOriginText : Except String (List String) := do
  let s ← startPage (track ++ "x.open('GET','/d.txt');x.send();x.onload=()=>log(x.responseText+'|'+x.getResponseHeader('X-Y')+'|'+x.getAllResponseHeaders()+'|'+x.responseURL);")
  let s := answerAll s fun w =>
    { status := 200, statusText := "OK", headers := [("Content-Type", "text/plain; charset=utf-8"), ("X-Y", "z")], body := "héllo".toUTF8, url := w.url }
  return logOf s

#guard sameOriginText == .ok ["rs 1", "loadstart 0 1 0", "rs 2", "rs 3", "progress 6 3 200", "rs 4",
  "load 6 4 200", "héllo|z|content-type: text/plain; charset=utf-8\r\nx-y: z\r\n|http://a.test/d.txt", "loadend 6 4 200"]

-- A cross-origin answer with no CORS header: error, and the page reads nothing.
def crossNoCors : Except String (List String) := do
  let s ← startPage (track ++ "x.open('GET','http://b.test/secret');x.send();x.onloadend=()=>log('['+x.responseText+x.status+']');")
  let s := answerAll s fun _ => { status := 200, body := "secret".toUTF8 }
  return logOf s

#guard crossNoCors == .ok ["rs 1", "loadstart 0 1 0", "rs 4", "error 0 4 0", "loadend 0 4 0", "[0]"]

-- With `Access-Control-Allow-Origin` it is read, and only safelisted fields.
def crossCors : Except String (List String) := do
  let s ← startPage ("const x = new XMLHttpRequest();x.open('GET','http://b.test/d');x.send();x.onload=()=>console.log(x.responseText,x.getResponseHeader('X-Y'));")
  let s := answerAll s fun _ => { status := 200, headers := [("access-control-allow-origin", "http://a.test"), ("x-y", "1")], body := "ok".toUTF8 }
  return logOf s

#guard crossCors == .ok ["ok null"]

-- A public page cannot name a local target: nothing reaches the embedder.
def localRefused : Except String (Nat × List String) := do
  let s ← startPage ("const x = new XMLHttpRequest();x.open('GET','http://127.0.0.1:8000/x');x.send();console.log('sent');x.onerror=()=>console.log('err',x.status);x.onload=()=>console.log('LOADED');")
  let wires := s.host.web.net.outbox.size
  let s := (LeanJS.engine.settle s 1000).1
  return (wires, logOf s)

#guard localRefused == .ok (0, ["sent", "err 0"])

-- abort() during send, and a `timeout` that fires before any answer.
def abortFlow : Except String (List String) := do
  let s ← startPage (track ++ "x.open('GET','/x');x.send();x.abort();log('after '+x.readyState);")
  return logOf s

#guard abortFlow == .ok ["rs 1", "loadstart 0 1 0", "rs 4", "abort 0 4 0", "loadend 0 4 0", "after 0"]

def timeoutFlow : Except String (List String) := do
  let s ← startPage (track ++ "x.open('GET','/x');x.timeout=500;x.send();")
  let e := LeanJS.engine
  let s := (e.advance s ((e.loop s).clock + 600)).1
  return logOf s

#guard timeoutFlow == .ok ["rs 1", "loadstart 0 1 0", "rs 4", "timeout 0 4 0", "loadend 0 4 0"]

-- Errors: forbidden method, forbidden header silently dropped.
def errors : Except String (List String) := do
  let s ← startPage ("const x = new XMLHttpRequest();try{x.open('TRACE','/x')}catch(e){console.log(e.name)}" ++
    "x.open('GET','/x');x.setRequestHeader('Cookie','a=1');x.setRequestHeader('X-A','1');try{x.setRequestHeader('X-A','a\\nb')}catch(e){console.log(e.name)}x.send();")
  return logOf s

#guard errors == .ok ["SecurityError", "SyntaxError"]

-- Sync: the first run stops and asks; the run again with the answer goes through.
def syncFlow : Except String (Option String × List String) := do
  let base ← LeanJS.prepareSource
  let src := "const x = new XMLHttpRequest(); x.open('GET','/s', false); x.onload=()=>console.log('load',x.status,x.responseText); x.send(); console.log('after',x.readyState);"
  let dom := DOM.parseHtmlDocument ("<!doctype html><script>" ++ src ++ "</script>")
  let s0 := LeanJS.start base dom "http://a.test/p.html" (scriptsOf dom) { network := true, syncOk := true } {} { instructionsPerMs := 1000000000000 }
  let wanted := s0.host.web.net.syncWanted.map fun w => (w.url, w.resolve)
  let r : Answer := { addresses := [publicAddr] }
  let s1 := LeanJS.start base dom "http://a.test/p.html" (scriptsOf dom) { network := true, syncOk := true, syncAnswers := #[r] } {} { instructionsPerMs := 1000000000000 }
  let wanted2 := s1.host.web.net.syncWanted.map fun w => (w.url, w.address)
  let a : Answer := { status := 200, statusText := "OK", body := "sync".toUTF8 }
  let s2 := LeanJS.start base dom "http://a.test/p.html" (scriptsOf dom) { network := true, syncOk := true, syncAnswers := #[r, a] } {} { instructionsPerMs := 1000000000000 }
  return (wanted.map (fun (u, b) => s!"{u} {b}"), [(wanted2.map fun (u, ad) => s!"{u} {ad}").getD ""] ++ logOf s2)

-- the page is not local: the name is resolved first (one sync answer), then the request goes to
-- the pinned address (the second)
#guard syncFlow == .ok (some "http://a.test/s true", ["http://a.test/s 93.184.215.14", "load 200 sync", "after 4"])

-- DNS rebinding: a public name that resolves to a loopback address is refused; the page
-- sees a network error and the request never goes out.
def rebind : Except String (List String × Nat) := do
  let s ← startPage ("const x = new XMLHttpRequest();x.open('GET','http://b.test/x');x.onerror=()=>console.log('err',x.status);x.onload=()=>console.log('LOADED');x.send();")
  let mut sent := 0
  let s := answerAll s fun w => if w.resolve then { addresses := ["93.184.215.14", "127.0.0.1"] } else { status := 200, body := "secret".toUTF8 }
  sent := s.host.web.net.outbox.size
  return (logOf s, sent)

#guard rebind == .ok (["err 0"], 0)

-- A page the host loaded from a local address (`pageAddress`) resolves nothing.
def localPage : Except String (Bool × Bool) := do
  let base ← LeanJS.prepareSource
  let dom := DOM.parseHtmlDocument "<!doctype html><script>const x = new XMLHttpRequest();x.open('GET','/d');x.send();</script>"
  let s := LeanJS.start base dom "http://a.test/p.html" (scriptsOf dom) { network := true, pageAddress := "127.0.0.1" } {} { instructionsPerMs := 1000000000000 }
  let w := s.host.web.net.outbox[0]?
  return ((w.map (·.resolve)).getD true, (w.map (·.address.isEmpty)).getD false)

#guard localPage == .ok (false, true)

-- fetch: same core, the promise resolves with the body.
def fetchFlow : Except String (List String) := do
  let s ← startPage ("fetch('/d').then(r=>r.text().then(t=>console.log(r.status,r.ok,r.headers.get('X-Y'),t)));")
  let s := answerAll s fun _ => { status := 200, statusText := "OK", headers := [("X-Y", "z")], body := "ok".toUTF8 }
  return logOf s

#guard fetchFlow == .ok ["200 true z ok"]

-- fetch: a cross-origin answer with no CORS rejects, and nothing reaches the page.
def fetchRefused : Except String (List String) := do
  let s ← startPage ("fetch('http://b.test/x').then(r=>console.log('resolved'),e=>console.log(e.name));")
  let s := answerAll s fun _ => { status := 200, body := "secret".toUTF8 }
  return logOf s

#guard fetchRefused == .ok ["TypeError"]

-- Off when the embedder does not turn it on: no such global.
def off : Except String (List String) := do
  let s ← startPage "console.log(typeof XMLHttpRequest);" false
  return logOf s

#guard off == .ok ["undefined"]

-- `import()` in a page (https://github.com/danbri/factoidal-core/issues/1170): the module is an
-- element request of the page, its answer a task; the graph is linked and evaluated, the promise
-- settled with the namespace or the error (`LeanJS.Session.serveModules`).

/-- `answerAll` again while requests wait: a module graph asks for its imports after each answer. -/
def answerRounds (s : LeanJS.Session) (a : Wire → Answer) (n : Nat := 6) : LeanJS.Session := Id.run do
  let mut s := s
  for _ in [0:n] do
    s := answerAll s a
  return s

/-- A server of JavaScript modules by path; another path is 404. -/
def modules (files : List (String × String)) (w : Wire) : Answer :=
  match files.find? (fun (p, _) => w.url.endsWith p) with
  | some (_, src) => { status := 200, headers := [("Content-Type", "text/javascript")], body := src.toUTF8, url := w.url }
  | none => { status := 404, headers := [("Content-Type", "text/plain")], body := "no".toUTF8, url := w.url }

def importLog (src : String) (files : List (String × String)) : Except String (List String) := do
  let s ← startPage src
  return logOf (answerRounds s (modules files))

def dynImport : Except String (List String) :=
  importLog "import('/m.mjs').then(m => console.log('ok ' + m.x), e => console.log(e.name + ': ' + e.message));"
    [("/m.mjs", "export const x = 1;")]

#guard dynImport == .ok ["ok 1"]

-- A static import of the module, resolved against its URL; the shared module is evaluated once.
#guard importLog ("Promise.all([import('/a/m.mjs'), import('./a/n.mjs')]).then(([m, n]) => console.log(m.y, n.z, globalThis.count)," ++
    "e => console.log(e.name + ': ' + e.message));")
    [("/a/m.mjs", "import { x } from './dep.mjs'; export const y = x + 1;"),
     ("/a/n.mjs", "import { x } from '../a/dep.mjs'; export const z = x + 2;"),
     ("/a/dep.mjs", "globalThis.count = (globalThis.count || 0) + 1; export const x = 10;")] ==
  .ok ["11 12 1"]

-- A module that is not there, one that does not parse, one that throws, a bare specifier.
#guard importLog "import('/none.mjs').catch(e => console.log(e.name));" [] == .ok ["TypeError"]
#guard importLog "import('/bad.mjs').catch(e => console.log(e.name));" [("/bad.mjs", "export let = ;")] == .ok ["SyntaxError"]
#guard importLog "import('/t.mjs').catch(e => console.log(e.message));" [("/t.mjs", "throw new Error('boom');")] == .ok ["boom"]
#guard importLog "import('lib').catch(e => console.log(e.name));" [] == .ok ["TypeError"]

-- A module served as `text/plain` is not run.
#guard (do
    let s ← startPage "import('/p.mjs').catch(e => console.log(e.name));"
    return logOf (answerRounds s fun w => { status := 200, headers := [("Content-Type", "text/plain")], body := "globalThis.ran = 1;".toUTF8, url := w.url })) ==
  .ok ["TypeError"]

-- Top-level `await` in the imported module: the promise waits for its evaluation.
#guard importLog "import('/w.mjs').then(m => console.log(m.v));"
    [("/w.mjs", "export const v = await Promise.resolve(7);")] == .ok ["7"]

-- `Intl` (https://github.com/danbri/factoidal-core/issues/505): the language tag foundation is
-- there (getCanonicalLocales, Locale, supportedValuesOf, in Lean: `Intl.Tag`); the formatters
-- (NumberFormat, DateTimeFormat and the others) are not yet. Observable Plot calls
-- `new Intl.NumberFormat("en-US")` when its module loads, so the Hub's Rendering scores page
-- still loads no Plot module (https://github.com/danbri/factoidal-core/issues/1161).
def noIntl : Except String (List String) := do
  let s ← startPage ("console.log(typeof Intl, Intl.getCanonicalLocales('EN-us')[0], new Intl.Locale('en').maximize().toString(), " ++
    "typeof Intl.NumberFormat);")
  return logOf s

#guard noIntl == .ok ["object en-US en-Latn-US undefined"]

end L4Factoidal.WasmVM.Tests.LeanJSNet
