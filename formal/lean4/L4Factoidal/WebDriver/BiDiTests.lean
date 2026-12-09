/-
L4Factoidal.WebDriver.BiDiTests: the `#guard`s of `WebDriver.BiDi`, from `webdriver/tests/bidi/`
(errors, session, browsing_context). Apart from `BiDi.lean` so that their definitions are not
linked into the engine (`build-web-render.sh` links the import closure of `CORE`; this module is
built by the library root `L4Factoidal`).
-/
import L4Factoidal.WebDriver.BiDi

namespace L4Factoidal.WebDriver.BiDi
open L4Factoidal.JSON
/-! ## Tests -/

private def cfg : Gate.Config := { secret := "00112233445566778899aabbccddeeff", port := 4444 }
private def entropy : ByteArray := ByteArray.mk ((Array.range 16).map (·.toUInt8))
private def env : Env := {
  browser := { version := "0.36", socketBase := "ws://127.0.0.1:4444/00112233445566778899aabbccddeeff" },
  contexts := [{ id := "foafnaut-window-1", url := "about:blank", clientWindow := "foafnaut-window-1" }], entropy }
private def sid : String := "00010203-0405-0607-0809-0a0b0c0d0e0f"
/-- A classic session that asked for `webSocketUrl`, and its connection. -/
private def classic : Protocol.Server :=
  (Protocol.handle cfg env.browser {} { method := "POST", path := "/00112233445566778899aabbccddeeff/session", host := "127.0.0.1:4444", body := "{\"capabilities\":{\"alwaysMatch\":{\"webSocketUrl\":true}}}", entropy }).1
private def up (srv : Protocol.Server) (path : String) (origin : Option String := none) : Protocol.Server × State × Except Nat Conn :=
  connect cfg srv {} { path := "/00112233445566778899aabbccddeeff" ++ path, host := "127.0.0.1:4444", origin }
private def conn : Conn := { session := some sid }
private def send (srv : Protocol.Server) (st : State) (c : Conn) (text : String) : Protocol.Server × State × Conn × Outcome :=
  handle env srv st c (.text text)
private def msgOf : Outcome → Json
  | .reply m _ => m
  | .silent => .null
private def errorOf (o : Outcome) : String :=
  match (msgOf o).field? "error" with
  | some (.string e) => e
  | _ => ""
private def typeOf (o : Outcome) : String :=
  match (msgOf o).field? "type" with
  | some (.string e) => e
  | _ => ""
private def idOf (o : Outcome) : Json := ((msgOf o).field? "id").getD (.string "absent")
private def resultOf (o : Outcome) : Json := ((msgOf o).field? "result").getD .null
private def cmd (id : Nat) (method params : String) : String :=
  "{\"id\":" ++ toString id ++ ",\"method\":\"" ++ method ++ "\",\"params\":" ++ params ++ "}"
private def live : State := (connect cfg classic {} { path := "/00112233445566778899aabbccddeeff/session/" ++ sid, host := "127.0.0.1:4444" }).2.1
private def ask (method params : String) (st : State := live) : Protocol.Server × State × Conn × Outcome :=
  send classic st conn (cmd 1 method params)

-- webSocketUrl: the classic session's URL holds the secret and the session id
#guard (classic.session.bind fun s => (s.capabilities.find? (·.1 == "webSocketUrl")).map (·.2)) ==
  some (.string ("ws://127.0.0.1:4444/00112233445566778899aabbccddeeff/session/" ++ sid))
-- connect: the gate, then the resource
#guard (up classic ("/session/" ++ sid)).2.2.toOption == some conn
#guard (up {} "/session").2.2.toOption == some {}
#guard (up classic "/session/nope").2.2 == .error 404
#guard (up {} ("/session/" ++ sid)).2.2 == .error 404
#guard (up classic "/other").2.2 == .error 404
#guard (up classic ("/session/" ++ sid) (some "https://evil.example")).2.2 == .error 403
#guard (connect cfg classic {} { path := "/session/" ++ sid, host := "127.0.0.1:4444" }).2.2 == .error 403
#guard (connect cfg classic {} { path := "/00112233445566778899aabbccddeeff/session/" ++ sid, host := "evil.example:4444" }).2.2 == .error 403
-- refusals count in the gate shared with classic requests
#guard (connect cfg classic {} { path := "/session", host := "127.0.0.1:4444" }).1.gate.failures == 1
-- a classic session without webSocketUrl gets no connection
private def plain : Protocol.Server :=
  (Protocol.handle cfg env.browser {} { method := "POST", path := "/00112233445566778899aabbccddeeff/session", host := "127.0.0.1:4444", body := "{\"capabilities\":{}}", entropy }).1
#guard (up plain ("/session/" ++ sid)).2.2 == .error 404
-- bidi/errors/errors.py: unknown commands; message errors
#guard errorOf (ask "invalidmodule.somecommand" "{}").2.2.2 == "unknown command"
#guard errorOf (ask "session.wrongcommand" "{}").2.2.2 == "unknown command"
#guard idOf (ask "session.wrongcommand" "{}").2.2.2 == .number "1"
#guard errorOf (handle env classic live conn .binary).2.2.2 == "invalid argument"
#guard idOf (handle env classic live conn .binary).2.2.2 == .null
#guard errorOf (send classic live conn "not json").2.2.2 == "invalid argument"
#guard errorOf (send classic live conn "[1,2]").2.2.2 == "invalid argument"
#guard errorOf (send classic live conn "{\"id\":-1,\"method\":\"session.status\",\"params\":{}}").2.2.2 == "invalid argument"
#guard idOf (send classic live conn "{\"id\":-1,\"method\":\"session.status\",\"params\":{}}").2.2.2 == .null
#guard errorOf (send classic live conn "{\"id\":7,\"method\":\"session.status\"}").2.2.2 == "invalid argument"
#guard idOf (send classic live conn "{\"id\":7,\"method\":\"session.status\"}").2.2.2 == .number "7"
#guard errorOf (send classic live conn "{\"id\":7,\"method\":\"nope.nope\"}").2.2.2 == "unknown command"
#guard errorOf (send classic live conn "{\"id\":7,\"method\":\"session.status\",\"params\":[]}").2.2.2 == "invalid argument"
-- session.status
#guard typeOf (ask "session.status" "{}").2.2.2 == "success"
#guard resultOf (ask "session.status" "{}").2.2.2 == .object [("ready", .bool false), ("message", .string "a session is active")]
#guard resultOf (send {} {} {} (cmd 2 "session.status" "{}")).2.2.2 == .object [("ready", .bool true), ("message", .string "ready")]
-- no session: only the static commands
#guard errorOf (send {} {} {} (cmd 2 "browsingContext.getTree" "{}")).2.2.2 == "invalid session id"
#guard errorOf (send {} {} {} (cmd 2 "session.subscribe" "{\"events\":[\"log\"]}")).2.2.2 == "invalid session id"
-- a connection whose session ended gets no answer
#guard match (send {} {} conn (cmd 2 "session.status" "{}")).2.2.2 with | .silent => true | _ => false
-- session.new on a BiDi-only connection
private def made : Protocol.Server × State × Conn × Outcome := send {} {} {} (cmd 3 "session.new" "{\"capabilities\":{}}")
#guard typeOf made.2.2.2 == "success"
#guard made.2.2.1 == conn
#guard (made.1.session.map (·.http)) == some false
#guard ((resultOf made.2.2.2).field? "sessionId") == some (.string sid)
#guard errorOf (send made.1 made.2.1 made.2.2.1 (cmd 4 "session.new" "{\"capabilities\":{}}")).2.2.2 == "session not created"
#guard errorOf (send classic {} {} (cmd 4 "session.new" "{\"capabilities\":{}}")).2.2.2 == "session not created"
#guard errorOf (send {} {} {} (cmd 4 "session.new" "{}")).2.2.2 == "invalid argument"
#guard errorOf (send {} {} {} (cmd 4 "session.new" "{\"capabilities\":{\"alwaysMatch\":{\"browserName\":\"other\"}}}")).2.2.2 == "session not created"
#guard typeOf (send made.1 made.2.1 made.2.2.1 (cmd 5 "browsingContext.getTree" "{}")).2.2.2 == "success"
-- session.end
#guard (ask "session.end" "{}").1.session.isNone
#guard (match (ask "session.end" "{}").2.2.2 with | .reply _ e => e == .close | _ => false)
#guard resultOf (ask "session.end" "{}").2.2.2 == .object []
-- session.subscribe (bidi/session/subscribe/invalid.py)
private def subErr (params : String) : String := errorOf (ask "session.subscribe" params).2.2.2
#guard subErr "{}" == "invalid argument"
#guard subErr "{\"events\":null}" == "invalid argument" && subErr "{\"events\":true}" == "invalid argument"
#guard subErr "{\"events\":\"foo\"}" == "invalid argument" && subErr "{\"events\":{}}" == "invalid argument"
#guard subErr "{\"events\":[]}" == "invalid argument"
#guard subErr "{\"events\":[null]}" == "invalid argument" && subErr "{\"events\":[[]]}" == "invalid argument"
#guard subErr "{\"events\":[\"\"]}" == "invalid argument" && subErr "{\"events\":[\"foo\"]}" == "invalid argument"
#guard subErr "{\"events\":[\"foo.bar\"]}" == "invalid argument" && subErr "{\"events\":[\"log.invalidEvent\"]}" == "invalid argument"
#guard subErr "{\"events\":[\"log.entryAdded\",\"some.invalidEvent\"]}" == "invalid argument"
#guard (ask "session.subscribe" "{\"events\":[\"log.entryAdded\",\"some.invalidEvent\"]}").2.1 == live
#guard subErr "{\"events\":[\"log.entryAdded\"],\"contexts\":[]}" == "invalid argument"
#guard subErr "{\"events\":[\"log.entryAdded\"],\"contexts\":\"foo\"}" == "invalid argument"
#guard subErr "{\"events\":[\"log.entryAdded\"],\"contexts\":[42]}" == "invalid argument"
#guard subErr "{\"events\":[\"log.entryAdded\"],\"contexts\":[\"foo\"]}" == "no such frame"
#guard subErr "{\"events\":[\"log.entryAdded\"],\"contexts\":[\"foafnaut-window-1\",\"foo\"]}" == "no such frame"
#guard subErr "{\"events\":[\"browsingContext.load\"],\"userContexts\":[]}" == "invalid argument"
#guard subErr "{\"events\":[\"browsingContext.load\"],\"userContexts\":[\"foo\"]}" == "no such user context"
#guard subErr "{\"events\":[\"browsingContext.load\"],\"userContexts\":[\"default\"],\"contexts\":[\"foafnaut-window-1\"]}" == "invalid argument"
private def subbed : Protocol.Server × State × Conn × Outcome := ask "session.subscribe" "{\"events\":[\"log\"]}"
#guard ((resultOf subbed.2.2.2).field? "subscription") == some (.string "00010203-0405-4607-8809-0a0b0c0d0e0f")
#guard (subbed.2.1.session.map fun s => subscribed s "log.entryAdded" "foafnaut-window-1") == some true
#guard (subbed.2.1.session.map fun s => subscribed s "browsingContext.load" "foafnaut-window-1") == some false
-- session.unsubscribe (bidi/session/unsubscribe/invalid.py)
private def unsubErr (st : State) (params : String) : String := errorOf (ask "session.unsubscribe" params st).2.2.2
#guard unsubErr live "{}" == "invalid argument"
#guard unsubErr live "{\"events\":[]}" == "invalid argument" && unsubErr live "{\"events\":[\"foo.bar\"]}" == "invalid argument"
#guard unsubErr live "{\"events\":[\"log.entryAdded\"]}" == "invalid argument"
#guard unsubErr subbed.2.1 "{\"events\":[\"log.entryAdded\",\"some.invalidEvent\"]}" == "invalid argument"
#guard unsubErr live "{\"subscriptions\":[\"\"]}" == "invalid argument"
#guard unsubErr live "{\"subscriptions\":[\"12345678-1234-5678-1234-567812345678\"]}" == "invalid argument"
#guard unsubErr live "{\"subscriptions\":\"foo\"}" == "invalid argument" && unsubErr live "{\"subscriptions\":[42]}" == "invalid argument"
#guard ((ask "session.unsubscribe" "{\"subscriptions\":[\"00010203-0405-4607-8809-0a0b0c0d0e0f\"]}" subbed.2.1).2.1.session.map (·.subscriptions)) == some []
#guard ((ask "session.unsubscribe" "{\"events\":[\"log.entryAdded\"]}" subbed.2.1).2.1.session.map (·.subscriptions)) == some []
-- by events: one event out of a module, then the module is refused
private def bc : State := (ask "session.subscribe" "{\"events\":[\"browsingContext\"]}").2.1
private def bc1 : State := (ask "session.unsubscribe" "{\"events\":[\"browsingContext.domContentLoaded\"]}" bc).2.1
#guard (bc1.session.map fun s => subscribed s "browsingContext.domContentLoaded" "x") == some false
#guard (bc1.session.map fun s => subscribed s "browsingContext.load" "x") == some true
#guard unsubErr bc1 "{\"events\":[\"browsingContext\"]}" == "invalid argument"
-- an event subscribed for one context is not unsubscribed globally
private def perCtx : State := (ask "session.subscribe" "{\"events\":[\"log.entryAdded\"],\"contexts\":[\"foafnaut-window-1\"]}").2.1
#guard unsubErr perCtx "{\"events\":[\"log.entryAdded\"]}" == "invalid argument"
-- browsingContext.getTree (bidi/browsing_context/get_tree)
private def treeErr (params : String) : String := errorOf (ask "browsingContext.getTree" params).2.2.2
#guard treeErr "{\"maxDepth\":false}" == "invalid argument" && treeErr "{\"maxDepth\":\"foo\"}" == "invalid argument"
#guard treeErr "{\"maxDepth\":-1}" == "invalid argument" && treeErr "{\"maxDepth\":1.1}" == "invalid argument"
#guard treeErr "{\"maxDepth\":9007199254740992}" == "invalid argument"
#guard treeErr "{\"root\":false}" == "invalid argument" && treeErr "{\"root\":42}" == "invalid argument"
#guard treeErr "{\"root\":\"foo\"}" == "no such frame"
#guard resultOf (ask "browsingContext.getTree" "{}").2.2.2 == .object [("contexts", .array [.object [("children", .array []),
  ("clientWindow", .string "foafnaut-window-1"), ("context", .string "foafnaut-window-1"), ("originalOpener", .null),
  ("parent", .null), ("url", .string "about:blank"), ("userContext", .string "default")]])]
#guard ((resultOf (ask "browsingContext.getTree" "{\"maxDepth\":0}").2.2.2).field? "contexts") ==
  some (.array [info (some 0) env.contexts.head!])
#guard ((resultOf (ask "browsingContext.getTree" "{\"root\":\"foafnaut-window-1\"}").2.2.2).field? "contexts") ==
  some (.array [info none env.contexts.head!])
-- browsingContext.navigate (bidi/browsing_context/navigate/invalid.py)
private def navErr (params : String) : String := errorOf (ask "browsingContext.navigate" params).2.2.2
#guard navErr "{\"context\":null,\"url\":\"http://a.test/\"}" == "invalid argument"
#guard navErr "{\"context\":42,\"url\":\"http://a.test/\"}" == "invalid argument"
#guard navErr "{\"context\":\"\",\"url\":\"http://a.test/\"}" == "no such frame"
#guard navErr "{\"context\":\"somestring\",\"url\":\"http://a.test/\"}" == "no such frame"
#guard navErr "{\"context\":\"foafnaut-window-1\",\"url\":null}" == "invalid argument"
#guard navErr "{\"context\":\"foafnaut-window-1\",\"url\":\"1foo://\"}" == "invalid argument"
#guard navErr "{\"context\":\"foafnaut-window-1\",\"url\":\"http://foo bar\"}" == "invalid argument"
#guard navErr "{\"context\":\"foafnaut-window-1\",\"url\":\"http://localhost:-1\"}" == "invalid argument"
#guard navErr "{\"context\":\"foafnaut-window-1\",\"url\":\"http://:80\"}" == "invalid argument"
#guard navErr "{\"context\":\"foafnaut-window-1\",\"url\":\"/foo\"}" == "invalid argument"
#guard navErr "{\"context\":\"foafnaut-window-1\",\"url\":\"http://#foo\"}" == "invalid argument"
#guard navErr "{\"context\":\"foafnaut-window-1\",\"url\":\"http://a.test/\",\"wait\":false}" == "invalid argument"
#guard navErr "{\"context\":\"foafnaut-window-1\",\"url\":\"http://a.test/\",\"wait\":\"somestring\"}" == "invalid argument"
private def nav : Protocol.Server × State × Conn × Outcome :=
  ask "browsingContext.navigate" "{\"context\":\"foafnaut-window-1\",\"url\":\"http://a.test/x?y=1\",\"wait\":\"complete\"}"
#guard ((resultOf nav.2.2.2).field? "url") == some (.string "http://a.test/x?y=1")
#guard ((resultOf nav.2.2.2).field? "navigation") == some (.string "00010203-0405-4607-8809-0a0b0c0d0e0f")
#guard (match nav.2.2.2 with | .reply _ e => e == .navigate "foafnaut-window-1" "http://a.test/x?y=1" | _ => false)

-- browsingContext.create, close, activate and input.releaseActions (stage 2; 1203 item 2)
private def envNew : Env := { env with nextContext := "foafnaut-window-2" }
private def askNew (method params : String) : Outcome := (handle envNew classic live conn (.text (cmd 1 method params))).2.2.2
#guard resultOf (askNew "browsingContext.create" "{\"type\":\"tab\"}") ==
  .object [("context", .string "foafnaut-window-2"), ("userContext", .string "default")]
#guard (match askNew "browsingContext.create" "{\"type\":\"window\",\"background\":true}" with
  | .reply _ e => e == .create "foafnaut-window-2" true | _ => false)
#guard errorOf (askNew "browsingContext.create" "{\"type\":\"foo\"}") == "invalid argument"
#guard errorOf (askNew "browsingContext.create" "{\"type\":\"tab\",\"referenceContext\":\"nope\"}") == "no such frame"
#guard errorOf (askNew "browsingContext.create" "{\"type\":\"tab\",\"userContext\":\"nope\"}") == "no such user context"
#guard errorOf (askNew "browsingContext.create" "{\"type\":\"tab\",\"background\":1}") == "invalid argument"
#guard (match askNew "browsingContext.close" "{\"context\":\"foafnaut-window-1\"}" with
  | .reply _ e => e == .closeContext "foafnaut-window-1" | _ => false)
#guard errorOf (askNew "browsingContext.close" "{\"context\":\"nope\"}") == "no such frame"
#guard errorOf (askNew "browsingContext.close" "{\"context\":\"foafnaut-window-1\",\"promptUnload\":\"x\"}") == "invalid argument"
#guard (match askNew "browsingContext.activate" "{\"context\":\"foafnaut-window-1\"}" with
  | .reply _ e => e == .activate "foafnaut-window-1" | _ => false)
#guard (match askNew "input.releaseActions" "{\"context\":\"foafnaut-window-1\"}" with
  | .reply _ e => e == .release "foafnaut-window-1" | _ => false)
#guard errorOf (askNew "input.releaseActions" "{\"context\":1}") == "invalid argument"

/-! ## Expected failures (https://github.com/danbri/factoidal-core/issues/1203)

Each `#guard` below holds today's result, which the specification does not want. It fails when
the behaviour changes: then replace it with the right assertion and tick the issue's item. -/

-- 1203 item 3: a subscription is kept, but no command gives an event to send
#guard (match nav.2.2.2 with | .reply _ (.navigate _ _) => true | _ => false)
-- 1203 item 5: wait "none" gives the same effect as "complete" (the host waits for the load)
#guard (match (ask "browsingContext.navigate" "{\"context\":\"foafnaut-window-1\",\"url\":\"http://a.test/\",\"wait\":\"none\"}").2.2.2 with
  | .reply _ (.navigate _ _) => true | _ => false)

end L4Factoidal.WebDriver.BiDi
