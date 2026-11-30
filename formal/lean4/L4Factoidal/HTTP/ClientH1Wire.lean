import L4Factoidal.HTTP.ClientH1
import L4Factoidal.JSON.Parser
import L4Factoidal.JSON.Serialize
import L4Factoidal.Net.PageFetch

/-!
# Native HTTP/1.1 wire adapter

Maps the engine's existing JSON wire into the typed HTTP/1.1 client and
returns reply metadata and raw bytes separately. Builds for the native
C boundary. DNS, socket and TLS effects run outside Lean.
-/

namespace L4Factoidal.HTTP.ClientH1Wire

open Std.Http
open L4Factoidal JSON
abbrev Wire := Net.PageFetch.Wire

private def errorJson (reason : String) : Json := .object [("error", .string reason)]
private def num (value : Nat) : Json := .number (toString value)

private def requireSome (value : Option α) (error : String) : Except String α :=
  value.elim (.error error) .ok

private def textField (request : Json) (key : String) : Except String String :=
  match request.field? key with
  | some (.string value) => .ok value
  | _ => .error s!"HTTP wire has no {key} text field"

private def natField (request : Json) (key : String) : Except String Nat :=
  match request.field? key with
  | some (.number value) => requireSome value.toNat? s!"HTTP wire has no valid {key}"
  | _ => .error s!"HTTP wire has no {key} number field"

private def parseHeaders (request : Json) : Except String (List (String × String)) :=
  match request.field? "headers" with
  | some (.array fields) => fields.mapM fun field =>
    match field with
    | .array [.string name, .string value] => .ok (name, value)
    | _ => .error "invalid HTTP wire header"
  | _ => .error "HTTP wire has no headers array"

private def parseBody (request : Json) : Except String (Option ByteArray) :=
  match request.field? "bodyBase64" with
  | none => .ok none
  | some (.string encoded) =>
    if encoded.utf8ByteSize > ((16 * 1024 * 1024 + 2) / 3) * 4 then
      .error "HTTP wire request body exceeds the limit"
    else
      requireSome ((WHATWG.Base64.decode encoded).map some) "invalid HTTP wire body"
  | _ => .error "invalid HTTP wire body field"

private def parseWire (request : Json) : Except String Wire := do
  let id ← natField request "id"
  let method ← textField request "method"
  let url ← textField request "url"
  let headers ← parseHeaders request
  let body ← parseBody request
  let (address, port) ←
    if (request.field? "address").isSome then
      Prod.mk <$> textField request "address" <*> natField request "port"
    else pure ("", 0)
  pure {
    id, method, url, headers, body, address, port
    resolve := request.field? "resolve" == some (.bool true)
    tor := request.field? "tor" == some (.bool true)
  }

private def bareHost (name : String) : String :=
  if name.startsWith "[" then ((name.drop 1).dropEnd 1).toString else name

private def requestTargetText (url : WHATWG.URL.Url) : String :=
  url.pathname ++ (url.query.map ("?" ++ ·)).getD ""

private def requestTarget (url : WHATWG.URL.Url) : Except String RequestTarget :=
  let text := requestTargetText url
  match RequestTarget.parse? text with
  | some parsed =>
    if toString parsed = text then .ok parsed else .error "HTTP codec changed the origin-form target"
  | none => .error "invalid HTTP origin-form target"

/-- Kind: boundary theorem. Says: an admitted typed target serializes to the
path and query emitted by the URL engine, with its original percent escapes.
Does not say: that the codec accepts every percent-encoded target. -/
private theorem requestTarget_preserves_bytes (url : WHATWG.URL.Url) (target : RequestTarget)
    (ok : requestTarget url = .ok target) : toString target = requestTargetText url := by
  cases found : RequestTarget.parse? (requestTargetText url) with
  | none => simp [requestTarget, found] at ok
  | some value =>
    simp only [requestTarget, found] at ok
    split at ok
    · rename_i same
      cases ok
      exact same
    · contradiction

private def requestHead (wire : Wire) (url : WHATWG.URL.Url) : Except String Request.Head := do
  let method ← requireSome (Method.ofString? wire.method) "invalid HTTP method"
  let uri ← requestTarget url
  let mut headers ← requireSome (({} : Headers).insert? "Host" url.hostGetter) "invalid HTTP Host"
  for (name, value) in wire.headers do
    let typedName ← requireSome (Header.Name.ofString? name) "invalid HTTP header name"
    if typedName == .host then throw "HTTP policy wire supplied a Host header"
    headers ← requireSome (headers.insert? name value) "invalid HTTP header value"
  pure { method, uri, version := .v11, headers }

private def endpointAddress (wire : Wire) (host : String) (port : Nat) : Except String String :=
  if wire.address.isEmpty then
    if (Net.addr? host).isSome then .ok host else .error "HTTP wire has no Lean-selected IP address"
  else if wire.port == port && (Net.addr? wire.address).isSome then .ok wire.address
  else .error "HTTP wire has no matching Lean-selected endpoint"

/-- Kind: boundary theorem. Says: an admitted explicit pin selects exactly
the input address and effective port, independent of the authority name.
Does not say: that the caller actually opened the selected socket. -/
private theorem endpointAddress_uses_pin (wire : Wire) (host : String) (port : Nat)
    (nonempty : wire.address.isEmpty = false) (address : String)
    (ok : endpointAddress wire host port = .ok address) :
    address = wire.address ∧ port = wire.port := by
  unfold endpointAddress at ok
  simp only [nonempty, Bool.false_eq_true, ↓reduceIte] at ok
  split at ok
  · rename_i matched
    cases ok
    exact ⟨rfl, (beq_iff_eq.mp (Bool.and_eq_true_iff.mp matched).1).symm⟩
  · contradiction

structure Exchange where
  id : Nat
  client : ClientH1.Client

/-- Field order is part of the C marshalling contract. The optional next state
is owned by the result. readLimit is a small Nat, at most 64 KiB. -/
structure Reply where
  next : Option Exchange
  metadata : String
  bytes : ByteArray
  readLimit : Nat

private def reply (metadata : Json) (next : Option Exchange := none)
    (data : ByteArray := ByteArray.empty) : Reply :=
  ⟨next, metadata.toString, data, (next.map (·.client.readCapacity)).getD 0⟩

private def start (wire : Wire) (bodyLimit : Nat) : Except String Reply := do
  if wire.tor then throw "native HTTP/1.1 direct codec received a Tor wire"
  let url ← requireSome (WHATWG.URL.parseUrl wire.url) "invalid HTTP policy wire URL"
  if (url.scheme != "http" && url.scheme != "https") || url.includesCredentials ||
      url.hostname.isEmpty then throw "unsupported HTTP policy wire URL"
  let port ← requireSome (url.port.orElse fun _ => WHATWG.URL.defaultPort url.scheme)
    "HTTP policy wire has no port"
  if port == 0 || port > 65535 then throw "invalid HTTP policy wire port"
  let host := bareHost url.hostname
  if wire.resolve then
    return reply (.object [("state", .string "resolve"), ("id", num wire.id),
      ("host", .string host), ("port", num port)])
  let address ← endpointAddress wire host port
  let head ← requestHead wire url
  let limits : ClientH1.Limits := {maxWireBytes := 64 * 1024 * 1024, maxBodyBytes := bodyLimit}
  let (client, bytes) ← (ClientH1.start head (wire.body.getD ByteArray.empty) limits)
    |>.mapError (fun e => s!"HTTP/1.1 request: {reprStr e}")
  pure <| reply (.object [("state", .string "send"), ("id", num wire.id),
    ("address", .string address), ("port", num port), ("scheme", .string url.scheme),
    ("tlsName", .string host), ("readLimit", num client.readCapacity)])
    (some ⟨wire.id, client⟩) bytes

@[export web_http1_lean_start]
def startJson (raw : String) (bodyLimit : UInt32) : Reply :=
  let result : Except String Reply := do
    if raw.utf8ByteSize > 24 * 1024 * 1024 then throw "HTTP policy wire exceeds the limit"
    let request ← (JSON.parseJson raw).mapError toString
    let wire ← parseWire request
    start wire bodyLimit.toNat
  match result with
  | .ok answer => answer
  | .error error => reply (errorJson error)

private def answer (response : ClientH1.Response) : Net.PageFetch.Answer :=
  let head := response.head
  { status := head.status.toCode.toNat, statusText := head.status.reasonPhrase,
    headers := head.headers.toArray.toList.map (fun (name, value) => (name.value, toString value)),
    body := response.body }

@[export web_http1_lean_receive]
def receive (exchange : Exchange) (bytes : ByteArray) (eof : Bool) : Reply :=
  let id := exchange.id
  let progress := if eof then ClientH1.eof exchange.client else ClientH1.receive exchange.client bytes
  match progress with
  | .needBytes client =>
    reply (.object [("state", .string "needBytes"), ("id", num id),
      ("readLimit", num client.readCapacity)]) (some ⟨id, client⟩)
  | .failed error => reply (errorJson s!"HTTP/1.1 response: {reprStr error}")
  | .complete response =>
    let response := answer response
    reply (.object [("state", .string "complete"), ("id", num id),
      ("status", num response.status), ("statusText", .string response.statusText),
      ("headers", .array (response.headers.map fun (name, value) =>
        .array [.string name, .string value]))]) none response.body

#print axioms requestTarget_preserves_bytes
#print axioms endpointAddress_uses_pin

end L4Factoidal.HTTP.ClientH1Wire
