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

/-- The native browser identifies itself without publishing platform or device data. -/
private def browserUserAgent : String := "Foafnaut (https://github.com/danbri/factoidal)"

private def withBrowserIdentity (headers : Headers) : Except String Headers :=
  if headers.contains .userAgent then .ok headers
  else (headers.insert .userAgent ·) <$>
    requireSome (Header.Value.ofString? browserUserAgent) "invalid browser User-Agent"

private theorem withBrowserIdentity_preserves_explicit (headers : Headers)
    (present : headers.contains .userAgent = true) :
    withBrowserIdentity headers = .ok headers := by
  simp [withBrowserIdentity, present]

/-- Add the policy wire's fields, in order, after `Host`. A `Host` field of the wire is refused. -/
private def addWireFields : List (String × String) → Headers → Except String Headers
  | [], headers => .ok headers
  | (name, value) :: rest, headers => do
    let typedName ← requireSome (Header.Name.ofString? name) "invalid HTTP header name"
    if typedName == .host then throw "HTTP policy wire supplied a Host header"
    addWireFields rest (← requireSome (headers.insert? name value) "invalid HTTP header value")

private def requestHead (wire : Wire) (url : WHATWG.URL.Url) : Except String Request.Head := do
  let method ← requireSome (Method.ofString? wire.method) "invalid HTTP method"
  let uri ← requestTarget url
  let host ← requireSome (Header.Value.ofString? url.hostGetter) "invalid HTTP Host"
  let headers ← addWireFields wire.headers (({} : Headers).insert .host host)
  pure { method, uri, version := .v11, headers := ← withBrowserIdentity headers }

/-! ### The Host field (RFC 9112 §3.2, issue 1480) -/

/-- The `Host` fields of a header list, in order. -/
def hostFields (headers : Headers) : List (Header.Name × Header.Value) :=
  headers.toList.filter (·.1 == Header.Name.host)

private theorem toList_insert (headers : Headers) (n : Header.Name) (v : Header.Value) :
    (headers.insert n v).toList = headers.toList ++ [(n, v)] := by
  simp [Headers.insert, Headers.toList, Std.Internal.IndexMultiMap.insert,
    Std.Internal.IndexMultiMap.toList]

private theorem insert?_fields (headers out : Headers) (name value : String)
    (h : headers.insert? name value = some out) :
    ∃ n v, Header.Name.ofString? name = some n ∧ out.toList = headers.toList ++ [(n, v)] := by
  unfold Headers.insert? at h
  cases hn : Header.Name.ofString? name with
  | none => simp [hn] at h
  | some n =>
    cases hv : Header.Value.ofString? value with
    | none => simp [hn, hv] at h
    | some v =>
      simp only [hn, hv, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      subst h
      exact ⟨n, v, rfl, toList_insert headers n v⟩

private theorem hostFields_insert_other (headers out : Headers) (name value : String) (n : Header.Name)
    (hn : Header.Name.ofString? name = some n) (hhost : (n == Header.Name.host) = false)
    (h : headers.insert? name value = some out) : hostFields out = hostFields headers := by
  obtain ⟨n', v, hn', hout⟩ := insert?_fields headers out name value h
  rw [hn] at hn'
  cases hn'
  simp [hostFields, hout, List.filter_append, hhost]

private theorem addWireFields_host (fields : List (String × String)) (headers out : Headers)
    (h : addWireFields fields headers = .ok out) : hostFields out = hostFields headers := by
  induction fields generalizing headers with
  | nil => simp only [addWireFields, Except.ok.injEq] at h; rw [h]
  | cons field rest ih =>
    obtain ⟨name, value⟩ := field
    simp only [addWireFields, requireSome] at h
    cases hn : Header.Name.ofString? name with
    | none => simp [hn, Option.elim, bind, Except.bind] at h
    | some n =>
      cases hhost : (n == Header.Name.host) with
      | true => simp [hn, hhost, Option.elim, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
      | false =>
        cases hi : headers.insert? name value with
        | none => simp [hn, hhost, hi, Option.elim, bind, Except.bind] at h
        | some next =>
          simp only [hn, hhost, hi, Option.elim, bind, Except.bind, Bool.false_eq_true, if_false] at h
          rw [ih next h, hostFields_insert_other headers next name value n hn hhost hi]

/-- Kind: security theorem (RFC 9112 §3.2; issue 1480). Says: a request head that the native
HTTP/1.1 wire builds has exactly one `Host` field, and its value is the codec's form
(`Header.Value.ofString?`) of the URL's host getter (WHATWG URL: host, then `:port` when the URL
names a port other than its scheme's default), that is, the authority of the target URI without
user information (a URL with user information is refused before this, `startWith`). A `Host`
field that the policy wire supplies is refused, so it cannot add a second one.
Does not say: that the codec's machine adds no `Host` field when it encodes (it adds
Content-Length and Connection), nor that the socket goes to that host (`endpointAddress`). -/
theorem requestHead_host (wire : Wire) (url : WHATWG.URL.Url) (head : Request.Head)
    (h : requestHead wire url = .ok head) :
    ∃ v, Header.Value.ofString? url.hostGetter = some v ∧
      hostFields head.headers = [(Header.Name.host, v)] := by
  simp only [requestHead, requireSome, Option.elim, bind, Except.bind] at h
  cases hm : Method.ofString? wire.method with
  | none => simp [hm] at h
  | some method =>
    simp only [hm] at h
    cases ht : requestTarget url with
    | error e => simp [ht] at h
    | ok uri =>
      simp only [ht] at h
      cases hv : Header.Value.ofString? url.hostGetter with
      | none => simp [hv] at h
      | some v =>
        simp only [hv] at h
        cases ha : addWireFields wire.headers (({} : Headers).insert .host v) with
        | error e => simp [ha] at h
        | ok headers =>
          simp only [ha] at h
          have hh : hostFields headers = [(Header.Name.host, v)] := by
            rw [addWireFields_host _ _ _ ha]
            simp [hostFields, toList_insert, show (∅ : Headers).toList = [] from rfl]
          refine ⟨v, rfl, ?_⟩
          cases hw : withBrowserIdentity headers with
          | error e => simp [hw] at h
          | ok final =>
            simp only [hw, pure, Except.pure, Except.ok.injEq] at h
            subst h
            show hostFields final = _
            unfold withBrowserIdentity at hw
            split at hw
            · simp only [Except.ok.injEq] at hw
              subst hw; exact hh
            · cases hu : Header.Value.ofString? browserUserAgent with
              | none => simp [hu, requireSome, Option.elim, Functor.map, Except.map] at hw
              | some ua =>
                simp only [hu, requireSome, Option.elim, Functor.map, Except.map, Except.ok.injEq] at hw
                subst hw
                unfold hostFields at hh ⊢
                rw [toList_insert, List.filter_append, hh]
                rfl

#guard Header.Name.ofString? "Host" == some .host
#guard Header.Name.ofString? "User-Agent" == some .userAgent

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
structure TransferReply (State : Type) where
  next : Option State
  metadata : String
  bytes : ByteArray
  readLimit : Nat

abbrev Reply := TransferReply Exchange

private inductive StreamCursor where
  | input (value : ClientH1.StreamInput)
  | drain (value : ClientH1.StreamDrain)

structure StreamExchange where
  id : Nat
  private cursor : StreamCursor

abbrev StreamReply := TransferReply StreamExchange

private def reply (metadata : Json) (next : Option State := none)
    (data : ByteArray := ByteArray.empty) (readLimit : Nat := 0) : TransferReply State :=
  ⟨next, metadata.toString, data, readLimit⟩

@[inline] private def startWith
    (create : Request.Head → ByteArray → ClientH1.Limits → Except ClientH1.Failure (Client × ByteArray))
    (capacity : Client → Nat) (wrap : Nat → Client → State)
    (wire : Wire) (bodyLimit : Nat) : Except String (TransferReply State) := do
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
  let (client, bytes) ← (create head (wire.body.getD ByteArray.empty) limits)
    |>.mapError (fun e => s!"HTTP/1.1 request: {reprStr e}")
  pure <| reply (.object [("state", .string "send"), ("id", num wire.id),
    ("address", .string address), ("port", num port), ("scheme", .string url.scheme),
    ("tlsName", .string host), ("readLimit", num (capacity client))])
    (some (wrap wire.id client)) bytes (capacity client)

/-- The typed request of a policy wire, for a codec that is chosen after the
connection opens (HTTP/2 after ALPN): the wire id, the URL scheme, the request
head (Host from the URL, the browser identity) and the body. The checks are
those of the HTTP/1.1 start. -/
def prepareRequest (raw : String) : Except String (Nat × String × Request.Head × ByteArray) := do
  if raw.utf8ByteSize > 24 * 1024 * 1024 then throw "HTTP policy wire exceeds the limit"
  let request ← (JSON.parseJson raw).mapError toString
  let wire ← parseWire request
  if wire.tor then throw "native HTTP direct codec received a Tor wire"
  let url ← requireSome (WHATWG.URL.parseUrl wire.url) "invalid HTTP policy wire URL"
  if (url.scheme != "http" && url.scheme != "https") || url.includesCredentials ||
      url.hostname.isEmpty then throw "unsupported HTTP policy wire URL"
  let head ← requestHead wire url
  pure (wire.id, url.scheme, head, wire.body.getD ByteArray.empty)

@[inline] private def startJsonWith (raw : String) (bodyLimit : UInt32)
    (start : Wire → Nat → Except String (TransferReply State)) : TransferReply State :=
  let result := do
    if raw.utf8ByteSize > 24 * 1024 * 1024 then throw "HTTP policy wire exceeds the limit"
    let request ← (JSON.parseJson raw).mapError toString
    let wire ← parseWire request
    start wire bodyLimit.toNat
  match result with
  | .ok answer => answer
  | .error error => reply (errorJson error)

@[export web_http1_lean_start]
def startJson (raw : String) (bodyLimit : UInt32) : Reply :=
  startJsonWith raw bodyLimit (startWith (fun request body limits => ClientH1.start request body limits)
    ClientH1.Client.readCapacity Exchange.mk)

@[export web_http1_lean_stream_start]
def startStreamJson (raw : String) (bodyLimit : UInt32) : StreamReply :=
  startJsonWith raw bodyLimit (startWith (fun request body limits => ClientH1.startStream request body limits)
    ClientH1.StreamInput.readCapacity
    (fun id input => ⟨id, .input input⟩))

def headJson (state : String) (id : Nat) (head : Std.Http.Response.Head) : Json :=
  .object [("state", .string state), ("id", num id),
    ("status", num head.status.toCode.toNat), ("statusText", .string head.status.reasonPhrase),
    ("headers", .array (head.headers.toArray.toList.map fun (name, value) =>
      .array [.string name.value, .string (toString value)]))]

@[export web_http1_lean_receive]
def receive (exchange : Exchange) (bytes : ByteArray) (eof : Bool) : Reply :=
  let id := exchange.id
  let progress := if eof then ClientH1.eof exchange.client else ClientH1.receive exchange.client bytes
  match progress with
  | .needBytes client =>
    reply (.object [("state", .string "needBytes"), ("id", num id),
      ("readLimit", num client.readCapacity)]) (some ⟨id, client⟩) ByteArray.empty client.readCapacity
  | .failed error => reply (errorJson s!"HTTP/1.1 response: {reprStr error}")
  | .complete response => reply (headJson "complete" id response.head) none response.body

private def streamReply (id : Nat) : ClientH1.StreamProgress → StreamReply
  | .needBytes input =>
    let limit := input.readCapacity
    reply (.object [("state", .string "needBytes"), ("id", num id), ("readLimit", num limit)])
      (some ⟨id, .input input⟩) ByteArray.empty limit
  | .headers head next => reply (headJson "headers" id head) (some ⟨id, .drain next⟩)
  | .body bytes next =>
    reply (.object [("state", .string "body"), ("id", num id)]) (some ⟨id, .drain next⟩) bytes
  | .complete => reply (.object [("state", .string "complete"), ("id", num id)])
  | .failed error => reply (errorJson s!"HTTP/1.1 response: {reprStr error}")

/-- Receive bytes (0), finish on EOF (1), or drain an outstanding effect (2).
The continuation is consumed even if the requested operation is out of order. -/
@[export web_http1_lean_stream_step]
def streamStep (exchange : StreamExchange) (bytes : ByteArray) (action : UInt32) : StreamReply :=
  let progress := match action.toNat, exchange.cursor with
    | 0, .input input => some (ClientH1.receiveStream input bytes)
    | 1, .input input => if bytes.isEmpty then some (ClientH1.eofStream input) else none
    | 2, .drain next => if bytes.isEmpty then some (ClientH1.resumeStream next) else none
    | _, _ => none
  match progress with
  | some progress => streamReply exchange.id progress
  | none => reply (errorJson "HTTP streaming operation is out of order or has unexpected bytes")

/-- A pending output must be drained before accepting another socket read. -/
theorem streaming_read_requires_input (id : Nat) (next : ClientH1.StreamDrain) (bytes : ByteArray) :
    (streamStep ⟨id, .drain next⟩ bytes 0).next = none := rfl

/-- The host can resume only an outstanding output effect. -/
theorem streaming_drain_requires_output (id : Nat) (input : ClientH1.StreamInput) (bytes : ByteArray) :
    (streamStep ⟨id, .input input⟩ bytes 2).next = none := rfl

#print axioms streaming_read_requires_input
#print axioms streaming_drain_requires_output
#print axioms requestTarget_preserves_bytes
#print axioms endpointAddress_uses_pin
#print axioms requestHead_host

end L4Factoidal.HTTP.ClientH1Wire
