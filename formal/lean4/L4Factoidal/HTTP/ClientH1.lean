import Std.Http.Protocol.H1

/-!
# Bounded HTTP/1.1 client exchange

An evaluation adapter for one direct HTTP exchange over an ordered byte stream.
The caller sends the request bytes from `start`, then calls `receive` for each
read or `eof` at stream close. Transport failure is separate from EOF.
The adapter uses the pinned Lean toolchain's `Std.Http.Protocol.H1` codec.
-/

namespace L4Factoidal.HTTP.ClientH1

open Std.Http Std.Http.Protocol.H1

/-- The response limits include all received wire bytes and the decoded body. -/
structure Limits where
  maxWireBytes : Nat := 32 * 1024 * 1024
  maxReadBytes : Nat := 64 * 1024
  maxBodyBytes : Nat := 16 * 1024 * 1024
  deriving Repr

inductive Failure where
  | invalidLimits
  | invalidRequest
  | readLimit
  | wireLimit
  | bodyLimit
  | stepLimit
  | truncated
  | upgrade
  | codec (error : Std.Http.Protocol.H1.Error)
  deriving Repr

structure Response where
  head : Std.Http.Response.Head
  body : ByteArray

structure Client where
  private mk ::
  private machine : Machine .sending
  private headOnly : Bool
  private limits : Limits
  private wireBudget : Nat
  private head : Option Std.Http.Response.Head := none
  private body : ByteArray := ByteArray.empty

/-- Maximum nonempty read the current adapter state will admit. Zero permits
only EOF or a zero-byte read. A transport may observe one additional byte to
distinguish EOF, but it must report an over-budget read as a failure. -/
def Client.readCapacity (client : Client) : Nat :=
  min client.wireBudget client.limits.maxReadBytes

inductive Progress where
  | needBytes (client : Client)
  | complete (response : Response)
  | failed (reason : Failure)

private def validLimits (limits : Limits) : Bool :=
  limits.maxReadBytes > 0 && limits.maxReadBytes ≤ 64 * 1024 &&
    limits.maxWireBytes > 0 && limits.maxWireBytes ≤ 64 * 1024 * 1024 &&
    limits.maxBodyBytes ≤ limits.maxWireBytes

private def validRequest (request : Request.Head) (body : ByteArray) : Bool :=
  let headers := request.headers
  let originForm := match request.uri with | .originForm .. => true | _ => false
  let singleHost := match headers.getAll? .host with
    | some #[host] => !(toString host).trimAscii.isEmpty
    | _ => false
  originForm && request.version == .v11 && request.method != .connect && singleHost &&
    body.size ≤ 16 * 1024 * 1024 && (request.method != .head || body.isEmpty) &&
    !headers.contains .contentLength && !headers.contains .transferEncoding &&
    !headers.contains .connection && !headers.contains .expect &&
    headers.size ≤ 100 && (toString request.method).utf8ByteSize ≤ 64 &&
    (toString request.uri).utf8ByteSize ≤ 8192 &&
    headers.toArray.foldl (fun bytes (name, value) =>
      bytes + name.value.utf8ByteSize + (toString value).utf8ByteSize + 4) 0 ≤ 65536 &&
    !(headers.toArray.any (fun (name, _) => name.value == "upgrade"))

/-- Serialize a typed origin-form request. Std supplies the byte Content-Length
and Connection: close. The caller retains authority selection and headers.
The server can answer using HTTP/1.1 or HTTP/1.0. -/
def start (request : Request.Head) (body : ByteArray) (limits : Limits := {}) :
    Except Failure (Client × ByteArray) := do
  if !validLimits limits then throw .invalidLimits
  if !validRequest request body then throw .invalidRequest
  let headOnly := request.method == .head
  let machine : Machine .sending := {
    config := {
      enableKeepAlive := false
      -- A HEAD length describes another response. The wrapper never reads a HEAD body.
      maxBodySize := if headOnly then 2 ^ 64 else limits.maxWireBytes
    }
  }
  let machine := machine.setKnownSize (.fixed body.size) |>.send request
  let machine := if body.isEmpty then machine else machine.sendData #[Chunk.ofByteArray body]
  let (machine, step) := machine.userClosedBody.step
  if let some error := machine.error then throw (.codec error)
  let bytes := step.output.toByteArray
  if bytes.isEmpty then throw .invalidRequest
  pure (⟨machine, headOnly, limits, limits.maxWireBytes, none, ByteArray.empty⟩, bytes)

private def headersFromEvents (events : Array (Event .sending)) :
    Except Failure (Option Std.Http.Response.Head × Bool) := do
  let mut head := none
  let mut interim := false
  for event in events do
    if let .endHeaders response := event then
      if response.status.toCode == 101 then throw .upgrade
      if response.status.isInformational then
        interim := true
      else
        head := some response
  pure (head, interim)

private def failed (atEof : Bool) (error : Std.Http.Protocol.H1.Error) : Progress :=
  if atEof && error == .connectionClosed then .failed .truncated else .failed (.codec error)

private def waiting (client : Client) (atEof : Bool) : Progress :=
  if atEof then .failed .truncated else .needBytes client

/-- Each recursive call handles a provisional head or emits a body chunk.
Fuel bounds adapter iterations even if a dependency reports unexpected progress. -/
private def pump : Nat → Client → Bool → Progress
  | 0, _, _ => .failed .stepLimit
  | fuel + 1, client, atEof =>
    let (machine, step) := client.machine.step
    if let some error := machine.error then failed atEof error
    else
      match headersFromEvents step.events with
      | .error error => .failed error
      | .ok (newHead, interim) =>
        let client := { client with machine, head := newHead.orElse fun _ => client.head }
        match client.head with
        | none => if interim then pump fuel client atEof else waiting client atEof
        | some head =>
          if client.headOnly then .complete ⟨head, ByteArray.empty⟩
          else
            let (machine, chunk) := machine.pullBody
            let client := { client with machine }
            if let some error := machine.error then failed atEof error
            else
              match chunk with
              | none => waiting client atEof
              | some chunk =>
                let bytes := chunk.chunk.data
                if client.body.size + bytes.size > client.limits.maxBodyBytes then .failed .bodyLimit
                else
                  let body := client.body ++ bytes
                  if chunk.final then .complete ⟨head, body⟩
                  else pump fuel {client with body} atEof

private def run (client : Client) (atEof : Bool) : Progress :=
  pump (client.machine.reader.remainingBytes + 2) client atEof

/-- Consume the budget before the codec sees the bytes. -/
private def charge (left maxRead count : Nat) : Except Failure Nat :=
  if count > maxRead then .error .readLimit
  else if count > left then .error .wireLimit
  else .ok (left - count)

/-- Handle one receive. An empty receive does not signal EOF. -/
def receive (client : Client) (bytes : ByteArray) : Progress :=
  match charge client.wireBudget client.limits.maxReadBytes bytes.size with
  | .error error => .failed error
  | .ok left =>
    if bytes.isEmpty then .needBytes client
    else run { client with wireBudget := left, machine := client.machine.feed bytes } false

/-- Finish the read side after stream close. A pending head, fixed-size
body or chunked response is a truncation, never a successful short body. -/
def eof (client : Client) : Progress :=
  run { client with machine := client.machine.noMoreInput } true

/-- Kind: resource bound. Says: a successful byte charge accounts for exactly
the accepted input and respects the per-read and remaining wire limits.
Does not say: that the codec parses or terminates on those bytes. -/
private theorem charge_exact (left maxRead count remaining : Nat)
    (h : charge left maxRead count = .ok remaining) :
    count ≤ maxRead ∧ count ≤ left ∧ remaining + count = left := by
  unfold charge at h
  split at h
  · contradiction
  split at h
  · contradiction
  next readOk wireOk =>
    cases h
    exact ⟨Nat.le_of_not_lt readOk, Nat.le_of_not_lt wireOk, Nat.sub_add_cancel (Nat.le_of_not_lt wireOk)⟩

/-- Kind: boundary theorem. Says: a read above the per-call limit is refused
before the imported HTTP codec can see it.
Does not say: that the socket producer obeys the allocation limit. -/
theorem receive_readLimit (client : Client) (bytes : ByteArray)
    (h : client.limits.maxReadBytes < bytes.size) : receive client bytes = .failed .readLimit := by
  simp [receive, charge, h]

/-- Kind: boundary theorem. Says: a read within the per-call limit and above
the remaining wire budget is refused before the imported codec can see it.
Does not say: how the imported codec uses admitted bytes. -/
theorem receive_wireLimit (client : Client) (bytes : ByteArray)
    (hRead : bytes.size ≤ client.limits.maxReadBytes) (hWire : client.wireBudget < bytes.size) :
    receive client bytes = .failed .wireLimit := by
  simp [receive, charge, Nat.not_lt.mpr hRead, hWire]

#print axioms charge_exact
#print axioms receive_readLimit
#print axioms receive_wireLimit


private def requestFor (method : Method) : Request.Head := {
  method, version := .v11, uri := RequestTarget.parse! "/fixture?ok=1"
  headers := ({} : Headers).insert! "Host" "fixture.example"
}

private def exchange (pieces : List ByteArray) (method : Method := .get) (limits : Limits := {})
    (endOfStream : Bool := false) : Progress :=
  match start (requestFor method) ByteArray.empty limits with
  | .error error => .failed error
  | .ok (client, _) =>
    let outcome : Progress := pieces.foldl (fun state bytes =>
      match state with | .needBytes pending => receive pending bytes | _ => state) (.needBytes client)
    match outcome with
    | .needBytes pending => if endOfStream then eof pending else outcome
    | _ => outcome

private def responseIs (progress : Progress) (code : UInt16) (data : ByteArray) : Bool :=
  match progress with
  | .complete response => response.head.status.toCode == code && response.body.data == data.data
  | _ => false

private def binary : ByteArray := ⟨#[0, 255, 195, 128]⟩

#guard
  match start (requestFor .post) binary with
  | .ok (_, wire) =>
    let bodyOffset := wire.size - binary.size
    let head := (String.fromUTF8? (wire.extract 0 bodyOffset)).getD ""
    head.startsWith "POST /fixture?ok=1 HTTP/1.1\r\n" &&
      head.toLower.contains "host: fixture.example\r\n" &&
      head.toLower.contains "content-length: 4\r\n" &&
      head.toLower.contains "connection: close\r\n" &&
      (wire.extract bodyOffset wire.size).data == binary.data
  | .error _ => false

#guard responseIs
  (exchange ["HTTP/1.1 200 OK\r\nContent-L".toUTF8,
    "ength: 4\r\n\r\n".toUTF8 ++ binary.extract 0 2, binary.extract 2 4]) 200 binary

#guard responseIs
  (exchange ["HTTP/1.1 103 Early Hints\r\nLink: </style.css>; rel=preload\r\n\r\n".toUTF8 ++
    "HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 204 No Content\r\n\r\n".toUTF8])
  204 ByteArray.empty

#guard responseIs
  (exchange ["HTTP/1.0 200 OK\r\n\r\n".toUTF8, binary] (endOfStream := true)) 200 binary

#guard responseIs
  (exchange ["HTTP/1.1 200 OK\r\nContent-Length: 2000000000\r\n\r\n".toUTF8] .head)
  200 ByteArray.empty

#guard responseIs
  (exchange ["HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2\r\n".toUTF8,
    binary.extract 0 2, "\r\n2\r\n".toUTF8 ++ binary.extract 2 4 ++ "\r\n0\r\n\r\n".toUTF8])
  200 binary

#guard
  let wire := "HTTP/1.1 103 Early Hints\r\n\r\nHTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n4\r\n".toUTF8 ++
    binary ++ "\r\n0\r\n\r\n".toUTF8
  responseIs (exchange (wire.data.toList.map fun byte => ⟨#[byte]⟩)) 200 binary

#guard
  match exchange [("HTTP/1.1 200 OK\r\nSet-Cookie: first=1\r\nX-Middle: x\r\n" ++
    "Set-Cookie: second=2\r\nContent-Length: 0\r\n\r\n").toUTF8] with
  | .complete response => response.head.headers.toArray.map (fun (n, v) => (n.value, toString v)) ==
      #[("set-cookie", "first=1"), ("x-middle", "x"), ("set-cookie", "second=2"), ("content-length", "0")]
  | _ => false

#guard
  match exchange ["HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\nx".toUTF8] (endOfStream := true) with
  | .failed .truncated => true | _ => false

#guard
  match exchange ["HTTP/1.1 200 OK\r\nContent-L".toUTF8] (endOfStream := true) with
  | .failed .truncated => true | _ => false

#guard
  match exchange [("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n" ++
    "Content-Length: 0\r\n\r\n0\r\n\r\n").toUTF8] with
  | .failed (.codec _) => true | _ => false

#guard
  match exchange ["HTTP/1.1 101 Switching Protocols\r\n\r\n".toUTF8] with
  | .failed .upgrade => true | _ => false

#guard
  match exchange ["HTTP/1.1 200 OK\r\n\r\n".toUTF8] (limits := { maxReadBytes := 8 }) with
  | .failed .readLimit => true | _ => false

#guard
  match exchange ["HTTP/1.1 ".toUTF8, "200 OK\r\n\r\n".toUTF8]
    (limits := { maxWireBytes := 18, maxBodyBytes := 2 }) with
  | .failed .wireLimit => true | _ => false

#guard
  match exchange ["HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\n".toUTF8 ++ binary]
    (limits := { maxBodyBytes := 3 }) with
  | .failed .bodyLimit => true | _ => false

#guard
  match exchange ["HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nx".toUTF8]
    (endOfStream := true) with
  | .failed .truncated => true | _ => false

#guard
  let request := requestFor .get
  match start {request with headers := request.headers.insert! "Upgrade" "websocket"} ByteArray.empty with
  | .error .invalidRequest => true | _ => false

end L4Factoidal.HTTP.ClientH1
