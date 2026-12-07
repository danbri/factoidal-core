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
  /-- The response's framing fields give no message body length (RFC 9112 §6.3 rules 3 and 5,
  §6.1 for Transfer-Encoding in HTTP/1.0). -/
  | framing
  | codec (error : Std.Http.Protocol.H1.Error)
  deriving Repr

/-! ## Message body length of a response (RFC 9112 §6.3)

The adapter reads each response head itself, decides the framing with `framing`, and then
either gives the bytes to the toolchain codec (no body, a fixed length, chunked) or reads the
body until the server closes the connection (`Framing.untilClose`). The codec does not read a
response whose last transfer coding is not chunked (it refuses it). -/

/-- How the body of a response ends. The constructors follow the rules of RFC 9112 §6.3:
rule 1 `noBody`, rule 2 `tunnel`, rules 3 and 5 `invalid` (also §6.1: Transfer-Encoding in an
HTTP/1.0 message), rule 4 `chunked` or `untilClose`, rule 6 `fixed`, rule 8 `untilClose`.
Rule 7 is about requests; this client does not read requests. -/
inductive Framing where
  | noBody
  | tunnel
  | chunked
  | fixed (length : Nat)
  | untilClose
  | invalid
  deriving Repr, BEq, DecidableEq

/-- The coding names of one Transfer-Encoding field value (RFC 9112 §6.1): the list members, in
order, with parameters removed and in lower case. `none` when a member is empty. -/
def codingsOf (value : Header.Value) : Option (List String) :=
  let names := (value.value.splitOn ",").map fun part =>
    ((part.splitOn ";").headD "").trimAscii.toString.toLower
  if names.all (fun name => !name.isEmpty) then some names else none

/-- The transfer codings of all Transfer-Encoding fields, in order (RFC 9110 §5.3: the field
lines of one name are one list). -/
def transferCodings (values : Array Header.Value) : Option (List String) :=
  (values.toList.mapM codingsOf).map List.flatten

/-- RFC 9112 §6.3 rule 1: a response to HEAD, and a 1xx, 204 or 304 response, has no body. -/
def bodyForbidden (method : Method) (code : UInt16) : Bool :=
  method == .head || (100 ≤ code && code < 200) || code == 204 || code == 304

/-- RFC 9112 §6.3 rules 5 and 6: exactly one Content-Length field with one decimal length.
Two fields with the same value are refused, which is stricter than RFC 9110 §8.6 requires. -/
def contentLengthFraming (values : Array Header.Value) : Framing :=
  if h : values.size = 1 then
    match Header.ContentLength.parse values[0] with
    | some length => .fixed length.length
    | none => .invalid
  else .invalid

/-- RFC 9112 §6.3 rule 4 for a response, and §6.1 (Transfer-Encoding in HTTP/1.0 is faulty). -/
def transferFraming (version : Version) (values : Array Header.Value) : Framing :=
  if version = .v10 then .invalid
  else match transferCodings values with
    | some codings =>
      if codings.getLast? == some "chunked" then .chunked
      else if codings.isEmpty then .invalid
      else .untilClose
    | none => .invalid

/-- RFC 9112 §6.3 rules 3 to 8, from the framing fields of a response that can have a body. -/
def framingFields (head : Response.Head) : Framing :=
  match head.headers.getAll? .transferEncoding, head.headers.getAll? .contentLength with
  | some _, some _ => .invalid
  | some te, none => transferFraming head.version te
  | none, some cl => contentLengthFraming cl
  | none, none => .untilClose

/-- The framing of a response to a request with `method` (RFC 9112 §6.3, in the order of its
rules). Rule 3 is applied as the refusal that it permits: a response with both
Transfer-Encoding and Content-Length gets `invalid`. -/
def framing (method : Method) (head : Response.Head) : Framing :=
  if bodyForbidden method head.status.toCode then .noBody
  else if method == .connect && 200 ≤ head.status.toCode && head.status.toCode < 300 then .tunnel
  else framingFields head

/-- Bytes of one response head that the adapter scans before it gives the bytes to the codec,
which then applies its own head limits (start line 8192, fields 65536). -/
def headScanBytes : Nat := 8192 + 65536 + 1024

/-- The result of a scan of the start of the received bytes for one response head. -/
inductive HeadScan where
  | incomplete
  | bad
  | done (head : Response.Head) (used : Nat)

/-- The field lines, with the parsers and the typed names and values of the toolchain codec. -/
private def scanFields (config : Config) :
    Nat → ByteArray.Iterator → Response.Head → HeadScan
  | 0, _, _ => .bad
  | fuel + 1, it, head =>
    match parseSingleHeader config it with
    | .success next none => .done head next.pos
    | .success next (some (name, value)) =>
      match Header.Name.ofString? name, Header.Value.ofString? value with
      | some name, some value =>
        scanFields config fuel next { head with headers := head.headers.insert name value }
      | _, _ => .bad
    | .error _ .eof => .incomplete
    | .error _ _ => .bad

/-- Scan one response head (status line and field lines) at the start of `bytes`. -/
def scanHead (bytes : ByteArray) : HeadScan :=
  let config : Config := {}
  match parseStatusLineRawVersion config bytes.iter with
  | .success next (status, some version) =>
    if version == .v11 || version == .v10 then
      scanFields config (config.maxHeaders + 1) next { status, version, headers := .empty }
    else .bad
  | .success _ (_, none) => .bad
  | .error _ .eof => .incomplete
  | .error _ _ => .bad

/-- What to do with the bytes received before the final response head is decided. -/
inductive Sniff where
  | wait (pending : ByteArray)
  | codec (pending : ByteArray)
  | close (head : Response.Head) (rest : ByteArray)
  | noBody (head : Response.Head)
  | invalid

/-- Skip interim (1xx, not 101) heads, then decide the final head's framing. A head that the
scan cannot read, or that is too long, goes to the codec, which gives its own error, as does a
101 head (the adapter refuses an upgrade). A response with no body (RFC 9112 §6.3 rule 1) is
complete at its head, whatever its framing fields say; the codec refuses a 204 or 304 with a
Transfer-Encoding that is not chunked, and it does not know the request method. -/
def sniff (method : Method) : Nat → ByteArray → Sniff
  | 0, pending => .codec pending
  | fuel + 1, pending =>
    match scanHead pending with
    | .incomplete => if pending.size > headScanBytes then .codec pending else .wait pending
    | .bad => .codec pending
    | .done head used =>
      if used > headScanBytes || used == 0 then .codec pending
      else
        let code := head.status.toCode
        if code == 101 then .codec pending
        else if 100 ≤ code && code < 200 then
          sniff method fuel (pending.extract used pending.size)
        else match framing method head with
          | .untilClose => .close head (pending.extract used pending.size)
          | .noBody => .noBody head
          | .invalid => .invalid
          | _ => .codec pending

/-- Where the received bytes go: to the head scan, to the codec, or to a body that ends when
the server closes the connection. -/
inductive Mode where
  | sniff (pending : ByteArray)
  | codec
  | untilClose

structure Response where
  head : Std.Http.Response.Head
  body : ByteArray

structure Client where
  private mk ::
  private machine : Machine .sending
  private method : Method
  private headOnly : Bool
  private limits : Limits
  private wireBudget : Nat
  private head : Option Std.Http.Response.Head := none
  private body : ByteArray := ByteArray.empty
  private mode : Mode := .sniff ByteArray.empty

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
  pure (⟨machine, request.method, headOnly, limits, limits.maxWireBytes, none, ByteArray.empty,
    .sniff ByteArray.empty⟩, bytes)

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

/-- Give the pending bytes to the codec; later reads go to the codec. -/
private def toCodec (client : Client) (pending : ByteArray) : Client :=
  { client with mode := .codec,
                machine := if pending.isEmpty then client.machine else client.machine.feed pending }

private def afterSniff (client : Client) (pending : ByteArray) : Progress :=
  match sniff client.method (pending.size + 1) pending with
  | .wait pending => .needBytes { client with mode := .sniff pending }
  | .codec pending => run (toCodec client pending) false
  | .close head rest =>
    if rest.size > client.limits.maxBodyBytes then .failed .bodyLimit
    else .needBytes { client with mode := .untilClose, head := some head, body := rest }
  | .noBody head => .complete ⟨head, ByteArray.empty⟩
  | .invalid => .failed .framing

/-- Handle one receive. An empty receive does not signal EOF. -/
def receive (client : Client) (bytes : ByteArray) : Progress :=
  match charge client.wireBudget client.limits.maxReadBytes bytes.size with
  | .error error => .failed error
  | .ok left =>
    if bytes.isEmpty then .needBytes client
    else
      let client := { client with wireBudget := left }
      match client.mode with
      | .codec => run { client with machine := client.machine.feed bytes } false
      | .sniff pending => afterSniff client (pending ++ bytes)
      | .untilClose =>
        if client.body.size + bytes.size > client.limits.maxBodyBytes then .failed .bodyLimit
        else .needBytes { client with body := client.body ++ bytes }

/-- Finish the read side after stream close. A pending head, fixed-size
body or chunked response is a truncation, never a successful short body.
A body that ends at close (RFC 9112 §6.3 rules 4 and 8) is complete here. -/
def eof (client : Client) : Progress :=
  match client.mode with
  | .codec => run { client with machine := client.machine.noMoreInput } true
  | .sniff pending =>
    let client := toCodec client pending
    run { client with machine := client.machine.noMoreInput } true
  | .untilClose =>
    match client.head with
    | some head => .complete ⟨head, client.body⟩
    | none => .failed .truncated

/-- Kind: protocol theorem (RFC 9112 §6.3 rules 4 and 8; issue 1480). Says: while the client
reads a body that ends when the server closes the connection, no socket read completes the
response; only `eof` does. So the response is complete only after the server has closed the
connection, and the connection is not used again.
Does not say: that the host closes its side (the native host drops the socket after each
exchange, and the request carries `Connection: close`). -/
theorem receive_untilClose_incomplete (client : Client) (mode : client.mode = .untilClose)
    (bytes : ByteArray) (response : Response) : receive client bytes ≠ .complete response := by
  unfold receive
  split
  · simp
  · split
    · simp
    · simp only [mode]
      split <;> simp

/-- Kind: protocol theorem (RFC 9112 §6.3 rules 4 and 8). Says: at the close of the connection,
a body that ends at close is complete, with the head and exactly the bytes received after it.
Does not say: that the server sent the whole body (a close-delimited body cannot show that). -/
theorem eof_untilClose (client : Client) (mode : client.mode = .untilClose)
    (head : Std.Http.Response.Head) (known : client.head = some head) :
    eof client = .complete ⟨head, client.body⟩ := by
  simp [eof, mode, known]

/-- Maximum number of decoded bytes in one streaming body effect. -/
def streamChunkBytes : Nat := 64 * 1024

/-- The stream can receive socket bytes only when the codec asks for them. The
client's buffered body remains empty. The stream debits its own body budget. -/
structure StreamInput where
  private mk ::
  private client : Client
  private bodyBudget : Nat

def StreamInput.readCapacity (input : StreamInput) : Nat := input.client.readCapacity

/-- Continue without another socket read after the consumer has handled an
effect. A final chunk, if nonempty, is followed by a separate completion. -/
structure StreamDrain where
  private mk ::
  private input : StreamInput
  private atEof : Bool
  private final : Bool := false

inductive StreamProgress where
  | needBytes (input : StreamInput)
  | headers (head : Std.Http.Response.Head) (next : StreamDrain)
  | body (bytes : ByteArray) (next : StreamDrain)
  | complete
  | failed (reason : Failure)

/-- Use the same request serialisation and limits as a buffered exchange. -/
def startStream (request : Request.Head) (body : ByteArray) (limits : Limits := {}) :
    Except Failure (StreamInput × ByteArray) := do
  let (client, wire) ← start request body limits
  pure (⟨client, limits.maxBodyBytes⟩, wire)

private def streamWait (input : StreamInput) (atEof : Bool) : StreamProgress :=
  if atEof then .failed .truncated else .needBytes input

private def streamFailed (atEof : Bool) (error : Std.Http.Protocol.H1.Error) : StreamProgress :=
  if atEof && error == .connectionClosed then .failed .truncated else .failed (.codec error)

private def streamChunk (input : StreamInput) (atEof final : Bool) (bytes : ByteArray) :
    StreamProgress :=
  if bytes.size > input.bodyBudget || bytes.size > streamChunkBytes then .failed .bodyLimit
  else if bytes.isEmpty then
    if final then .complete else .failed .stepLimit
  else
    .body bytes ⟨{input with bodyBudget := input.bodyBudget - bytes.size}, atEof, final⟩

/-- Every body effect makes positive bounded progress and accounts for exactly
the bytes the consumer receives. This does not verify how the codec obtains
those bytes, or how the consumer persists them. -/
private theorem streamChunk_bounded (input : StreamInput) (atEof final : Bool)
    (bytes emitted : ByteArray) (next : StreamDrain)
    (effect : streamChunk input atEof final bytes = .body emitted next) :
    emitted = bytes ∧ ¬emitted.isEmpty ∧ emitted.size ≤ streamChunkBytes ∧
      emitted.size ≤ input.bodyBudget ∧ next.input.bodyBudget + emitted.size = input.bodyBudget := by
  unfold streamChunk at effect
  split at effect
  · contradiction
  next fits =>
    split at effect
    · split at effect <;> contradiction
    next nonempty =>
      cases effect
      have h := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr fits)
      have total := Nat.le_of_not_lt (by simpa using h.1 : ¬input.bodyBudget < bytes.size)
      have chunk := Nat.le_of_not_lt (by simpa using h.2 : ¬streamChunkBytes < bytes.size)
      exact ⟨rfl, nonempty, chunk, total, Nat.sub_add_cancel total⟩

/-- Emit the received bytes of a body that ends at close, at most `streamChunkBytes` at a
time. The response is complete only at EOF. -/
private def pullClose (input : StreamInput) (atEof : Bool) : StreamProgress :=
  match input.client.head with
  | none => .failed .stepLimit
  | some _ =>
    let pending := input.client.body
    if pending.isEmpty then
      if atEof then .complete else .needBytes input
    else
      let size := min pending.size streamChunkBytes
      let input := { input with client := { input.client with body := pending.extract size pending.size } }
      streamChunk input atEof false (pending.extract 0 size)

private def pullStream (input : StreamInput) (atEof : Bool) : StreamProgress :=
  let (machine, chunk) := input.client.machine.pullBody
  let input := { input with client := { input.client with machine } }
  if let some error := machine.error then streamFailed atEof error
  else match chunk with
    | none => streamWait input atEof
    | some chunk => streamChunk input atEof chunk.final chunk.chunk.data

/-- The caller gets the final head before the parser exposes any body effect,
including when the first body bytes arrived in the same socket read. -/
private def streamHead : Nat → StreamInput → Bool → StreamProgress
  | 0, _, _ => .failed .stepLimit
  | fuel + 1, input, atEof =>
    let (machine, step) := input.client.machine.step
    let input := { input with client := { input.client with machine } }
    if let some error := machine.error then streamFailed atEof error
    else match headersFromEvents step.events with
      | .error error => .failed error
      | .ok (none, interim) =>
        if interim then streamHead fuel input atEof else streamWait input atEof
      | .ok (some head, _) =>
        let input := { input with client := { input.client with head := some head } }
        .headers head ⟨input, atEof, input.client.headOnly⟩

private theorem streamHead_noBody (fuel : Nat) (input : StreamInput) (atEof : Bool)
    (bytes : ByteArray) (next : StreamDrain) :
    streamHead fuel input atEof ≠ .body bytes next := by
  induction fuel generalizing input with
  | zero => simp [streamHead]
  | succ fuel ih =>
    intro effect
    simp only [streamHead] at effect
    split at effect
    · simp only [streamFailed] at effect
      split at effect <;> contradiction
    · split at effect
      · contradiction
      · split at effect
        · exact ih _ effect
        · simp only [streamWait] at effect
          split at effect <;> contradiction
      · contradiction

private def driveStream (input : StreamInput) (atEof : Bool) : StreamProgress :=
  match input.client.mode with
  | .untilClose => pullClose input atEof
  | _ =>
    if input.client.head.isSome then pullStream input atEof
    else streamHead (input.client.machine.reader.remainingBytes + 2) input atEof

/-- Scan the received bytes of a stream for the final head; then read to close, or give the
bytes to the codec. -/
private def sniffStream (input : StreamInput) (pending : ByteArray) : StreamProgress :=
  match sniff input.client.method (pending.size + 1) pending with
  | .wait pending => .needBytes { input with client := { input.client with mode := .sniff pending } }
  | .codec pending => driveStream { input with client := toCodec input.client pending } false
  | .close head rest =>
    .headers head ⟨{ input with client :=
      { input.client with mode := .untilClose, head := some head, body := rest } }, false, false⟩
  | .noBody head =>
    .headers head ⟨{ input with client := { input.client with mode := .codec, head := some head } },
      false, true⟩
  | .invalid => .failed .framing

private theorem sniffStream_noBody (input : StreamInput) (pending bytes : ByteArray)
    (next : StreamDrain) (beforeHead : input.client.head = none) :
    sniffStream input pending ≠ .body bytes next := by
  intro effect
  unfold sniffStream at effect
  split at effect
  · contradiction
  · simp [driveStream, toCodec, beforeHead] at effect
    exact streamHead_noBody _ _ _ _ _ effect
  · contradiction
  · contradiction
  · contradiction

/-- Feed a socket read only after `needBytes`. Empty reads are not EOF. -/
def receiveStream (input : StreamInput) (bytes : ByteArray) : StreamProgress :=
  let client := input.client
  match charge client.wireBudget client.limits.maxReadBytes bytes.size with
  | .error error => .failed error
  | .ok left =>
    if bytes.isEmpty then .needBytes input
    else
      let client := { client with wireBudget := left }
      match client.mode with
      | .codec => driveStream { input with client := { client with machine := client.machine.feed bytes } } false
      | .untilClose => driveStream { input with client := { client with body := client.body ++ bytes } } false
      | .sniff pending => sniffStream { input with client } (pending ++ bytes)

/-- Starting before the final head, no read can skip the head effect and
produce a body chunk. The same read may contain the body's bytes. -/
theorem receiveStream_noBody_beforeHead (input : StreamInput) (buffer bytes : ByteArray)
    (next : StreamDrain) (beforeHead : input.client.head = none) :
    receiveStream input buffer ≠ .body bytes next := by
  intro effect
  simp only [receiveStream] at effect
  split at effect
  · contradiction
  · split at effect
    · contradiction
    · split at effect
      · simp [driveStream, beforeHead] at effect
        split at effect
        · simp [pullClose] at effect
        · exact streamHead_noBody _ _ _ _ _ effect
      · rename_i hm
        simp [driveStream, pullClose, beforeHead, hm] at effect
      · refine sniffStream_noBody _ _ _ _ ?_ effect
        exact beforeHead

/-- No over-budget read reaches the imported parser. -/
theorem receiveStream_readLimit (input : StreamInput) (bytes : ByteArray)
    (h : input.client.limits.maxReadBytes < bytes.size) :
    receiveStream input bytes = .failed .readLimit := by
  simp [receiveStream, charge, h]

theorem receiveStream_wireLimit (input : StreamInput) (bytes : ByteArray)
    (hRead : bytes.size ≤ input.client.limits.maxReadBytes)
    (hWire : input.client.wireBudget < bytes.size) :
    receiveStream input bytes = .failed .wireLimit := by
  simp [receiveStream, charge, Nat.not_lt.mpr hRead, hWire]

/-- Drain already received input. Applications can abandon the continuation
at the header boundary without asking for or retaining the rest of the body. -/
def resumeStream (next : StreamDrain) : StreamProgress :=
  if next.final then .complete
  else match next.input.client.mode with
    | .untilClose => pullClose next.input next.atEof
    | _ => pullStream next.input next.atEof

def eofStream (input : StreamInput) : StreamProgress :=
  match input.client.mode with
  | .untilClose => driveStream input true
  | .codec =>
    driveStream { input with client := { input.client with machine := input.client.machine.noMoreInput } }
      true
  | .sniff pending =>
    let client := toCodec input.client pending
    driveStream { input with client := { client with machine := client.machine.noMoreInput } } true

private theorem streamChunk_notComplete (input : StreamInput) (atEof : Bool) (bytes : ByteArray) :
    streamChunk input atEof false bytes ≠ .complete := by
  unfold streamChunk
  split
  · simp
  · split <;> simp

/-- Kind: protocol theorem (RFC 9112 §6.3 rules 4 and 8; issue 1480). Says: on the streaming
path, while the body ends at close, no socket read completes the response; only `eofStream`
can. So the connection is closed before the response is complete, and it is not used again.
Does not say: anything of the bytes' content. -/
theorem receiveStream_untilClose_incomplete (input : StreamInput)
    (mode : input.client.mode = .untilClose) (bytes : ByteArray) :
    receiveStream input bytes ≠ .complete := by
  intro effect
  simp only [receiveStream] at effect
  split at effect
  · contradiction
  · split at effect
    · contradiction
    · simp only [mode, driveStream, pullClose] at effect
      split at effect
      · contradiction
      · split at effect
        · simp at effect
        · exact streamChunk_notComplete _ _ _ effect

#print axioms streamChunk_bounded
#print axioms receiveStream_noBody_beforeHead
#print axioms receiveStream_readLimit
#print axioms receiveStream_wireLimit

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
#print axioms receive_untilClose_incomplete
#print axioms eof_untilClose
#print axioms receiveStream_untilClose_incomplete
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
  | .failed .framing => true | _ => false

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

/-- A test consumer drains before reading and recognises only a final head
followed by its complete body. -/
private def checkStream (reads : List ByteArray) (code : UInt16) (expected : ByteArray)
    (method : Method := .get) : Bool :=
  let rec finish : Nat → StreamProgress → List ByteArray → Option UInt16 → ByteArray → Bool
    | 0, _, _, _, _ => false
    | fuel + 1, .needBytes input, bytes :: tail, seen, body =>
      finish fuel (receiveStream input bytes) tail seen body
    | fuel + 1, .needBytes input, [], seen, body =>
      finish fuel (eofStream input) [] seen body
    | fuel + 1, .headers head next, unread, none, body =>
      finish fuel (resumeStream next) unread (some head.status.toCode) body
    | fuel + 1, .body bytes next, unread, some status, body =>
      !bytes.isEmpty && bytes.size ≤ streamChunkBytes &&
        finish fuel (resumeStream next) unread (some status) (body ++ bytes)
    | _, .complete, [], some actual, body => actual == code && body.data == expected.data
    | _, _, _, _, _ => false
  match startStream (requestFor method) ByteArray.empty with
  | .ok (input, _) => finish (reads.length + expected.size + 6) (.needBytes input) reads none ByteArray.empty
  | .error _ => false

#guard checkStream
  ["HTTP/1.1 103 Early Hints\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\n".toUTF8 ++ binary]
  200 binary

#guard checkStream
  ["HTTP/1.1 200 OK\r\nContent-L".toUTF8, "ength: 4\r\n\r\n".toUTF8 ++ binary.extract 0 2,
    binary.extract 2 4] 200 binary

#guard checkStream
  ["HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2\r\n".toUTF8,
    binary.extract 0 2, "\r\n2\r\n".toUTF8 ++ binary.extract 2 4 ++ "\r\n0\r\n\r\n".toUTF8]
  200 binary

#guard checkStream
  ["HTTP/1.0 200 OK\r\n\r\n".toUTF8, binary] 200 binary

#guard checkStream ["HTTP/1.1 204 No Content\r\n\r\n".toUTF8] 204 ByteArray.empty
#guard checkStream
  ["HTTP/1.1 200 OK\r\nContent-Length: 2000000000\r\n\r\n".toUTF8] 200 ByteArray.empty .head

#guard
  match startStream (requestFor .get) ByteArray.empty {maxBodyBytes := 3} with
  | .ok (input, _) =>
    match receiveStream input ("HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\n".toUTF8 ++ binary) with
    | .headers head next =>
      head.status.toCode == 200 &&
        match resumeStream next with | .failed .bodyLimit => true | _ => false
    | _ => false
  | .error _ => false

#guard
  match startStream (requestFor .get) ByteArray.empty with
  | .ok (input, _) =>
    match receiveStream input "HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\nx".toUTF8 with
    | .headers _ next =>
      match resumeStream next with
      | .body bytes next =>
        bytes.data == #[120] &&
          match resumeStream next with
          | .needBytes input => match eofStream input with | .failed .truncated => true | _ => false
          | _ => false
      | _ => false
    | _ => false
  | .error _ => false

#guard
  match startStream (requestFor .get) ByteArray.empty {maxBodyBytes := 3} with
  | .ok (input, _) =>
    match receiveStream input
        ("HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\n".toUTF8 ++ binary.extract 0 2) with
    | .headers _ next =>
      match resumeStream next with
      | .body bytes next =>
        bytes.size == 2 &&
          match resumeStream next with
          | .needBytes input =>
            match receiveStream input (binary.extract 2 4) with
            | .failed .bodyLimit => true
            | _ => false
          | _ => false
      | _ => false
    | _ => false
  | .error _ => false

end L4Factoidal.HTTP.ClientH1
