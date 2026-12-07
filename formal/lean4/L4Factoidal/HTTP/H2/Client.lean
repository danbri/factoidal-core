import L4Factoidal.HTTP.ClientH1
import L4Factoidal.HTTP.H2.Frame
import L4Factoidal.HTTP.H2.HPACK

/-!
# HTTP/2 client exchange (RFC 9113): one request on one connection

An evaluation adapter for one HTTP/2 request over an ordered byte stream, with
the same shape as `ClientH1`: `start` gives the octets to send first (the
connection preface, SETTINGS, a WINDOW_UPDATE, HEADERS with CONTINUATION, and
the DATA that the initial windows admit); `receive` takes each read and gives
the octets to send next (SETTINGS ACK, PING ACK, WINDOW_UPDATE, more DATA,
GOAWAY or RST_STREAM on an error); `eof` reports the stream close. The final
response is the `ClientH1.Response` record (status line head and body), so the
caller does not see which protocol carried it.

Scope of stage 1 (https://github.com/danbri/factoidal-core/issues/1330): the
request is stream 1 and the only stream. Server push is turned off
(SETTINGS_ENABLE_PUSH = 0), so a PUSH_PROMISE is a connection error.
Multiplexing and connection reuse are later stages.
-/

namespace L4Factoidal.HTTP.H2.Client

open Std.Http
open L4Factoidal.HTTP.H2

structure Limits where
  maxWireBytes : Nat := 32 * 1024 * 1024
  maxReadBytes : Nat := 64 * 1024
  maxBodyBytes : Nat := 16 * 1024 * 1024
  /-- SETTINGS_MAX_HEADER_LIST_SIZE that the client advertises and enforces. -/
  maxHeaderListBytes : Nat := 256 * 1024
  /-- The receive window for the stream and for the connection. -/
  receiveWindow : Nat := 1024 * 1024
  deriving Repr

inductive Failure where
  | invalidLimits
  | invalidRequest (reason : String)
  | readLimit
  | wireLimit
  | bodyLimit
  | truncated
  /-- The client found a connection error and sent GOAWAY with this code. -/
  | connection (code : UInt32) (reason : String)
  /-- The client found a stream error and sent RST_STREAM with this code. -/
  | stream (code : UInt32) (reason : String)
  /-- The server reset the request stream. -/
  | reset (code : UInt32)
  /-- The server sent GOAWAY with a last stream id below the request: the request
  was not processed and can be sent again on a new connection (§6.8). -/
  | refused (code : UInt32)
  deriving Repr, BEq

/-- The fixed stream of the request (the first client-initiated stream). -/
def requestStream : UInt32 := 1

structure Client where
  private mk ::
  private limits : Limits
  private wireBudget : Nat
  private buffer : ByteArray := ByteArray.empty
  private decoder : HPACK.Decoder
  private peerSettings : Bool := false
  private peerMaxFrame : Nat := defaultMaxFrameSize
  private peerInitialWindow : Nat := 65535
  private sendConn : Int := 65535
  private sendStream : Int := 65535
  private pending : ByteArray := ByteArray.empty
  private recvConn : Nat
  private recvStream : Nat
  /-- An open header block: fragments so far and the END_STREAM flag of its HEADERS. -/
  private block : Option (ByteArray × Bool) := none
  private head : Option Response.Head := none
  private contentLength : Option Nat := none
  private body : ByteArray := ByteArray.empty
  private headOnly : Bool

def Client.readCapacity (client : Client) : Nat :=
  min client.wireBudget client.limits.maxReadBytes

inductive Progress where
  | needBytes (client : Client) (output : ByteArray)
  | complete (response : ClientH1.Response) (output : ByteArray)
  | failed (reason : Failure) (output : ByteArray)

/-! ## Request head to HPACK fields (RFC 9113 §8.3.1, §8.2.2) -/

/-- Connection-specific fields are refused in HTTP/2 (§8.2.2). -/
def connectionSpecific (name : String) : Bool :=
  name == "connection" || name == "keep-alive" || name == "proxy-connection" ||
    name == "transfer-encoding" || name == "upgrade"

private def validLimits (limits : Limits) : Bool :=
  limits.maxReadBytes > 0 && limits.maxReadBytes ≤ 64 * 1024 &&
    limits.maxWireBytes > 0 && limits.maxWireBytes ≤ 64 * 1024 * 1024 &&
    limits.maxBodyBytes ≤ limits.maxWireBytes &&
    limits.receiveWindow ≥ 65535 && limits.receiveWindow ≤ maxWindow &&
    limits.maxHeaderListBytes ≥ 4096 && limits.maxHeaderListBytes ≤ 2 ^ 24

/-- The HPACK fields of the request: the four pseudo-header fields first, then
the regular fields with lowercase names. The Host field becomes `:authority`. -/
def requestFields (scheme : String) (request : Request.Head) (body : ByteArray) :
    Except String (Array HPACK.Field) := do
  if scheme != "https" && scheme != "http" then throw "unsupported scheme"
  if request.method == .connect then throw "CONNECT is not supported"
  let originForm := match request.uri with | .originForm .. => true | _ => false
  if !originForm then throw "request target is not in origin form"
  let authority ← match request.headers.getAll? .host with
    | some #[host] =>
      let text := (toString host).trimAscii.toString
      if text.isEmpty then throw "empty Host" else pure text
    | _ => throw "request needs exactly one Host field"
  if request.method == .head && !body.isEmpty then throw "HEAD request with a body"
  if request.headers.contains .contentLength then throw "caller supplied Content-Length"
  let mut fields : Array HPACK.Field := #[
    (":method".toUTF8, (toString request.method).toUTF8),
    (":scheme".toUTF8, scheme.toUTF8),
    (":authority".toUTF8, authority.toUTF8),
    (":path".toUTF8, (toString request.uri).toUTF8)]
  for (name, value) in request.headers.toArray do
    let n := name.value.toLower
    if n == "host" then continue
    if connectionSpecific n then throw s!"connection-specific field {n}"
    if n == "te" && (toString value).trimAscii.toString.toLower != "trailers" then
      throw "TE other than trailers"
    fields := fields.push (n.toUTF8, (toString value).toUTF8)
  if !body.isEmpty || request.method == .post || request.method == .put then
    fields := fields.push ("content-length".toUTF8, (toString body.size).toUTF8)
  return fields

/-! ## Output helpers -/

private def frame (out : ByteArray) (stream : UInt32) (payload : Payload) : ByteArray :=
  Frame.appendTo out { stream, payload }

/-- Send a header block as HEADERS and CONTINUATION frames of at most `maxFrame`
octets each (§4.3, §6.10). The loop is a tail call over the block. -/
def appendHeaderBlock (out : ByteArray) (stream : UInt32) (block : ByteArray)
    (endStream : Bool) (maxFrame : Nat) : ByteArray :=
  let first := min block.size maxFrame
  let out := frame out stream (.headers (block.extract 0 first) endStream
    (first == block.size) none)
  go (block.size + 1) first out
where
  go : Nat → Nat → ByteArray → ByteArray
    | 0, _, out => out
    | fuel + 1, pos, out =>
      if pos ≥ block.size then out else
      let next := min block.size (pos + maxFrame)
      go fuel next (frame out stream (.continuation (block.extract pos next) (next == block.size)))

/-- Send request DATA within the peer's frame size and both send windows. -/
private def flush (c : Client) (out : ByteArray) : Client × ByteArray :=
  go (c.pending.size + 1) c out
where
  go : Nat → Client → ByteArray → Client × ByteArray
    | 0, c, out => (c, out)
    | fuel + 1, c, out =>
      if c.pending.isEmpty then (c, out) else
      let room := min c.sendConn c.sendStream
      if room ≤ 0 then (c, out) else
      let n := min c.pending.size (min c.peerMaxFrame room.toNat)
      let last := n == c.pending.size
      let out := frame out requestStream (.data (c.pending.extract 0 n) last n)
      let c := { c with pending := c.pending.extract n c.pending.size,
                        sendConn := c.sendConn - n, sendStream := c.sendStream - n }
      go fuel c out

/-- The client's SETTINGS (§6.5.2): no push, the stream window and the header
list limit. The table size stays 4096 (the default). -/
private def clientSettings (limits : Limits) : Array (UInt16 × UInt32) := #[
  (SettingId.enablePush, 0),
  (SettingId.initialWindowSize, limits.receiveWindow.toUInt32),
  (SettingId.maxHeaderListSize, limits.maxHeaderListBytes.toUInt32)]

/-- Start the exchange: the octets to send at once, and the client state. -/
def start (scheme : String) (request : Request.Head) (body : ByteArray) (limits : Limits := {}) :
    Except Failure (Client × ByteArray) := do
  if !validLimits limits then throw .invalidLimits
  if body.size > 16 * 1024 * 1024 then throw (.invalidRequest "request body exceeds the limit")
  let fields ← (requestFields scheme request body).mapError Failure.invalidRequest
  let (_, block) := ({ huffman := .shortest } : HPACK.Encoder).encode fields
  let out := clientPreface
  let out := frame out 0 (.settings false (clientSettings limits))
  let out := if limits.receiveWindow > 65535 then
      frame out 0 (.windowUpdate (limits.receiveWindow - 65535).toUInt32)
    else out
  let out := appendHeaderBlock out requestStream block body.isEmpty defaultMaxFrameSize
  let c : Client := {
    limits, wireBudget := limits.maxWireBytes
    decoder := { maxListSize := limits.maxHeaderListBytes }
    pending := body, recvConn := limits.receiveWindow, recvStream := limits.receiveWindow
    headOnly := request.method == .head }
  let (c, out) := flush c out
  return (c, out)

/-! ## Response fields (§8.3.2, §8.2) -/

private def textOf (bytes : ByteArray) : String :=
  match String.fromUTF8? bytes with
  | some s => s
  | none => String.ofList (bytes.toList.map fun b => Char.ofNat b.toNat)

private def isLowercaseName (name : ByteArray) : Bool :=
  name.size > 0 && name.toList.all fun b => !(b ≥ 0x41 && b ≤ 0x5a)

/-- Check a response header block and give the status code and fields (§8.3.2):
`:status` once and first; no other pseudo-header; lowercase names; no
connection-specific field. -/
def responseFields (fields : Array HPACK.Field) : Except String (Nat × Array (String × String)) := do
  let mut status : Option Nat := none
  let mut regular := false
  let mut out := #[]
  for (name, value) in fields do
    if !isLowercaseName name then throw "field name is empty or has uppercase"
    if name[0]! == 0x3a then
      if regular then throw "pseudo-header field after a regular field"
      if name != ":status".toUTF8 then throw s!"unexpected pseudo-header {textOf name}"
      if status.isSome then throw "two :status fields"
      let text := textOf value
      if text.length != 3 || !text.all Char.isDigit then throw "malformed :status"
      status := some text.toNat!
    else
      regular := true
      let n := textOf name
      if connectionSpecific n then throw s!"connection-specific field {n}"
      out := out.push (n, textOf value)
  match status with
  | some code => return (code, out)
  | none => throw "response has no :status"

/-- Fields of a trailer section: no pseudo-header field (§8.1). -/
private def trailerFields (fields : Array HPACK.Field) : Except String Unit := do
  for (name, _) in fields do
    if !isLowercaseName name then throw "trailer name is empty or has uppercase"
    if name[0]! == 0x3a then throw "pseudo-header field in trailers"

private def responseHead (code : Nat) (fields : Array (String × String)) : Except String Response.Head := do
  let some status := Status.ofCode none code.toUInt16 | throw s!"unknown status {code}"
  let mut headers : Headers := {}
  for (n, v) in fields do
    let some next := headers.insert? n v | throw s!"invalid response field {n}"
    headers := next
  return { status, version := .v20, headers }

/-! ## Frame processing -/

/-- Result of one frame: keep going, or the response is complete. -/
private inductive Step where
  | next (c : Client) (out : ByteArray)
  | done (response : ClientH1.Response) (out : ByteArray)

private def connError (out : ByteArray) (code : UInt32) (reason : String) : Progress :=
  .failed (.connection code reason) (frame out 0 (.goaway 0 code reason.toUTF8))

private def streamError (out : ByteArray) (code : UInt32) (reason : String) : Progress :=
  .failed (.stream code reason) (frame out requestStream (.rstStream code))

private def finish (c : Client) (out : ByteArray) : Except Progress Step :=
  match c.head with
  | none => .error (connError out ErrorCode.protocolError "stream ended before a response")
  | some head =>
    let noBody := c.headOnly || head.status.toCode == 204 || head.status.toCode == 304
    match c.contentLength with
    | some n => if !noBody && n != c.body.size then
        .error (streamError out ErrorCode.protocolError "Content-Length does not match DATA")
      else .ok (.done ⟨head, c.body⟩ out)
    | none => .ok (.done ⟨head, c.body⟩ out)

/-- A complete header block on the request stream. -/
private def headerBlock (c : Client) (out : ByteArray) (block : ByteArray) (endStream : Bool) :
    Except Progress Step := do
  let (decoder, fields) ← (c.decoder.decode block).mapError fun e =>
    connError out ErrorCode.compressionError e
  let c := { c with decoder }
  if c.head.isSome then
    -- Trailers (§8.1): they end the stream.
    if !endStream then throw (streamError out ErrorCode.protocolError "trailers without END_STREAM")
    (trailerFields fields).mapError fun e => streamError out ErrorCode.protocolError e
    finish c out
  else
    let (code, regular) ← (responseFields fields).mapError fun e =>
      streamError out ErrorCode.protocolError e
    if code == 101 then throw (streamError out ErrorCode.protocolError "101 in HTTP/2")
    if code < 200 then
      if endStream then throw (streamError out ErrorCode.protocolError "END_STREAM on 1xx")
      return .next c out
    let head ← (responseHead code regular).mapError fun e => streamError out ErrorCode.protocolError e
    let lengths := regular.filter (·.1 == "content-length")
    let contentLength ← match lengths.toList with
      | [] => pure none
      | [(_, v)] => match v.trimAscii.toString.toNat? with
        | some n => pure (some n)
        | none => throw (streamError out ErrorCode.protocolError "malformed Content-Length")
      | _ => throw (streamError out ErrorCode.protocolError "two Content-Length fields")
    let c := { c with head := some head, contentLength }
    if c.headOnly || endStream then finish c out else return .next c out

private def applySettings (c : Client) (out : ByteArray) (params : Array (UInt16 × UInt32)) :
    Except Progress (Client × ByteArray) := do
  let mut c := c
  for (id, value) in params do
    if id == SettingId.initialWindowSize then
      let window := c.sendStream + value.toNat - c.peerInitialWindow
      if window > maxWindow then
        throw (connError out ErrorCode.flowControlError "window exceeds 2^31-1 after SETTINGS")
      c := { c with sendStream := window, peerInitialWindow := value.toNat }
    else if id == SettingId.maxFrameSize then
      c := { c with peerMaxFrame := value.toNat }
  let out := frame out 0 (.settings true #[])
  return flush c out

/-- Give back receive window that DATA used, once less than half is left (§6.9). -/
private def replenish (c : Client) (out : ByteArray) (streamOpen : Bool) : Client × ByteArray :=
  let w := c.limits.receiveWindow
  let (c, out) := if c.recvConn < w / 2 then
      ({ c with recvConn := w }, frame out 0 (.windowUpdate (w - c.recvConn).toUInt32))
    else (c, out)
  if streamOpen && c.recvStream < w / 2 then
    ({ c with recvStream := w }, frame out requestStream (.windowUpdate (w - c.recvStream).toUInt32))
  else (c, out)

private def onFrame (c : Client) (out : ByteArray) (f : Frame) : Except Progress Step := do
  -- §3.4: the server connection preface is a SETTINGS frame.
  if !c.peerSettings then
    match f.payload with
    | .settings false _ => pure ()
    | _ => throw (connError out ErrorCode.protocolError "server preface is not SETTINGS")
  -- §6.10: while a header block is open only its CONTINUATION frames may arrive.
  if let some (fragment, endStream) := c.block then
    match f.payload with
    | .continuation more endHeaders =>
      if f.stream != requestStream then
        throw (connError out ErrorCode.protocolError "CONTINUATION on another stream")
      let fragment := fragment ++ more
      if fragment.size > c.limits.maxHeaderListBytes then
        throw (connError out ErrorCode.enhanceYourCalm "header block exceeds the limit")
      if endHeaders then return ← headerBlock { c with block := none } out fragment endStream
      return .next { c with block := some (fragment, endStream) } out
    | _ => throw (connError out ErrorCode.protocolError "frame inside a header block")
  let other := f.stream != 0 && f.stream != requestStream
  match f.payload with
  | .settings true _ => return .next c out
  | .settings false params =>
    let (c, out) ← applySettings { c with peerSettings := true } out params
    return .next c out
  | .ping false data => return .next c (frame out 0 (.ping true data))
  | .ping true _ => return .next c out
  | .goaway last code _ =>
    if last < requestStream then throw (.failed (.refused code) out)
    return .next c out
  | .windowUpdate inc =>
    if f.stream == 0 then
      let w := c.sendConn + inc.toNat
      if w > maxWindow then throw (connError out ErrorCode.flowControlError "connection window overflow")
      let (c, out) := flush { c with sendConn := w } out
      return .next c out
    else if other then throw (connError out ErrorCode.protocolError "WINDOW_UPDATE on an idle stream")
    else
      let w := c.sendStream + inc.toNat
      if w > maxWindow then throw (streamError out ErrorCode.flowControlError "stream window overflow")
      let (c, out) := flush { c with sendStream := w } out
      return .next c out
  | .priority _ => return .next c out
  | .unknown .. => return .next c out
  | .pushPromise .. => throw (connError out ErrorCode.protocolError "PUSH_PROMISE with push disabled")
  | .continuation .. => throw (connError out ErrorCode.protocolError "CONTINUATION without HEADERS")
  | .rstStream code =>
    if other then throw (connError out ErrorCode.protocolError "RST_STREAM on an idle stream")
    throw (.failed (.reset code) out)
  | .headers block endStream endHeaders _ =>
    if other then throw (connError out ErrorCode.protocolError "HEADERS on an idle stream")
    if block.size > c.limits.maxHeaderListBytes then
      throw (connError out ErrorCode.enhanceYourCalm "header block exceeds the limit")
    if endHeaders then headerBlock c out block endStream
    else return .next { c with block := some (block, endStream) } out
  | .data data endStream flowLength =>
    if other then throw (connError out ErrorCode.protocolError "DATA on an idle stream")
    if flowLength > c.recvConn then
      throw (connError out ErrorCode.flowControlError "DATA exceeds the connection window")
    if flowLength > c.recvStream then
      throw (streamError out ErrorCode.flowControlError "DATA exceeds the stream window")
    if c.head.isNone then throw (streamError out ErrorCode.protocolError "DATA before a response")
    let body := c.body ++ data
    if body.size > c.limits.maxBodyBytes then throw (.failed .bodyLimit out)
    let c := { c with body, recvConn := c.recvConn - flowLength,
                      recvStream := c.recvStream - flowLength }
    if endStream then finish c out
    else
      let (c, out) := replenish c out true
      return .next c out

/-- Process frames in order; stop at the first completion or failure. -/
private def onFrames (frames : Array Frame) (c : Client) (out : ByteArray) : Progress :=
  go 0 (frames.size + 1) c out
where
  go : Nat → Nat → Client → ByteArray → Progress
    | _, 0, c, out => .needBytes c out
    | i, fuel + 1, c, out =>
      if h : i < frames.size then
        match onFrame c out frames[i] with
        | .error progress => progress
        | .ok (.done response out) => .complete response out
        | .ok (.next c out) => go (i + 1) fuel c out
      else .needBytes c out

private def charge (left maxRead count : Nat) : Except Failure Nat :=
  if count > maxRead then .error .readLimit
  else if count > left then .error .wireLimit
  else .ok (left - count)

/-- Take one read from the transport. -/
def receive (c : Client) (bytes : ByteArray) : Progress :=
  match charge c.wireBudget c.limits.maxReadBytes bytes.size with
  | .error e => .failed e ByteArray.empty
  | .ok left =>
    let buffer := c.buffer ++ bytes
    -- The client does not send SETTINGS_MAX_FRAME_SIZE, so the limit is the default.
    match readFrames buffer defaultMaxFrameSize with
    | .error (.connection code reason) => connError ByteArray.empty code reason
    | .error (.stream id code reason) =>
      if id == requestStream then streamError ByteArray.empty code reason
      else connError ByteArray.empty ErrorCode.protocolError reason
    | .ok (frames, rest) => onFrames frames { c with wireBudget := left, buffer := rest } ByteArray.empty

/-- The transport closed. A complete response was already given by `receive`. -/
def eof (_ : Client) : Progress := .failed .truncated ByteArray.empty

end L4Factoidal.HTTP.H2.Client
