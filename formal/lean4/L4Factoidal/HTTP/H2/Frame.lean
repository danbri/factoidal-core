/-!
# HTTP/2 frames (RFC 9113 §4 and §6)

The 9-octet frame header, the ten frame types of §6 with their flags and
length rules, an encoder, and a reader that splits a byte buffer into frames.
A frame of an unknown type is kept as `unknown` and ignored by the client
(§4.1, §5.5). The reader is a tail-recursive loop over the buffer.
-/

namespace L4Factoidal.HTTP.H2

/-! ## Error codes (§7) -/

namespace ErrorCode
def noError : UInt32 := 0x0
def protocolError : UInt32 := 0x1
def internalError : UInt32 := 0x2
def flowControlError : UInt32 := 0x3
def settingsTimeout : UInt32 := 0x4
def streamClosed : UInt32 := 0x5
def frameSizeError : UInt32 := 0x6
def refusedStream : UInt32 := 0x7
def cancel : UInt32 := 0x8
def compressionError : UInt32 := 0x9
def connectError : UInt32 := 0xa
def enhanceYourCalm : UInt32 := 0xb
def inadequateSecurity : UInt32 := 0xc
def http11Required : UInt32 := 0xd
end ErrorCode

/-- A frame error: a connection error (§5.4.1) or a stream error (§5.4.2). -/
inductive FrameError where
  | connection (code : UInt32) (reason : String)
  | stream (id : UInt32) (code : UInt32) (reason : String)
  deriving Repr, BEq

/-! ## Settings (§6.5.2) -/

namespace SettingId
def headerTableSize : UInt16 := 0x1
def enablePush : UInt16 := 0x2
def maxConcurrentStreams : UInt16 := 0x3
def initialWindowSize : UInt16 := 0x4
def maxFrameSize : UInt16 := 0x5
def maxHeaderListSize : UInt16 := 0x6
end SettingId

/-- Largest flow-control window (§6.9.1). -/
def maxWindow : Nat := 2 ^ 31 - 1
/-- The initial SETTINGS_MAX_FRAME_SIZE (§6.5.2). -/
def defaultMaxFrameSize : Nat := 16384

structure Priority where
  exclusive : Bool
  dependency : UInt32
  weight : UInt8
  deriving Repr, BEq

/-- Frame payloads by type. Padding is removed on read and not written. -/
inductive Payload where
  | data (data : ByteArray) (endStream : Bool) (flowLength : Nat)
  | headers (block : ByteArray) (endStream endHeaders : Bool) (priority : Option Priority)
  | priority (p : Priority)
  | rstStream (code : UInt32)
  | settings (ack : Bool) (params : Array (UInt16 × UInt32))
  | pushPromise (promised : UInt32) (block : ByteArray) (endHeaders : Bool)
  | ping (ack : Bool) (payload : ByteArray)
  | goaway (lastStream : UInt32) (code : UInt32) (debug : ByteArray)
  | windowUpdate (increment : UInt32)
  | continuation (block : ByteArray) (endHeaders : Bool)
  | unknown (type flags : UInt8) (payload : ByteArray)

instance : Inhabited Payload := ⟨.rstStream 0⟩

structure Frame where
  stream : UInt32
  payload : Payload
  deriving Inhabited

/-! ## Octet helpers -/

@[inline] def u16At (b : ByteArray) (i : Nat) : UInt16 :=
  (b[i]!.toUInt16 <<< 8) ||| b[i + 1]!.toUInt16

@[inline] def u32At (b : ByteArray) (i : Nat) : UInt32 :=
  (b[i]!.toUInt32 <<< 24) ||| (b[i + 1]!.toUInt32 <<< 16) |||
    (b[i + 2]!.toUInt32 <<< 8) ||| b[i + 3]!.toUInt32

@[inline] def pushU16 (out : ByteArray) (v : UInt16) : ByteArray :=
  (out.push (v >>> 8).toUInt8).push v.toUInt8

@[inline] def pushU32 (out : ByteArray) (v : UInt32) : ByteArray :=
  (((out.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8

/-! ## Encoder -/

private def typeAndFlags : Payload → UInt8 × UInt8
  | .data _ e _ => (0x0, if e then 0x1 else 0)
  | .headers _ e h p => (0x1, (if e then 0x1 else 0) ||| (if h then 0x4 else 0) |||
      (if p.isSome then 0x20 else 0))
  | .priority _ => (0x2, 0)
  | .rstStream _ => (0x3, 0)
  | .settings a _ => (0x4, if a then 0x1 else 0)
  | .pushPromise _ _ h => (0x5, if h then 0x4 else 0)
  | .ping a _ => (0x6, if a then 0x1 else 0)
  | .goaway .. => (0x7, 0)
  | .windowUpdate _ => (0x8, 0)
  | .continuation _ h => (0x9, if h then 0x4 else 0)
  | .unknown t f _ => (t, f)

private def pushPriority (out : ByteArray) (p : Priority) : ByteArray :=
  (pushU32 out ((p.dependency &&& 0x7fffffff) ||| (if p.exclusive then 0x80000000 else 0))).push p.weight

private def body : Payload → ByteArray
  | .data d _ _ => d
  | .headers b _ _ none => b
  | .headers b _ _ (some p) => pushPriority ByteArray.empty p ++ b
  | .priority p => pushPriority ByteArray.empty p
  | .rstStream c => pushU32 ByteArray.empty c
  | .settings _ ps => ps.foldl (fun out (k, v) => pushU32 (pushU16 out k) v) ByteArray.empty
  | .pushPromise id b _ => pushU32 ByteArray.empty (id &&& 0x7fffffff) ++ b
  | .ping _ o => o
  | .goaway last code d => pushU32 (pushU32 ByteArray.empty (last &&& 0x7fffffff)) code ++ d
  | .windowUpdate inc => pushU32 ByteArray.empty (inc &&& 0x7fffffff)
  | .continuation b _ => b
  | .unknown _ _ p => p

/-- The 9 octets of a frame header (§4.1): 24-bit length, type, flags, the reserved bit
(0) and the 31-bit stream identifier, most significant octet first. -/
def headerOctets (len : Nat) (type flags : UInt8) (stream : UInt32) : List UInt8 :=
  let s := stream.toNat % 2 ^ 31
  [(len / 65536 % 256).toUInt8, (len / 256 % 256).toUInt8, (len % 256).toUInt8, type, flags,
   (s / 2 ^ 24 % 256).toUInt8, (s / 65536 % 256).toUInt8, (s / 256 % 256).toUInt8,
   (s % 256).toUInt8]

structure Header where
  len : Nat
  type : UInt8
  flags : UInt8
  stream : UInt32
  deriving DecidableEq, Repr

/-- Read a frame header at `pos`; the reserved bit is ignored (§4.1). -/
def readHeader (b : ByteArray) (pos : Nat) : Header :=
  { len := b[pos]!.toNat * 65536 + b[pos + 1]!.toNat * 256 + b[pos + 2]!.toNat
    type := b[pos + 3]!, flags := b[pos + 4]!
    stream := (b[pos + 5]!.toNat % 128 * 2 ^ 24 + b[pos + 6]!.toNat * 65536 +
      b[pos + 7]!.toNat * 256 + b[pos + 8]!.toNat).toUInt32 }

/-- Append the frame to `out`. The caller keeps the payload within the peer's
SETTINGS_MAX_FRAME_SIZE (at most 2^24 - 1 octets). -/
def Frame.appendTo (out : ByteArray) (f : Frame) : ByteArray :=
  let payload := body f.payload
  let (type, flags) := typeAndFlags f.payload
  out ++ (headerOctets payload.size type flags f.stream).toByteArray ++ payload

def Frame.encode (f : Frame) : ByteArray := Frame.appendTo ByteArray.empty f

/-! ## Decoder (§4.1, §6) -/

private def connErr (code : UInt32) (reason : String) : Except FrameError α :=
  .error (.connection code reason)

/-- Remove padding (§6.1): the first octet is the pad length. -/
private def unpad (padded : Bool) (p : ByteArray) (skip : Nat := 0) :
    Except FrameError ByteArray :=
  if !padded then .ok p
  else if p.size == 0 then connErr ErrorCode.frameSizeError "padded frame has no pad length"
  else
    let pad := p[0]!.toNat
    if 1 + skip + pad > p.size then connErr ErrorCode.protocolError "padding exceeds the payload"
    else .ok (p.extract 1 (p.size - pad))

private def readPriority (p : ByteArray) : Priority :=
  let word := u32At p 0
  { exclusive := word &&& 0x80000000 != 0, dependency := word &&& 0x7fffffff, weight := p[4]! }

/-- Decode one frame from its header fields and payload, with the type rules of §6. -/
def decodePayload (type flags : UInt8) (stream : UInt32) (p : ByteArray) :
    Except FrameError Payload := do
  let padded := flags &&& 0x8 != 0
  let needStream (name : String) : Except FrameError Unit :=
    if stream == 0 then connErr ErrorCode.protocolError s!"{name} frame on stream 0" else pure ()
  let needZero (name : String) : Except FrameError Unit :=
    if stream != 0 then connErr ErrorCode.protocolError s!"{name} frame on stream {stream}" else pure ()
  match type with
  | 0x0 =>
    needStream "DATA"
    let d ← unpad padded p
    return .data d (flags &&& 0x1 != 0) p.size
  | 0x1 =>
    needStream "HEADERS"
    let prio := flags &&& 0x20 != 0
    let d ← unpad padded p (if prio then 5 else 0)
    if prio then
      if d.size < 5 then connErr ErrorCode.frameSizeError "HEADERS priority is truncated"
      return .headers (d.extract 5 d.size) (flags &&& 0x1 != 0) (flags &&& 0x4 != 0)
        (some (readPriority d))
    return .headers d (flags &&& 0x1 != 0) (flags &&& 0x4 != 0) none
  | 0x2 =>
    needStream "PRIORITY"
    if p.size != 5 then throw (.stream stream ErrorCode.frameSizeError "PRIORITY length is not 5")
    return .priority (readPriority p)
  | 0x3 =>
    needStream "RST_STREAM"
    if p.size != 4 then connErr ErrorCode.frameSizeError "RST_STREAM length is not 4"
    return .rstStream (u32At p 0)
  | 0x4 =>
    needZero "SETTINGS"
    let ack := flags &&& 0x1 != 0
    if ack && p.size != 0 then connErr ErrorCode.frameSizeError "SETTINGS ACK has a payload"
    if p.size % 6 != 0 then connErr ErrorCode.frameSizeError "SETTINGS length is not a multiple of 6"
    let mut params := #[]
    for i in [0:p.size / 6] do
      let id := u16At p (6 * i)
      let value := u32At p (6 * i + 2)
      if id == SettingId.enablePush && value > 1 then
        connErr ErrorCode.protocolError "SETTINGS_ENABLE_PUSH is not 0 or 1"
      if id == SettingId.initialWindowSize && value.toNat > maxWindow then
        connErr ErrorCode.flowControlError "SETTINGS_INITIAL_WINDOW_SIZE exceeds 2^31-1"
      if id == SettingId.maxFrameSize && (value.toNat < 16384 || value.toNat > 2 ^ 24 - 1) then
        connErr ErrorCode.protocolError "SETTINGS_MAX_FRAME_SIZE is out of range"
      params := params.push (id, value)
    return .settings ack params
  | 0x5 =>
    needStream "PUSH_PROMISE"
    let d ← unpad padded p 4
    if d.size < 4 then connErr ErrorCode.frameSizeError "PUSH_PROMISE is truncated"
    return .pushPromise (u32At d 0 &&& 0x7fffffff) (d.extract 4 d.size) (flags &&& 0x4 != 0)
  | 0x6 =>
    needZero "PING"
    if p.size != 8 then connErr ErrorCode.frameSizeError "PING length is not 8"
    return .ping (flags &&& 0x1 != 0) p
  | 0x7 =>
    needZero "GOAWAY"
    if p.size < 8 then connErr ErrorCode.frameSizeError "GOAWAY is truncated"
    return .goaway (u32At p 0 &&& 0x7fffffff) (u32At p 4) (p.extract 8 p.size)
  | 0x8 =>
    if p.size != 4 then connErr ErrorCode.frameSizeError "WINDOW_UPDATE length is not 4"
    let inc := u32At p 0 &&& 0x7fffffff
    if inc == 0 then
      if stream == 0 then connErr ErrorCode.protocolError "WINDOW_UPDATE increment is 0"
      else throw (.stream stream ErrorCode.protocolError "WINDOW_UPDATE increment is 0")
    return .windowUpdate inc
  | 0x9 =>
    needStream "CONTINUATION"
    return .continuation p (flags &&& 0x4 != 0)
  | _ => return .unknown type flags p

/-- Split `buf` into complete frames; the rest (a partial frame) is returned
for the next read. A frame longer than `maxFrameSize` is a FRAME_SIZE_ERROR
(§4.2). The loop is a tail call over the frame offsets. -/
def readFrames (buf : ByteArray) (maxFrameSize : Nat) :
    Except FrameError (Array Frame × ByteArray) :=
  go (buf.size + 1) 0 #[]
where
  go : Nat → Nat → Array Frame → Except FrameError (Array Frame × ByteArray)
    | 0, pos, out => .ok (out, buf.extract pos buf.size)
    | fuel + 1, pos, out =>
      if pos + 9 > buf.size then .ok (out, buf.extract pos buf.size) else
      let header := readHeader buf pos
      let len := header.len
      if len > maxFrameSize then
        .error (.connection ErrorCode.frameSizeError s!"frame of {len} octets exceeds {maxFrameSize}")
      else if pos + 9 + len > buf.size then .ok (out, buf.extract pos buf.size) else
      let stream := header.stream
      match decodePayload header.type header.flags stream (buf.extract (pos + 9) (pos + 9 + len)) with
      | .error e => .error e
      | .ok payload => go fuel (pos + 9 + len) (out.push { stream, payload })

/-- The client connection preface (§3.4). -/
def clientPreface : ByteArray := "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n".toUTF8

#guard clientPreface.size == 24

end L4Factoidal.HTTP.H2
