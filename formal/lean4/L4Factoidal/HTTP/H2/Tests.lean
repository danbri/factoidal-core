import L4Factoidal.HTTP.H2.Client

/-!
# HTTP/2 frame and client checks

Frame round trips and the frame rules of RFC 9113 §4 and §6; client exchanges
against canned server byte transcripts, built from frames and HPACK blocks:
the preface and SETTINGS exchange, HEADERS with CONTINUATION, DATA with flow
control, interim responses, trailers, PING, GOAWAY, RST_STREAM, and the
connection and stream errors the client must detect. Every check is a `#guard`
that runs at build time.
-/

namespace L4Factoidal.HTTP.H2.Tests

open Std.Http
open L4Factoidal.HTTP.H2

/-! ## Frames -/

private def sample : List Frame := [
  { stream := 1, payload := .data "hello".toUTF8 true 5 },
  { stream := 3, payload := .headers (ByteArray.mk #[0x82, 0x86]) false true none },
  { stream := 3, payload := .headers (ByteArray.mk #[0x88]) true false
      (some { exclusive := true, dependency := 1, weight := 15 }) },
  { stream := 5, payload := .priority { exclusive := false, dependency := 3, weight := 200 } },
  { stream := 1, payload := .rstStream ErrorCode.cancel },
  { stream := 0, payload := .settings false #[(SettingId.enablePush, 0), (SettingId.maxFrameSize, 20000)] },
  { stream := 0, payload := .settings true #[] },
  { stream := 1, payload := .pushPromise 2 (ByteArray.mk #[0x82]) true },
  { stream := 0, payload := .ping false (ByteArray.mk #[1, 2, 3, 4, 5, 6, 7, 8]) },
  { stream := 0, payload := .goaway 7 ErrorCode.enhanceYourCalm "slow".toUTF8 },
  { stream := 0, payload := .windowUpdate 1000 },
  { stream := 1, payload := .windowUpdate 0x7fffffff },
  { stream := 3, payload := .continuation (ByteArray.mk #[0x84]) true },
  { stream := 9, payload := .unknown 0xfa 0x3 "x".toUTF8 }]

private def encodeAll (frames : List Frame) : ByteArray :=
  frames.foldl Frame.appendTo ByteArray.empty

-- Encode, read back and encode again: the same octets, all frames, no rest.
#guard match readFrames (encodeAll sample) defaultMaxFrameSize with
  | .ok (frames, rest) => rest.isEmpty && frames.size == sample.length &&
      (encodeAll frames.toList).toList == (encodeAll sample).toList
  | .error _ => false
-- A partial frame stays in the buffer, at every cut point.
#guard (List.range (encodeAll sample).size).all fun cut =>
  match readFrames ((encodeAll sample).extract 0 cut) defaultMaxFrameSize with
  | .ok (frames, rest) => (encodeAll frames.toList).size + rest.size == cut
  | .error _ => false
-- Frame header layout (§4.1): length 5, type DATA, END_STREAM, stream 1.
#guard (Frame.encode (sample[0]!)).toList.take 9 == [0, 0, 5, 0, 1, 0, 0, 0, 1]

private def raw (type flags : UInt8) (stream : UInt32) (payload : ByteArray) : ByteArray :=
  let len := payload.size
  pushU32 ((((ByteArray.empty.push (len >>> 16).toUInt8).push (len >>> 8).toUInt8).push
    len.toUInt8).push type |>.push flags) stream ++ payload

private def errorCode (bytes : ByteArray) : Option UInt32 :=
  match readFrames bytes defaultMaxFrameSize with
  | .error (.connection code _) => some code
  | .error (.stream _ code _) => some code
  | .ok _ => none

-- §6.1 padding: removed on read; the flow length counts the whole payload.
#guard match readFrames (raw 0x0 0x9 1 (ByteArray.mk #[2, 0x61, 0x62, 0, 0])) 16384 with
  | .ok (#[{ payload := .data d true 5, .. }], _) => d.toList == [0x61, 0x62]
  | _ => false
#guard errorCode (raw 0x0 0x8 1 (ByteArray.mk #[4, 0x61, 0, 0])) == some ErrorCode.protocolError
-- Stream id rules, lengths and values.
#guard errorCode (raw 0x0 0x0 0 "x".toUTF8) == some ErrorCode.protocolError
#guard errorCode (raw 0x4 0x0 1 ByteArray.empty) == some ErrorCode.protocolError
#guard errorCode (raw 0x4 0x1 0 (ByteArray.mk #[0, 0, 0, 0, 0, 0])) == some ErrorCode.frameSizeError
#guard errorCode (raw 0x4 0x0 0 (ByteArray.mk #[0, 2, 0, 0, 0, 2])) == some ErrorCode.protocolError
#guard errorCode (raw 0x4 0x0 0 (ByteArray.mk #[0, 4, 0x80, 0, 0, 0])) == some ErrorCode.flowControlError
#guard errorCode (raw 0x4 0x0 0 (ByteArray.mk #[0, 5, 0, 0, 0x10, 0])) == some ErrorCode.protocolError
#guard errorCode (raw 0x4 0x0 0 (ByteArray.mk #[0, 5])) == some ErrorCode.frameSizeError
#guard errorCode (raw 0x6 0x0 0 (ByteArray.mk #[1, 2, 3, 4, 5, 6, 7])) == some ErrorCode.frameSizeError
#guard errorCode (raw 0x8 0x0 0 (ByteArray.mk #[0, 0, 0, 0])) == some ErrorCode.protocolError
#guard errorCode (raw 0x8 0x0 1 (ByteArray.mk #[0, 0, 0, 0])) == some ErrorCode.protocolError
#guard errorCode (raw 0x3 0x0 1 (ByteArray.mk #[0, 0, 0])) == some ErrorCode.frameSizeError
#guard errorCode (raw 0x7 0x0 0 (ByteArray.mk #[0, 0, 0, 0])) == some ErrorCode.frameSizeError
#guard errorCode (raw 0x9 0x4 0 ByteArray.empty) == some ErrorCode.protocolError
-- §4.2: a frame larger than SETTINGS_MAX_FRAME_SIZE.
#guard errorCode (raw 0x0 0x0 1 (ByteArray.mk (Array.replicate 16385 0))) == some ErrorCode.frameSizeError
-- A header block of 40,000 octets leaves as HEADERS and two CONTINUATION frames.
#guard
  let block := ByteArray.mk (Array.replicate 40000 0x82)
  match readFrames (Client.appendHeaderBlock ByteArray.empty 1 block true 16384) 16384 with
  | .ok (#[{ payload := .headers a true false none, .. }, { payload := .continuation b false, .. },
      { payload := .continuation c true, .. }], rest) =>
    rest.isEmpty && a.size == 16384 && b.size == 16384 && c.size == 7232
  | _ => false

/-! ## Client exchanges -/

open Client

private def requestFor (method : Method) (extra : List (String × String) := []) : Request.Head :=
  { method, version := .v11, uri := RequestTarget.parse! "/a/b?c=1"
    headers := extra.foldl (fun h (n, v) => h.insert! n v)
      (({} : Headers).insert! "Host" "example.com") }

/-- The server side: frames with a response header block from a fresh encoder. -/
private def respBlock (fields : List (String × String)) : ByteArray :=
  (({} : HPACK.Encoder).encode (fields.map fun (n, v) => (n.toUTF8, v.toUTF8)).toArray).2

private def serverSettings : ByteArray :=
  Frame.encode { stream := 0, payload := .settings false #[(SettingId.maxConcurrentStreams, 100)] }

private def f (stream : UInt32) (payload : Payload) : ByteArray := Frame.encode { stream, payload }

private def okResponse : ByteArray :=
  serverSettings ++ f 0 (.settings true #[]) ++
  f 1 (.headers (respBlock [(":status", "200"), ("content-type", "text/plain"),
    ("content-length", "11")]) false true none) ++
  f 1 (.data "hello ".toUTF8 false 6) ++ f 1 (.data "world".toUTF8 true 5)

/-- Run an exchange: the server octets in the given pieces, then EOF if asked. -/
private def run (pieces : List ByteArray) (request : Request.Head := requestFor .get)
    (body : ByteArray := ByteArray.empty) (endOfStream : Bool := false) (limits : Limits := {}) :
    Progress × ByteArray :=
  match start "https" request body limits with
  | .error e => (.failed e ByteArray.empty, ByteArray.empty)
  | .ok (client, first) =>
    let (state, sent) := pieces.foldl (fun (state, sent) bytes =>
      match state with
      | .needBytes c _ => match receive c bytes with
        | .needBytes c out => (.needBytes c out, sent ++ out)
        | .complete r out => (.complete r out, sent ++ out)
        | .failed e out => (.failed e out, sent ++ out)
      | _ => (state, sent)) (Progress.needBytes client ByteArray.empty, first)
    match state with
    | .needBytes c _ => if endOfStream then (eof c, sent) else (state, sent)
    | _ => (state, sent)

private def completes (p : Progress × ByteArray) (code : UInt16) (body : String) : Bool :=
  match p.1 with
  | .complete r _ => r.head.status.toCode == code && r.body.toList == body.toUTF8.toList &&
      r.head.version == .v20
  | _ => false

private def failsWith (p : Progress × ByteArray) (e : Failure) : Bool :=
  match p.1 with
  | .failed got _ => got == e
  | _ => false

private def failsConnection (p : Progress × ByteArray) (code : UInt32) : Bool :=
  match p.1 with
  | .failed (.connection got _) _ => got == code
  | _ => false

private def failsStream (p : Progress × ByteArray) (code : UInt32) : Bool :=
  match p.1 with
  | .failed (.stream got _) _ => got == code
  | _ => false

/-- The frames the client sent after the preface. -/
private def sentFrames (sent : ByteArray) : Array Frame :=
  match readFrames (sent.extract clientPreface.size sent.size) (2 ^ 24 - 1) with
  | .ok (frames, _) => frames
  | .error _ => #[]

-- The opening: preface, SETTINGS (push off), WINDOW_UPDATE, then HEADERS with
-- END_STREAM whose block decodes to the pseudo-header fields in order.
#guard match start "https" (requestFor .get [("Accept", "text/html")]) ByteArray.empty with
  | .error _ => false
  | .ok (_, out) =>
    (out.extract 0 24).toList == clientPreface.toList &&
    match (sentFrames out).toList with
    | [{ stream := 0, payload := .settings false ps }, { stream := 0, payload := .windowUpdate w },
       { stream := 1, payload := .headers block true true none }] =>
      ps.contains (SettingId.enablePush, 0) && w.toNat == 1024 * 1024 - 65535 &&
      match ({} : HPACK.Decoder).decode block with
      | .ok (_, fields) => fields.toList.map (fun (n, v) => (String.fromUTF8! n, String.fromUTF8! v)) ==
          [(":method", "GET"), (":scheme", "https"), (":authority", "example.com"),
           (":path", "/a/b?c=1"), ("accept", "text/html")]
      | .error _ => false
    | _ => false

-- A complete exchange in one read; the client acknowledges the server SETTINGS.
#guard completes (run [okResponse]) 200 "hello world"
#guard (sentFrames (run [okResponse]).2).any fun fr =>
  match fr.payload with | .settings true _ => true | _ => false
-- The same octets one at a time.
#guard completes (run (okResponse.toList.map fun b => ByteArray.mk #[b])) 200 "hello world"
-- The response fields reach the head; :status does not.
#guard match (run [okResponse]).1 with
  | .complete r _ => r.head.headers.toArray.toList.map (fun (n, v) => (n.value, toString v)) ==
      [("content-type", "text/plain"), ("content-length", "11")]
  | _ => false

-- A 103 interim response, then the final response with a CONTINUATION and trailers.
#guard
  let block := respBlock [(":status", "200"), ("x-a", "1"), ("x-b", "2")]
  completes (run [serverSettings ++
    f 1 (.headers (respBlock [(":status", "103"), ("link", "</s.css>; rel=preload")]) false true none) ++
    f 1 (.headers (block.extract 0 3) false false none) ++
    f 1 (.continuation (block.extract 3 block.size) true) ++
    f 1 (.data "ok".toUTF8 false 2) ++
    f 1 (.headers (respBlock [("x-checksum", "abc")]) true true none)]) 200 "ok"
-- HEADERS with END_STREAM and no body (204).
#guard completes (run [serverSettings ++ f 1 (.headers (respBlock [(":status", "204")]) true true none)])
  204 ""
-- HEAD completes at the head even with a Content-Length.
#guard completes (run (request := requestFor .head)
  [serverSettings ++ f 1 (.headers (respBlock [(":status", "200"), ("content-length", "500")]) false true none)])
  200 ""
-- PING is answered with the same payload; PRIORITY and unknown frames are ignored.
#guard
  let ping := ByteArray.mk #[9, 8, 7, 6, 5, 4, 3, 2]
  let r := run [serverSettings ++ f 0 (.ping false ping) ++
    f 1 (.priority { exclusive := false, dependency := 0, weight := 3 }) ++
    f 0 (.unknown 0xee 0 "?".toUTF8) ++ okResponse.extract serverSettings.size okResponse.size]
  completes r 200 "hello world" &&
    (sentFrames r.2).any fun fr => match fr.payload with
      | .ping true p => p.toList == ping.toList | _ => false

-- Request body: 100,000 octets. The initial windows (65,535) admit part of it;
-- WINDOW_UPDATE frames release the rest. DATA frames are at most 16,384 octets.
#guard
  let body := ByteArray.mk (Array.replicate 100000 0x7a)
  let r := run (request := requestFor .post) (body := body)
    [serverSettings, f 0 (.windowUpdate 100000) ++ f 1 (.windowUpdate 100000),
     f 1 (.headers (respBlock [(":status", "201")]) true true none)]
  let datas := (sentFrames r.2).toList.filterMap fun fr =>
    match fr.payload with | .data d e _ => some (d.size, e) | _ => none
  completes r 201 "" && (datas.map (·.1)).sum == 100000 && datas.all (·.1 ≤ 16384) &&
    (datas.map (·.2)) == (List.replicate (datas.length - 1) false ++ [true])
-- Before the WINDOW_UPDATE frames only 65,535 octets leave.
#guard match start "https" (requestFor .post) (ByteArray.mk (Array.replicate 100000 0x7a)) with
  | .ok (_, out) => ((sentFrames out).toList.filterMap fun fr =>
      match fr.payload with | .data d _ _ => some d.size | _ => none).sum == 65535
  | .error _ => false
-- The receive window is given back when half is used.
#guard
  let chunk := f 1 (.data (ByteArray.mk (Array.replicate 16000 0x61)) false 16000)
  let r := run (limits := { receiveWindow := 65535 }) [serverSettings ++
    f 1 (.headers (respBlock [(":status", "200")]) false true none), chunk, chunk, chunk,
    chunk, chunk, f 1 (.data ByteArray.empty true 0)]
  completes r 200 (String.ofList (List.replicate 80000 'a')) &&
    (sentFrames r.2).any fun fr => match fr.payload with | .windowUpdate _ => fr.stream == 1 | _ => false

-- Errors the client must detect.
#guard failsConnection (run [okResponse.extract serverSettings.size okResponse.size])
  ErrorCode.protocolError                                        -- no server preface
#guard failsConnection (run [serverSettings ++ f 1 (.pushPromise 2 (respBlock [(":method", "GET")]) true)])
  ErrorCode.protocolError                                        -- push is disabled
#guard failsConnection (run [serverSettings ++ f 3 (.headers (respBlock [(":status", "200")]) true true none)])
  ErrorCode.protocolError                                        -- idle stream
#guard failsConnection (run [serverSettings ++
    f 1 (.headers (respBlock [(":status", "200")]) false false none) ++ f 0 (.ping false (ByteArray.mk #[0,0,0,0,0,0,0,0]))])
  ErrorCode.protocolError                                        -- frame inside a header block
#guard failsConnection (run [serverSettings ++ f 1 (.headers (ByteArray.mk #[0xff]) true true none)])
  ErrorCode.compressionError                                     -- bad HPACK
#guard failsStream (run [serverSettings ++ f 1 (.headers (respBlock [(":status", "200"), ("Upper", "x")]) true true none)])
  ErrorCode.protocolError                                        -- uppercase field name
#guard failsStream (run [serverSettings ++ f 1 (.headers (respBlock [("x", "1"), (":status", "200")]) true true none)])
  ErrorCode.protocolError                                        -- pseudo-header after a field
#guard failsStream (run [serverSettings ++ f 1 (.headers (respBlock [(":status", "200"), ("connection", "close")]) true true none)])
  ErrorCode.protocolError                                        -- connection-specific field
#guard failsStream (run [serverSettings ++
    f 1 (.headers (respBlock [(":status", "200"), ("content-length", "3")]) false true none) ++
    f 1 (.data "toolong".toUTF8 true 7)])
  ErrorCode.protocolError                                        -- Content-Length mismatch
#guard failsStream (run [serverSettings ++ f 1 (.data "x".toUTF8 true 1)])
  ErrorCode.protocolError                                        -- DATA before HEADERS
#guard failsWith (run [serverSettings ++ f 1 (.rstStream ErrorCode.refusedStream)])
  (.reset ErrorCode.refusedStream)
#guard failsWith (run [serverSettings ++ f 0 (.goaway 0 ErrorCode.noError ByteArray.empty)])
  (.refused ErrorCode.noError)
#guard failsWith (run [okResponse.extract 0 (okResponse.size - 3)] (endOfStream := true)) .truncated
#guard failsWith (run [okResponse] (limits := { maxBodyBytes := 5 })) .bodyLimit
#guard failsWith (run [okResponse] (limits := { maxWireBytes := 40, maxBodyBytes := 40 })) .wireLimit
-- A GOAWAY that covers stream 1 lets the response finish.
#guard completes (run [serverSettings ++ f 0 (.goaway 1 ErrorCode.noError ByteArray.empty) ++
    okResponse.extract serverSettings.size okResponse.size]) 200 "hello world"
-- CONTINUATION flood: 33 empty CONTINUATION frames end the connection (§10.5).
#guard failsConnection (run [serverSettings ++
    f 1 (.headers (respBlock [(":status", "200")]) false false none) ++
    (List.range 33).foldl (fun acc _ => acc ++ f 1 (.continuation ByteArray.empty false)) ByteArray.empty])
  ErrorCode.enhanceYourCalm
#guard completes (run [serverSettings ++
    f 1 (.headers (respBlock [(":status", "200")]) true false none) ++
    (List.range 31).foldl (fun acc _ => acc ++ f 1 (.continuation ByteArray.empty false)) ByteArray.empty ++
    f 1 (.continuation ByteArray.empty true)]) 200 ""
-- A connection error sends GOAWAY with its code.
#guard (sentFrames (run [serverSettings ++ f 1 (.pushPromise 2 ByteArray.empty true)]).2).any
  fun fr => match fr.payload with | .goaway 0 code _ => code == ErrorCode.protocolError | _ => false
-- Requests the client refuses to start.
#guard match start "https" (requestFor .get [("Connection", "keep-alive")]) ByteArray.empty with
  | .error (.invalidRequest _) => true | _ => false
#guard match start "ftp" (requestFor .get) ByteArray.empty with
  | .error (.invalidRequest _) => true | _ => false

end L4Factoidal.HTTP.H2.Tests
