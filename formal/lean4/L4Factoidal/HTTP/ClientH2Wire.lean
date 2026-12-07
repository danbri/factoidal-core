import L4Factoidal.HTTP.ClientH1Wire
import L4Factoidal.HTTP.H2.Client

/-!
# Native HTTP/2 wire adapter and the codec choice

The host opens the connection that `ClientH1Wire` chose (address, port, TLS
name) and offers ALPN `h2` and `http/1.1` on TLS. It reports the protocol that
TLS agreed (`web_http_lean_codec`); Lean decides the codec for the connection:
HTTP/2 for `h2`, HTTP/1.1 for `http/1.1` or no ALPN (also plain `http`, which
has no HTTP/2 here), and a refusal for any other value. For HTTP/2 the host then
starts this exchange from the same wire and writes its octets.

The reply record is `ClientH1Wire.TransferReply`, with one difference in use:
on `needBytes` the bytes are octets that the host writes before its next read
(SETTINGS ACK, PING ACK, WINDOW_UPDATE, request DATA). On `complete` they are the
response body, as for HTTP/1.1. Tracking:
https://github.com/danbri/factoidal-core/issues/1330.
-/

namespace L4Factoidal.HTTP.ClientH2Wire

open Std.Http
open L4Factoidal JSON
open L4Factoidal.HTTP.H2

inductive Codec where
  | http11
  | h2
  deriving DecidableEq, Repr

/-- The codec for a connection from the ALPN protocol that TLS agreed (RFC 7301);
the empty text is "no ALPN". -/
def selectCodec (alpn : String) : Option Codec :=
  if alpn == "h2" then some .h2
  else if alpn.isEmpty || alpn == "http/1.1" then some .http11
  else none

/-- Kind: decision. Says: `h2` selects HTTP/2; no ALPN and `http/1.1` select
HTTP/1.1; every other protocol is refused. Does not say: which protocols the host
offers. -/
theorem selectCodec_spec (alpn : String) :
    (selectCodec alpn = some .h2 ↔ alpn = "h2") ∧
    (selectCodec alpn = some .http11 ↔ (alpn = "" ∨ alpn = "http/1.1")) := by
  unfold selectCodec
  by_cases h2 : alpn = "h2"
  · subst h2; simp
  · by_cases h1 : alpn = "http/1.1"
    · subst h1; simp
    · by_cases h0 : alpn = ""
      · subst h0; simp
      · simp [h2, h1, h0, String.isEmpty_iff]

/-- 1 for HTTP/1.1, 2 for HTTP/2, 0 for a refusal. -/
@[export web_http_lean_codec]
def codecCode (alpn : String) : UInt32 :=
  match selectCodec alpn with
  | some .http11 => 1
  | some .h2 => 2
  | none => 0

structure Exchange where
  id : Nat
  client : Client.Client

abbrev Reply := ClientH1Wire.TransferReply Exchange

private def num (value : Nat) : Json := .number (toString value)

private def reply (metadata : Json) (next : Option Exchange := none)
    (data : ByteArray := ByteArray.empty) (readLimit : Nat := 0) : Reply :=
  ⟨next, metadata.toString, data, readLimit⟩

private def errorReply (reason : String) : Reply := reply (.object [("error", .string reason)])

/-- Start an HTTP/2 exchange after TLS agreed `h2`: the octets to write first. -/
@[export web_http2_lean_start]
def startJson (raw : String) (bodyLimit : UInt32) : Reply :=
  let result := do
    let (id, scheme, head, body) ← ClientH1Wire.prepareRequest raw
    let limits : Client.Limits := { maxWireBytes := 64 * 1024 * 1024, maxBodyBytes := bodyLimit.toNat }
    let (client, bytes) ← (Client.start scheme head body limits).mapError
      fun e => s!"HTTP/2 request: {reprStr e}"
    pure (id, client, bytes)
  match result with
  | .error e => errorReply e
  | .ok (id, client, bytes) =>
    reply (.object [("state", .string "send"), ("id", num id), ("protocol", .string "h2"),
      ("readLimit", num client.readCapacity)]) (some ⟨id, client⟩) bytes client.readCapacity

/-- Take one read (or EOF). `needBytes` carries the octets to write first. -/
@[export web_http2_lean_receive]
def receive (exchange : Exchange) (bytes : ByteArray) (eof : Bool) : Reply :=
  let id := exchange.id
  let progress := if eof then Client.eof exchange.client else Client.receive exchange.client bytes
  match progress with
  | .needBytes client out =>
    reply (.object [("state", .string "needBytes"), ("id", num id),
      ("readLimit", num client.readCapacity)]) (some ⟨id, client⟩) out client.readCapacity
  | .complete response _ =>
    reply (ClientH1Wire.headJson "complete" id response.head) none response.body
  | .failed reason _ => errorReply s!"HTTP/2 response: {reprStr reason}"

/-! ## Checks: a wire, a canned server, the reply states -/

private def wire : String :=
  "{\"id\":7,\"method\":\"GET\",\"url\":\"https://example.com/p?q=1\",\"headers\":[],\"address\":\"192.0.2.1\",\"port\":443}"

private def serverBytes : ByteArray :=
  let block := (({} : HPACK.Encoder).encode #[(":status".toUTF8, "200".toUTF8),
    ("content-type".toUTF8, "text/html".toUTF8)]).2
  Frame.encode { stream := 0, payload := .settings false #[] } ++
  Frame.encode { stream := 1, payload := .headers block false true none } ++
  Frame.encode { stream := 1, payload := .data "<p>hi</p>".toUTF8 true 9 }

#guard codecCode "h2" == 2 && codecCode "http/1.1" == 1 && codecCode "" == 1 && codecCode "spdy/3" == 0
#guard
  let r := startJson wire (1024 * 1024)
  r.next.isSome && (r.bytes.extract 0 24).toList == clientPreface.toList &&
    r.metadata == "{\"state\":\"send\",\"id\":7,\"protocol\":\"h2\",\"readLimit\":65536}"
#guard match (startJson wire (1024 * 1024)).next with
  | some exchange =>
    let r := receive exchange serverBytes false
    r.next.isNone && r.bytes.toList == "<p>hi</p>".toUTF8.toList &&
      r.metadata == "{\"state\":\"complete\",\"id\":7,\"status\":200,\"statusText\":\"OK\",\"headers\":[[\"content-type\",\"text/html\"]]}"
  | none => false
-- needBytes carries the SETTINGS ACK to write.
#guard match (startJson wire (1024 * 1024)).next with
  | some exchange =>
    let r := receive exchange (serverBytes.extract 0 9) false
    r.next.isSome && r.bytes.toList == [0, 0, 0, 4, 1, 0, 0, 0, 0]
  | none => false
#guard match (startJson wire (1024 * 1024)).next with
  | some exchange => (receive exchange ByteArray.empty true).metadata.startsWith "{\"error\":\"HTTP/2 response"
  | none => false

#print axioms selectCodec_spec

end L4Factoidal.HTTP.ClientH2Wire
