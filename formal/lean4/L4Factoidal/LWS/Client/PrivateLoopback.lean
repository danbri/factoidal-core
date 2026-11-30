import L4Factoidal.LWS.Client.Wire

/-! The browser's private LWS transport. The storage and token issuer share a
reserved logical origin. The host dispatches requests inside the private
channel to the existing LWS or authorization handler. Client discovery,
token exchange and conditional writes use the same request and response records. -/

namespace L4Factoidal.LWS.Client.PrivateLoopback
open L4Factoidal

/-- An identifier for the built-in pod, independent of ports or DNS. -/
def authority : String := "foafnaut-guest.invalid"
def base : String := "https://" ++ authority ++ "/"

/-- Read an origin-form target for the private handler. Only the canonical
private origin is accepted. Query and path reach the same handler as on HTTP. -/
def target? (url : String) : Option String :=
  let iri := Syntax.parseIri url
  if iri.scheme == some "https" && iri.authority == some authority &&
      iri.fragment.isNone && url.length ≤ 2048 &&
      !url.any (fun c => c.toNat ≤ 32 || c.toNat == 127 || c == '\\') then
    let path := if iri.path.isEmpty then "/" else iri.path
    some (path ++ (iri.query.map ("?" ++ ·)).getD "")
  else none

/-- Preserve the request record at the handler boundary. Header names have
the same lowercase representation as the HTTP parser and lwsStep. -/
def request (req : Req) : Option HTTP.Request :=
  (target? req.url).map fun target =>
    { method := req.method, path := target, queryStr := "",
      headers := req.headers.map (fun (name, value) => (name.toLower, value)),
      bytes := some req.body }

/-- Responses, including refusals and redirects, go back to the client.
The caller supplies the clock and random bytes as for the ordinary transport. -/
def response (reply : HTTP.Response) (now : Nat) (random : ByteArray) : Resp :=
  { status := reply.status, headers := reply.headers, body := reply.content, now, random }

theorem request_rejects_other_authority (req : Req)
    (h : (Syntax.parseIri req.url).authority ≠ some authority) :
    request req = none := by
  simp [request, target?, h]

theorem request_retains_payload (req : Req) (out : HTTP.Request)
    (h : request req = some out) :
    out.method = req.method ∧ out.content = req.body ∧
      out.headers = req.headers.map (fun (name, value) => (name.toLower, value)) := by
  cases ht : target? req.url with
  | none => simp [request, ht] at h
  | some target =>
    simp [request, ht] at h
    subst out
    exact ⟨rfl, rfl, rfl⟩

#print axioms request_rejects_other_authority
#print axioms request_retains_payload

#guard target? base == some "/"
#guard target? (base ++ "bookmarks/?page=2") == some "/bookmarks/?page=2"
#guard target? (base ++ "#profile") == none
#guard target? "http://foafnaut-guest.invalid/" == none
#guard target? "https://foafnaut-guest.invalid.example/" == none
#guard target? "https://foafnaut-guest.invalid@localhost/" == none
#guard target? "https://foafnaut-guest.invalid\\@localhost/" == none

end L4Factoidal.LWS.Client.PrivateLoopback
