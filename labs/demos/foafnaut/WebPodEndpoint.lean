import WebRoute

/-! The browser's pod selection. An empty setting selects the private Guest
pod. A configured pod uses the native HTTP client and its own credentials.
Its discovery requests are bound to the selected origin. -/

namespace WebPodEndpoint
open L4Factoidal

inductive Pod where
  | guest
  | configured (root : WebRoute.Web)
  deriving Repr, BEq

def loopback (host : String) : Bool := host == "127.0.0.1" || host == "localhost"

def transportAllowed (url : WebRoute.Web) : Bool :=
  url.secure || loopback url.host

def parse (setting : String) : Except String Pod := do
  let address := setting.trimAscii.toString
  if address.isEmpty then return .guest
  if address.length > 2048 || address.any (fun c => c.toNat ≤ 32 || c.toNat == 127 || c == '\\') then
    throw "The pod address contains an invalid character or is too long."
  let iri := Syntax.parseIri address
  if iri.query.isSome || iri.fragment.isSome then
    throw "Use the pod's storage root without a query or fragment."
  let .web url ← WebRoute.readAbsolute address | throw "Enter an HTTP or HTTPS pod address."
  if url.host == "foafnaut-guest.invalid" then
    throw "Choose the built-in Guest pod for this address."
  unless url.rest.endsWith "/" do throw "Use the pod's storage root ending in /."
  unless transportAllowed url do throw "A remote pod needs HTTPS."
  return .configured url

/-- A configured pod can request its own origin. Later authorisation flows
can add explicitly approved issuer endpoints without widening this rule. -/
def permits (root : WebRoute.Web) (requestURL : String) : Bool :=
  match WebRoute.readAbsolute requestURL with
  | .ok (.web request) => transportAllowed root && request.origin == root.origin
  | _ => false

theorem plain_http_requires_loopback (url : WebRoute.Web) (h : url.secure = false) :
    transportAllowed url = loopback url.host := by
  simp [transportAllowed, h]

theorem rejects_different_origin (root request : WebRoute.Web) (url : String)
    (parsed : WebRoute.readAbsolute url = .ok (.web request)) (other : request.origin ≠ root.origin) :
    permits root url = false := by
  simp [permits, parsed, other]

#print axioms plain_http_requires_loopback
#print axioms rejects_different_origin

#guard (parse "").toOption == some .guest
#guard ((parse "https://POD.example:443/profile/").toOption.map (fun
  | .guest => ""
  | .configured root => root.url)) == some "https://pod.example/profile/"
#guard (parse "http://127.0.0.1:3000/").isOk
#guard (parse "http://localhost:3000/").isOk
#guard !(parse "http://pod.example/").isOk
#guard !(parse "http://localhost.evil.example/").isOk
#guard !(parse "https://foafnaut-guest.invalid/").isOk
#guard !(parse "https://guest:guest@pod.example/").isOk
#guard !(parse "https://pod.example/profile?next=/").isOk
#guard !(parse "https://pod.example/profile/#view").isOk
#guard !(parse "https://pod.example/profile").isOk
#guard match parse "https://pod.example/person/" with
  | .ok (.configured root) =>
    permits root "https://pod.example/.well-known/lws-configuration" &&
    !permits root "http://127.0.0.1:3000/" &&
    !permits root "https://pod.example:8443/person/" &&
    !permits root "https://pod.example.evil.example/person/"
  | _ => false

end WebPodEndpoint
