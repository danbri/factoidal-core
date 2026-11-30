import WebRoute
import L4Factoidal.JSON.Parser
import L4Factoidal.JSON.Serialize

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

/-- The local selection record carries only the resolved address. No credential or
pod resource appears in the record. Blank denotes the browser's built-in Guest. -/
def canonicalRoot : Pod → String
  | .guest => ""
  | .configured root => root.url

/-- A write must produce an address the same parser will accept on restart. -/
def select (setting : String) : Except String Pod :=
  match parse setting with
  | .error error => .error error
  | .ok proposed =>
    let canonical := canonicalRoot proposed
    match parse canonical with
    | .error error => .error error
    | .ok selected =>
      if canonicalRoot selected = canonical then .ok selected
      else .error "The pod address does not have a stable canonical form."

theorem select_accepts_canonical {setting : String} {selected : Pod}
    (h : select setting = .ok selected) :
    ∃ canonical, parse canonical = .ok selected ∧ canonicalRoot selected = canonical := by
  cases first : parse setting with
  | error error => simp [select, first] at h
  | ok proposed =>
    cases second : parse (canonicalRoot proposed) with
    | error error => simp [select, first, second] at h
    | ok actual =>
      by_cases canonical : canonicalRoot actual = canonicalRoot proposed
      · have eq : actual = selected := by simpa [select, first, second, canonical] using h
        subst selected
        exact ⟨_, second, canonical⟩
      · simp [select, first, second, canonical] at h

private def format : String := "foafnaut-pod-selection-1"

/-- Device-local bytes. This record is separate from the saved LWS Settings document. -/
def record (pod : Pod) : String :=
  (JSON.Json.object [("format",.string format),("root",.string (canonicalRoot pod))]).toString

def readRecord (source : String) : Except String Pod := do
  if source.utf8ByteSize > 16384 then throw "The local pod selection record is too large."
  let some doc@(.object fields) := JSON.parseJson? source | throw "Invalid local pod selection record."
  let some (.string address) := doc.field? "root" | throw "The local pod selection record has no root."
  if fields.length != 2 || doc.field? "format" != some (.string format) then
    throw "Unknown local pod selection record."
  let pod ← select address
  if canonicalRoot pod != address then throw "The saved pod address is not canonical."
  return pod

private def selection (pod : Pod) : JSON.Json :=
  match pod with
  | .guest => .object [("kind",.string "guest")]
  | .configured root => .object [("kind",.string "configured"),("root",.string root.url),
       ("origin",.string root.origin)]

/-- The engine serves two pure commands. A select returns device-local record bytes
for the owner process to store. A read accepts bytes or an absent record (Guest). -/
def answer (request : JSON.Json) : Except String String := do
  match request.field? "action" with
  | some (.string "storageRoot") =>
    let some (.string address) := request.field? "argument" | throw "Pod storage root required."
    let pod ← select address
    return (JSON.Json.object [("selection",selection pod),("record",.string (record pod))]).toString
  | some (.string "read") =>
    let pod ← match request.field? "record" with
      | none | some .null => pure .guest
      | some (.string bytes) => readRecord bytes
      | _ => throw "Invalid local pod selection record."
    return (JSON.Json.object [("selection",selection pod)]).toString
  | _ => throw "Unknown pod selection action."

#print axioms select_accepts_canonical

#guard (readRecord (record .guest)).toOption == some .guest
#guard match select "https://POD.example:443/profile/" with
  | .ok pod => canonicalRoot pod == "https://pod.example/profile/" && (readRecord (record pod)).toOption == some pod
  | .error _ => false
#guard !(readRecord "{\"format\":\"foafnaut-pod-selection-1\",\"root\":\"https://POD.example/\"}").isOk
#guard !(readRecord "{\"format\":\"other\",\"root\":\"\"}").isOk
#guard (answer (.object [("action",.string "read")])).toOption ==
  some "{\"selection\":{\"kind\":\"guest\"}}"
#guard !(answer (.object [("action",.string "storageRoot"),("argument",.string "http://pod.example/")])).isOk

end WebPodEndpoint
