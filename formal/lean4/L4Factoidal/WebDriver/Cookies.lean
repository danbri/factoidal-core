/-
L4Factoidal.WebDriver.Cookies: the cookie commands of WebDriver (W3C WebDriver §14: Get All
Cookies, Get Named Cookie, Add Cookie, Delete Cookie, Delete All Cookies) on the page
session's cookie jar (`L4Factoidal.Net.Cookies`).

A cookie of the jar is its host's (the jar keeps no `Domain` attribute: `Net.Cookies`
"Decisions"), so the `domain` of a serialized cookie is that host. Add Cookie accepts a
`domain` that the document's host domain-matches (a leading `.` is ignored) and keeps the
cookie for the host alone, as `Net.Cookies` does for `Set-Cookie`; any other `domain` is
`invalid cookie domain`. WebDriver is not a page script: it sees and sets `HttpOnly`
cookies, and it may replace one.

Proved: `add_averse` (a document that is not http or https cannot get a cookie: `invalid
cookie domain`), `deleteAll_none` (after Delete All Cookies no cookie is associated with the
document), `named_missing` (Get Named Cookie of a name that no associated cookie has is
`no such cookie`).
Tested: `#guard`s below, from `webdriver/tests/classic/add_cookie` and `get_named_cookie`.
-/
import L4Factoidal.WebDriver.Errors
import L4Factoidal.WebDriver.Protocol
import L4Factoidal.Net.Cookies

namespace L4Factoidal.WebDriver.Cookies
open L4Factoidal.JSON
open L4Factoidal.Net.Cookies (Cookie Jar Site)

/-- The `sameSite` of a serialized cookie: 1 `None`, 3 `Strict`; a cookie that gave none is
`Lax`, as the jar treats it. -/
def sameSiteName : Nat → String
  | 1 => "None"
  | 3 => "Strict"
  | _ => "Lax"

/-- "Serialize a cookie" (§14, the table for cookie conversion). -/
def toJson (c : Cookie) : Json :=
  .object ([("name", .string c.name), ("value", .string c.value), ("path", .string c.path),
    ("domain", .string c.host), ("secure", .bool c.secure), ("httpOnly", .bool c.httpOnly)] ++
    (match c.expires with | some t => [("expiry", .number (toString t))] | none => []) ++
    [("sameSite", .string (sameSiteName c.sameSite))])

/-- A cookie associated with the document of `site` at `now` (§14 "associated cookies"): its
host, a path that the document's path matches, not `Secure` on a document that is not
secure, not ended. `HttpOnly` cookies are associated too. -/
def associated (site : Site) (now : Nat) (c : Cookie) : Bool :=
  c.host == site.host && Net.Cookies.pathMatch site.path c.path && (!c.secure || site.secure) &&
    !Net.Cookies.expired c now

def averse : Error := { code := .invalidCookieDomain, message := "the document has no cookies (it is not http or https)" }
def noCookie : Error := { code := .noSuchCookie, message := "no such cookie" }
def bad (m : String) : Error := { code := .invalidArgument, message := m }

/-- Get All Cookies (§14.1). -/
def all (site : Option Site) (jar : Jar) (now : Nat) : Except Error Json :=
  match site with
  | none => .ok (.array [])
  | some site => .ok (.array ((jar.cookies.filter (associated site now)).map toJson))

/-- Get Named Cookie (§14.2). -/
def named (site : Option Site) (jar : Jar) (now : Nat) (name : String) : Except Error Json :=
  match site with
  | none => .error noCookie
  | some site =>
    match jar.cookies.find? (fun c => associated site now c && c.name == name) with
    | some c => .ok (toJson c)
    | none => .error noCookie

/-- A member of the cookie: absent or `null` is `none`. -/
def opt (o : Json) (k : String) : Option Json :=
  match o.field? k with
  | none | some .null => none
  | some j => some j

def optString (o : Json) (k : String) : Except Error (Option String) :=
  match opt o k with
  | none => .ok none
  | some (.string s) => .ok (some s)
  | some _ => .error (bad (k ++ " is not a string"))

def optBool (o : Json) (k : String) : Except Error Bool :=
  match opt o k with
  | none => .ok false
  | some (.bool b) => .ok b
  | some _ => .error (bad (k ++ " is not a boolean"))

/-- The host the cookie is for, from its `domain`: absent, the document's host; else the
domain without a leading `.`, which the host must domain-match (§14.3 step 6). -/
def hostFor (site : Site) (domain : Option String) : Except Error String :=
  match domain with
  | none => .ok site.host
  | some d =>
    let d := Net.Cookies.lower (if d.startsWith "." then (d.drop 1).toString else d)
    if Net.Cookies.domainMatch site.host d then .ok site.host
    else .error { code := .invalidCookieDomain, message := d ++ " is not the document's domain" }

/-- The jar with `c` in it: a cookie of the same name, host and path is replaced, keeping its
place in the order of creation. -/
def store (jar : Jar) (c : Cookie) : Jar :=
  let old := jar.cookies.find? (Net.Cookies.sameKey · c)
  let rest := jar.cookies.filter fun o => !Net.Cookies.sameKey o c
  { cookies := rest ++ [{ c with created := (old.map (·.created)).getD jar.next }], next := jar.next + 1 }

/-- Add Cookie (§14.3): the body's `cookie` checked, then stored. -/
def add (site : Option Site) (jar : Jar) (body : Json) : Except Error Jar := do
  let o ← match body.field? "cookie" with
    | some (.object fs) => pure (Json.object fs)
    | _ => throw (bad "cookie is not an object")
  let site ← match site with
    | some s => pure s
    | none => throw averse
  let name ← match o.field? "name" with
    | some (.string s) => pure s
    | _ => throw (bad "name is not a string")
  let value ← match o.field? "value" with
    | some (.string s) => pure s
    | _ => throw (bad "value is not a string")
  let path := (← optString o "path").getD "/"
  let host ← hostFor site (← optString o "domain")
  let secure ← optBool o "secure"
  let httpOnly ← optBool o "httpOnly"
  let expires ← match opt o "expiry" with
    | none => pure none
    | some j => match Protocol.safeInteger j with
      | some t => pure (some t)
      | none => throw (bad "expiry is not an integer from 0 to 2^53 - 1")
  let sameSite ← match opt o "sameSite" with
    | none => pure 1
    | some (.string "None") => pure 1
    | some (.string "Lax") => pure 2
    | some (.string "Strict") => pure 3
    | some _ => throw (bad "sameSite is not None, Lax or Strict")
  return store jar { name, value, host, path, secure, httpOnly, expires, sameSite }

/-- Delete Cookie (§14.4): the associated cookies of that name leave the jar. -/
def delete (site : Option Site) (jar : Jar) (now : Nat) (name : String) : Jar :=
  match site with
  | none => jar
  | some site => { jar with cookies := jar.cookies.filter fun c => !(associated site now c && c.name == name) }

/-- Delete All Cookies (§14.5): every associated cookie leaves the jar. -/
def deleteAll (site : Option Site) (jar : Jar) (now : Nat) : Jar :=
  match site with
  | none => jar
  | some site => { jar with cookies := jar.cookies.filter fun c => !associated site now c }

/-- A cookie command of the session's page: the jar after it and its answer; `none` for a
command that is not one of §14. `params`: the path's variables (the cookie's name). -/
def command (c : Protocol.Command) (params : List String) (body : Json) (site : Option Site) (jar : Jar)
    (now : Nat) : Option (Jar × Except Error Json) :=
  match c with
  | .getAllCookies => some (jar, all site jar now)
  | .getNamedCookie => some (jar, named site jar now (params.headD ""))
  | .addCookie => some (match add site jar body with
    | .ok j => (j, .ok .null)
    | .error e => (jar, .error e))
  | .deleteCookie => some (delete site jar now (params.headD ""), .ok .null)
  | .deleteAllCookies => some (deleteAll site jar now, .ok .null)
  | _ => none

/-! ## Theorems -/

/-- Cookie-averse documents. Says: Add Cookie on a document that is not http or https
answers `invalid cookie domain` whenever the body has a cookie object. Does not say: which
documents the host calls averse (`Net.Cookies.siteOfUrl`). -/
theorem add_averse (jar : Jar) (fs : List (String × Json)) (body : Json)
    (h : body.field? "cookie" = some (.object fs)) : add none jar body = .error averse := by
  simp [add, h, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- Delete All Cookies. Says: afterwards no cookie of the jar is associated with the
document. -/
theorem deleteAll_none (site : Site) (jar : Jar) (now : Nat) :
    ∀ c ∈ (deleteAll (some site) jar now).cookies, associated site now c = false := by
  intro c hc
  simp [deleteAll, List.mem_filter] at hc
  simpa using hc.2

/-- No such cookie. Says: Get Named Cookie of a name that no associated cookie has is
`no such cookie`. -/
theorem named_missing (site : Site) (jar : Jar) (now : Nat) (name : String)
    (h : jar.cookies.find? (fun c => associated site now c && c.name == name) = none) :
    named (some site) jar now name = .error noCookie := by
  simp [named, h]

/-! ## Tests -/

private def site : Site := { host := "web-platform.test", path := "/common/blank.html", secure := false }
private def cookie (fs : List (String × Json)) : Json := .object [("cookie", .object fs)]

#guard match add (some site) {} (cookie [("name", .string "foo"), ("value", .string "bar")]) with
  | .ok j => match named (some site) j 0 "foo" with
    | .ok c => c.field? "domain" == some (.string "web-platform.test") && c.field? "sameSite" == some (.string "None")
    | .error _ => false
  | .error _ => false
#guard match add (some site) {} (cookie [("name", .string "foo"), ("value", .string "bar"), ("domain", .string "example.com")]) with
  | .error e => e.code == .invalidCookieDomain
  | .ok _ => false
#guard match add (some site) {} (cookie [("name", .string "foo"), ("value", .string "bar"), ("domain", .string ".web-platform.test")]) with
  | .ok j => j.cookies.length == 1
  | .error _ => false
#guard match add (some site) {} (cookie [("name", .string "foo"), ("value", .string "bar"), ("sameSite", .string "invalid")]) with
  | .error e => e.code == .invalidArgument
  | .ok _ => false
#guard match add none {} (cookie [("name", .string "foo"), ("value", .string "bar")]) with
  | .error e => e.code == .invalidCookieDomain
  | .ok _ => false
#guard match add (some site) {} (cookie [("name", .string "foo"), ("value", .string "bar"), ("expiry", .number "-1")]) with
  | .error e => e.code == .invalidArgument
  | .ok _ => false
#guard match named (some site) {} 0 "x" with
  | .error e => e.code == .noSuchCookie
  | .ok _ => false
#guard match add (some site) {} (cookie [("name", .string "a"), ("value", .string "1")]) with
  | .ok j => (deleteAll (some site) j 0).cookies.isEmpty && (delete (some site) j 0 "a").cookies.isEmpty
  | .error _ => false

end L4Factoidal.WebDriver.Cookies
