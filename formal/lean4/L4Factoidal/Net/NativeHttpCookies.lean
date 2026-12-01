import L4Factoidal.Net.Navigation
import L4Factoidal.Net.Subresource

/-! Cookies at the native browser's direct HTTP boundary. Navigation and
subresource policy still decide which wire may be sent. This module reads
or writes the browser's session jar only for an actual HTTP hop. -/

namespace L4Factoidal.Net.NativeHttpCookies
open PageFetch

structure State where
  now : Nat
  jar : Cookies.Jar

private def maxCookies : Nat := 1024

private def bound (jar : Cookies.Jar) : Cookies.Jar :=
  { jar with cookies := jar.cookies.drop (jar.cookies.length - maxCookies) }

private theorem mem_bound {jar : Cookies.Jar} {cookie : Cookies.Cookie}
    (h : cookie ∈ (bound jar).cookies) : cookie ∈ jar.cookies := by
  dsimp only [bound] at h
  exact List.mem_of_mem_drop (i := jar.cookies.length - maxCookies) (l := jar.cookies) h

/-- Read or write the desktop profile in the existing cookie-jar format.
Session and expired entries are dropped before applying the native jar bound. -/
def persistentWireJar (wire : String) (now : Nat) : Cookies.Jar :=
  bound ((Cookies.Jar.ofWire wire).persistent now)

/-- Privacy theorem.
Says: A native cookie profile retains only cookies with an unexpired expiry.
Does not say: Where or when the host writes the resulting jar. -/
theorem persistentWireJar_no_session (wire : String) (now : Nat) (c : Cookies.Cookie)
    (h : c ∈ (persistentWireJar wire now).cookies) :
    c.expires.isSome = true ∧ Cookies.expired c now = false := by
  let restored := Cookies.Jar.ofWire wire
  change c ∈ (bound (restored.persistent now)).cookies at h
  exact Cookies.persistent_no_session restored now c (mem_bound (jar := restored.persistent now) h)

#print axioms persistentWireJar_no_session

private def cookieWire (wire : Wire) (value : String) : Wire :=
  if value.isEmpty then wire
  else { wire with headers := wire.headers ++ [("Cookie", value)] }

/-- A typed address uses the first destination's site. A document
initiator uses the existing navigation ancestry. Both remember earlier
cross-site hops when a chain returns to its starting site. -/
def navigationSameSite (entry : Navigation.Entry) : Bool :=
  if entry.initiator.isEmpty then entry.t.site ≤ 1 else entry.farthest ≤ 1

def navigationWire (tab : Navigation.Table) (state : State) : Navigation.Out → Navigation.Out
  | .wire id wire =>
    if wire.resolve || wire.tor || state.jar.cookies.isEmpty then .wire id wire else
    match tab.live.find? (·.1 == id), Cookies.siteOfUrl wire.url with
    | some (_, entry), some site =>
      let cookies := Cookies.navCookiesFor state.jar site (navigationSameSite entry) state.now wire.method
      .wire id (cookieWire wire (Cookies.navHeader cookies))
    | _, _ => .wire id wire
  | out => out

def resourceWire (tab : Subresource.Table) (state : State) : Subresource.Out → Subresource.Out
  | .wire id wire =>
    if wire.resolve || wire.tor || state.jar.cookies.isEmpty then .wire id wire else
    match tab.live.find? (·.1 == id) with
    | some (_, t) =>
      if t.phase == .main then .wire id (cookieWire wire ({ t with jar := state.jar, now := state.now }).cookieValue)
      else .wire id wire
    | none => .wire id wire
  | out => out

/-- The native transport answers one hop, never an already followed
redirect. Origin and path come from the stored transfer, not the
response's optional convenience URL. -/
def received (transfer : Transfer) (answer : Answer) : Bool :=
  transfer.phase == .main && !transfer.page.tor && !transfer.page.hostCors &&
    200 ≤ answer.status && answer.status ≤ 599 && (answer.url.isEmpty || answer.url == transfer.url)

private def cookieFields (answer : Answer) : List String :=
  answer.headers.filterMap fun (name, value) =>
    if lower name == "set-cookie" then some value else none

def navigationResponse (tab : Navigation.Table) (state : State) (id : Nat) (answer : Answer) :
    Option Cookies.Jar := do
  let (_, entry) ← tab.live.find? (·.1 == id)
  if !received entry.t answer then none else
  let fields := cookieFields answer
  if fields.isEmpty then none else
  some (bound (Cookies.navSet state.jar entry.t.url state.now fields))

def resourceResponse (tab : Subresource.Table) (state : State) (id : Nat) (answer : Answer) :
    Option Cookies.Jar := do
  let (_, t) ← tab.live.find? (·.1 == id)
  if !received t answer || !t.sendsCredentials || !(t.noCors || t.same || corsOk t answer)
      || (cookieFields answer).isEmpty then none
  else some (bound ({ t with now := state.now }.storeCookies state.jar answer))

/-- Resolving a name cannot be treated as a cookie-bearing response. -/
theorem received_not_resolution (t : Transfer) (a : Answer) (h : t.phase = .resolve) :
    received t a = false := by
  simp [received, h]

theorem navigationWire_no_tor (tab : Navigation.Table) (state : State) (id : Nat) (w : Wire)
    (h : w.tor = true) : navigationWire tab state (.wire id w) = .wire id w := by
  simp [navigationWire, h]

/-- A navigation only selects cookies of the actual hop's host and
does not send Secure on HTTP. -/
theorem selected_navigation_cookie (j : Cookies.Jar) (s : Cookies.Site) (same : Bool) (now : Nat)
    (method : String) (c : Cookies.Cookie) (h : c ∈ Cookies.navCookiesFor j s same now method) :
    c.host = s.host ∧ (c.secure = true → s.secure = true) ∧ (same = false → c.sameSite ≠ 3) := by
  have sent := (List.mem_filter.mp (List.mem_mergeSort.mp h)).2
  have safe := Cookies.sentNav_safe _ _ _ _ _ sent
  exact ⟨safe.1, safe.2.1, safe.2.2.1⟩

#print axioms received_not_resolution
#print axioms navigationWire_no_tor
#print axioms selected_navigation_cookie

private def a : String := "https://a.example"
private def b : String := "https://b.example"
private def addresses : Answer := { addresses := ["93.184.216.34"] }

private def navMain (state : State) (result : Navigation.Table × Navigation.Out) :
    Option (Navigation.Table × Nat × Wire) :=
  let (tab, out) := match result with
    | (tab, .wire id w) => if w.resolve then Navigation.answer tab id addresses else result
    | _ => result
  match navigationWire tab state out with
  | .wire id w => if w.resolve then none else some (tab, id, w)
  | _ => none

private def redirectCookies : Option Bool := do
  let initial : State := { now := 1000, jar := {} }
  let started := Navigation.start {} (a ++ "/login") "GET" "" .default none "" false
  let (tab, id, wire) ← navMain initial started
  let reply : Answer := { status := 302, headers := [
    ("Location", "/challenge"), ("Set-Cookie", "sid=1; Domain=example; Path=/; Secure; HttpOnly; SameSite=Strict"),
    ("set-cookie", "check=2; Path=/; SameSite=Lax"), ("Set-Cookie", "wrong=3; Domain=b.example; Path=/")] }
  let jar ← navigationResponse tab initial id reply
  let state := { initial with jar }
  let (tab, id, next) ← navMain state (Navigation.answer tab id reply)
  let other : Answer := { status := 302, headers := [("Location", b ++ "/r")] }
  let (tab, id, cross) ← navMain state (Navigation.answer tab id other)
  let back : Answer := { status := 302, headers := [("Location", a ++ "/back")] }
  let (tab, id, returned) ← navMain state (Navigation.answer tab id back)
  let down : Answer := { status := 302, headers := [("Location", "http://a.example/back")] }
  let (_, _, downgraded) ← navMain state (Navigation.answer tab id down)
  let site ← Cookies.siteOfUrl (a ++ "/challenge")
  let insecure := Cookies.navSet jar "http://a.example/" 1001 ["sid=overwritten; Path=/"]
  return headerGet wire.headers "cookie" == none &&
    headerGet next.headers "cookie" == some "sid=1; check=2" &&
    headerGet cross.headers "cookie" == none &&
    headerGet returned.headers "cookie" == some "check=2" &&
    headerGet downgraded.headers "cookie" == some "check=2" &&
    (Cookies.visibleCookies jar site 1001).map (·.name) == ["check"] &&
    Cookies.navCookie insecure (a ++ "/challenge") "" 1001 "GET" == "sid=1; check=2"

private def resourceMain (state : State) (result : Subresource.Table × Subresource.Out) :
    Option (Subresource.Table × Nat × Wire) :=
  let (tab, out) := match result with
    | (tab, .wire id w) => if w.resolve then Subresource.answer tab id addresses else result
    | _ => result
  match resourceWire tab state out with
  | .wire id w => if w.resolve then none else some (tab, id, w)
  | _ => none

private def resourceCookies : Option Bool := do
  let j := Cookies.navSet {} (a ++ "/") 1000 ["sid=1; Secure; HttpOnly; Path=/"]
  let j := Cookies.navSet j (b ++ "/") 1000 ["other=2; SameSite=None; Secure; Path=/"]
  let state : State := { now := 1001, jar := j }
  let page := Page.ofUrl (a ++ "/document")
  let own := Subresource.start {} page "image" (a ++ "/image") "" .default none
  let other := Subresource.start {} page "image" (b ++ "/image") "" .default none
  let credentialed := Subresource.start {} page "image" (b ++ "/image") "" .default (some true)
  let (tab, id, same) ← resourceMain state own
  let (cross, crossId, without) ← resourceMain state other
  let (cors, corsId, withCredentials) ← resourceMain state credentialed
  let reply : Answer := { status := 200, headers := [("Set-Cookie", "resource=3; SameSite=None; Secure; Path=/")] }
  let corsReply := { reply with headers := reply.headers ++
    [("Access-Control-Allow-Origin", a), ("Access-Control-Allow-Credentials", "true")] }
  let updated ← resourceResponse tab state id reply
  let corsUpdated ← resourceResponse cors state corsId corsReply
  return headerGet same.headers "cookie" == some "sid=1" &&
    headerGet without.headers "cookie" == none && headerGet withCredentials.headers "cookie" == some "other=2" &&
    (resourceResponse cross state crossId reply).isNone && (resourceResponse cors state corsId reply).isNone &&
    Cookies.navCookie updated (a ++ "/") "" 1001 "GET" == "sid=1; resource=3" &&
    Cookies.navCookie corsUpdated (b ++ "/") "" 1001 "GET" == "other=2; resource=3"

#guard redirectCookies == some true
#guard resourceCookies == some true

#guard
  let start := Navigation.start {} (a ++ "/") "GET" "" .default none "" false
  match start with
  | (tab, .wire id w) => w.resolve && (navigationResponse tab { now := 1, jar := {} } id
      { status := 200, headers := [("Set-Cookie", "ignored=1")] }).isNone
  | _ => false

#guard
  let initial := Cookies.navSet {} (a ++ "/") 1000 ["untouched=1; Path=/"]
  let full := (List.range Cookies.maxPerHost).foldl
    (fun j n => Cookies.navSet j (b ++ "/") 1000 [s!"n{n}=2; Path=/"]) initial
  let overflow := Cookies.navSet full (b ++ "/") 1000 ["overflow=3; Path=/"]
  Cookies.navCookie overflow (a ++ "/") "" 1000 "GET" == "untouched=1" &&
    (overflow.cookies.filter (·.host == "b.example")).length == Cookies.maxPerHost

end L4Factoidal.Net.NativeHttpCookies
