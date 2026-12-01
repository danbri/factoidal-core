/-
Remote iframe admission for the native byte transport. The frame tree supplies
the container, all ancestor origins, the inherited sandbox and a fresh opaque
origin id. A raw reply cannot choose the URL or the document's origin.
See docs/20261201-bubblewrap-frame-admission.md.
-/
import L4Factoidal.HTML.CspSource
import L4Factoidal.HTML.Frames
import L4Factoidal.HTML.ReferrerSource
import L4Factoidal.Net.Navigation
import L4Factoidal.WHATWG.MimeType

namespace L4Factoidal.Net.FrameNavigation
open L4Factoidal.WHATWG
open L4Factoidal.HTML
open L4Factoidal.Net.PageFetch (Page Transfer Wire Answer Step)

abbrev Headers := List (String × String)

/-- Engine-owned state at the nearest container document. The nearest ancestor
is explicit, so a nested navigation cannot accidentally check an empty chain. -/
structure Container where
  page : Page
  url : String
  origin : Frames.Origin
  above : List Frames.Origin := []
  flags : Frames.SandboxFlags := {}
  sandbox : Option String := none
  policies : List CspPolicy.Policy := []
  referrer : ReferrerPolicy.Policy := .default
  freshOrigin : Nat

def Container.chain (c : Container) : List Frames.Origin := c.origin :: c.above

/-- Response CSP fields plus the effective declared meta policies in this
document. Meta cannot set frame-ancestors or sandbox (Xhr.cspOf). -/
def documentPolicies (headers : Headers) (dom : DOM.Dom) (doc : Nat) : List CspPolicy.Policy :=
  Xhr.cspOf (PageFetch.headerAll headers "content-security-policy")
    (PageFetch.headerAll headers "content-security-policy-report-only") (HTML.CspSource.metaText dom doc)

/-- The iframe attribute overrides its document's meta and response referrer policies. -/
def referrerPolicy (headers : Headers) (dom : DOM.Dom) (doc : Nat) (declared : Option String := none) :
    ReferrerPolicy.Policy :=
  ((declared.bind ReferrerPolicy.Policy.ofAttribute).orElse fun _ =>
    (HTML.ReferrerSource.metaPolicy dom doc).orElse fun _ =>
      ReferrerPolicy.Policy.ofHeader (PageFetch.headerAll headers "referrer-policy")).getD .default

/-- Consult the container's CSP and mixed-content/egress policy before
planning an initial request or sending any redirect hop. The declaration
covers HTTP(S) tuple-origin containers. -/
def permitsTarget (c : Container) (target : URL.Url) (redirected : Bool) : Bool :=
  match URL.parseUrl c.url with
  | none => false
  | some owner =>
    PageFetch.mayConnect c.page target && !c.page.hostCors &&
      c.page.origin == c.origin.serialize && PageFetch.sameOrigin c.page owner &&
      !target.includesCredentials &&
      !CspPolicy.blocksRequest c.policies "frame-src" (Xhr.cspSelf c.page)
        (Xhr.cspUrl target) redirected

theorem permitsTarget_egress (c : Container) (u : URL.Url) (hop : Bool)
    (h : permitsTarget c u hop = true) : PageFetch.mayConnect c.page u = true := by
  unfold permitsTarget at h
  split at h
  · contradiction
  · simp only [Bool.and_eq_true] at h
    exact h.1.1.1.1.1

/-- The resource URL is the final checked URL. Ancestor comparison uses each
active origin, including opaque sandbox origins, and does not use ancestor paths. -/
def allowsAncestor (resource : Csp.Url) (sources : List Csp.Source) : Frames.Origin → Bool
  | .opaque _ => false
  | .tuple scheme host port => Csp.allows sources resource { scheme, host, port, path := "/" }

/-- Only a response's enforced headers contribute a frame-ancestors directive.
A report-only header or a meta declaration never overrides XFO. -/
def ancestorDirectives (headers : Headers) : List CspPolicy.Directive :=
  (CspPolicy.parseList (PageFetch.headerAll headers "content-security-policy")).filterMap
    (·.directiveFor "frame-ancestors")

def ancestorsAllowed (resource : Csp.Url) (ds : List CspPolicy.Directive)
    (chain : List Frames.Origin) : Bool :=
  ds.all fun d => chain.all (allowsAncestor resource d.sources)

theorem ancestorsAllowed_all (resource : Csp.Url) (ds : List CspPolicy.Directive)
    (chain : List Frames.Origin) (d : CspPolicy.Directive) (o : Frames.Origin)
    (hd : d ∈ ds) (ho : o ∈ chain) (h : ancestorsAllowed resource ds chain = true) :
    allowsAncestor resource d.sources o = true := by
  have hd' := (List.all_eq_true.mp h) d hd
  exact (List.all_eq_true.mp hd') o ho

/-- HTML's XFO processing for a child navigation. Multiple distinct values
with a recognised token fail closed. Invalid values alone are ignored. -/
def xFrameOptionsAllows (headers : Headers) (destination : Frames.Origin)
    (chain : List Frames.Origin) : Bool :=
  let values := (MimeType.splitValues (PageFetch.headerAll headers "x-frame-options")).map PageFetch.lower
  match values.eraseDups with
  | ["deny"] => false
  | ["sameorigin"] => chain.all (Frames.sameOrigin destination)
  | _ :: _ :: _ => !values.any (fun x => ["deny", "allowall", "sameorigin"].contains x)
  | _ => true

structure Admitted where
  url : String
  frame : Frames.Frame
  headers : Headers

def Admitted.policies (a : Admitted) (dom : DOM.Dom) (doc : Nat := 0) : List CspPolicy.Policy :=
  documentPolicies a.headers dom doc

def Admitted.referrer (a : Admitted) (dom : DOM.Dom) (doc : Nat := 0) : ReferrerPolicy.Policy :=
  referrerPolicy a.headers dom doc

/-- Before initial scripts execute, preserve the frame's origin for CSP and
apply header and parser-ordered meta policy using the existing script filter. -/
def Admitted.filterScripts (a : Admitted) (dom : DOM.Dom) (base : String)
    (scripts : Array (Nat × String)) : Array (Nat × String) × Array String :=
  if !a.frame.scriptsMayRun then (#[], #[]) else
    let page := { Page.ofUrl a.url with origin := a.frame.origin.serialize }
    HTML.CspSource.filterScripts (PageFetch.headerAll a.headers "content-security-policy")
      (PageFetch.headerAll a.headers "content-security-policy-report-only") page dom base scripts

def responseFlags (c : Container) (headers : Headers) : Frames.SandboxFlags :=
  let policies := CspPolicy.parseList (PageFetch.headerAll headers "content-security-policy")
  policies.foldl (fun flags p =>
    match p.directiveFor "sandbox" with
    | none => flags
    | some d => (Frames.parseSandbox (" ".intercalate d.values)).union flags)
    (Frames.frameFlags c.flags c.sandbox)

/-- Admit only an HTML/XHTML response to the approved URL. The engine uses
the final URL (and the combined frame sandbox) to assign the new origin. -/
private def admit (c : Container) (url : URL.Url) (redirected : Bool) (a : Answer) : Except String Admitted := do
  if !permitsTarget c url redirected then throw "container policy refused the frame response"
  if a.url != "" && a.url != url.serialize true then throw "frame response URL differs from the request"
  if !(200 ≤ a.status && a.status < 300) || a.status == 204 || a.status == 205 then
    throw "no frame document in the response"
  let essence := ((MimeType.extract (PageFetch.headerAll a.headers "content-type")).map (·.essence)).getD ""
  if essence != "text/html" && essence != "application/xhtml+xml" then
    throw "frame response type is unavailable"
  let flags := responseFlags c a.headers
  let frame : Frames.Frame := { flags, origin := Frames.frameOrigin flags c.origin (.url (url.serialize true)) c.freshOrigin }
  let ancestors := ancestorDirectives a.headers
  if !ancestorsAllowed (Xhr.cspUrl url) ancestors c.chain then throw "frame-ancestors refused the response"
  if ancestors.isEmpty && !xFrameOptionsAllows a.headers frame.origin c.chain then throw "X-Frame-Options refused the response"
  return { url := url.serialize true, frame, headers := a.headers }

inductive Effect where
  | wire (pending : Transfer) (wire : Wire)
  | admitted (document : Admitted)
  | refused (reason : String)

private def effect (c : Container) (reply : Option Answer) : Step → Effect
  | .fail reason => .refused reason
  | .send t w =>
    match URL.parseUrl t.url with
    | some url =>
      if permitsTarget c url (t.redirects > 0) then
        .wire t (Navigation.navWire c.url t.site (t.redirects == 0) t.method w)
      else .refused "container policy refused the frame request"
    | none => .refused "invalid frame URL"
  | .deliver t _ =>
    match URL.parseUrl t.url, reply with
    | some url, some a =>
      match admit c url (t.redirects > 0) a with
      | .ok accepted => .admitted accepted
      | .error reason => .refused reason
    | _, _ => .refused "no remote frame response"

def start (c : Container) (id : Nat) (address : String) : Effect :=
  match URL.parseUrl address with
  | some u =>
    if permitsTarget c u false then
      let t : Transfer :=
        { id, page := c.page, method := "GET", url := u.serialize true, headers := [], body := none
          noCors := true, omitCredentials := true, destination := "iframe", referrer := c.url
          referrerPolicy := c.referrer }
      effect c none (PageFetch.plan t)
    else .refused "container policy refused the frame request"
  | none => .refused "invalid frame URL"

/-- The renderer must associate this reply with a still-current Lean frame
slot. This function neither keeps bytes nor authorises the host to attach them. -/
def answer (c : Container) (pending : Transfer) (a : Answer) : Effect :=
  if a.url == "" || a.url == pending.url then effect c (some a) (PageFetch.onAnswer pending a)
  else .refused "frame response URL differs from the request"

theorem answer_url_mismatch (c : Container) (t : Transfer) (a : Answer)
    (empty : a.url ≠ "") (different : a.url ≠ t.url) :
    answer c t a = .refused "frame response URL differs from the request" := by
  simp [answer, empty, different]

end L4Factoidal.Net.FrameNavigation
