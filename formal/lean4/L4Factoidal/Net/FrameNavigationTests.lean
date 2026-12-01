import L4Factoidal.DOM.OfHtml
import L4Factoidal.Net.FrameNavigation

namespace L4Factoidal.Net.FrameNavigation.Tests
open L4Factoidal.HTML
open L4Factoidal.Net.PageFetch (Page Answer)

private def owner := "https://a.example/private/parent.html"
private def target := "https://b.example/frame.html"
private def parentOrigin : Frames.Origin := .tuple "https" "a.example" none
private def native : Container := {
  page := Page.ofUrl owner
  url := owner
  origin := parentOrigin
  freshOrigin := 19 }

private def step (c : Container) (s : Effect) (a : Answer) : Effect :=
  match s with
  | .wire t _ => answer c t a
  | other => other

private def receive (c : Container) (s : String := target) : Effect :=
  step c (start c 1 s) { addresses := ["93.184.215.14"] }

private def htmlReply (headers : Headers := []) : Answer :=
  { status := 200, headers := ("Content-Type", "text/html; charset=utf-8") :: headers }

private def outcome (result : Effect) : Option Admitted :=
  match result with
  | .admitted document => some document
  | _ => none

private def refused (result : Effect) (message : String) : Bool :=
  match result with
  | .refused e => e == message
  | _ => false

private def follow (c : Container) (headers : Headers) (address : String := target) : Effect :=
  step c (receive c address) (htmlReply headers)

-- Approved final URL names a separate origin even though bytes came through the same host.
#guard (outcome (follow native [])).any fun d =>
  d.url == target && d.frame.origin == Frames.Origin.tuple "https" "b.example" none &&
    !Frames.mayAccess parentOrigin d.frame.origin
#guard (outcome (follow native [("X-Frame-Options", "SAMEORIGIN")] "https://a.example/frame.html")).isSome
#guard refused (follow native [("X-Frame-Options", "SAMEORIGIN")]) "X-Frame-Options refused the response"
#guard refused (follow native [("X-Frame-Options", "DENY")]) "X-Frame-Options refused the response"
#guard refused (follow native [("X-Frame-Options", "SAMEORIGIN"), ("x-frame-options", "DENY")])
  "X-Frame-Options refused the response"
#guard refused (follow native [("X-Frame-Options", "ALLOWALL,")]) "X-Frame-Options refused the response"
#guard (outcome (follow native [("X-Frame-Options", "ignored, \"quoted, DENY, token\"")])).isSome

-- An enforced frame-ancestors has precedence over XFO. Report-only does not supersede it.
#guard (outcome (follow native [("Content-Security-Policy", "frame-ancestors https://a.example"),
  ("X-Frame-Options", "DENY")])).isSome
#guard refused (follow native [("Content-Security-Policy-Report-Only", "frame-ancestors https://a.example"),
  ("X-Frame-Options", "DENY")]) "X-Frame-Options refused the response"
#guard refused (follow native [("Content-Security-Policy", "frame-ancestors 'none'")])
  "frame-ancestors refused the response"
#guard refused (follow native [("Content-Security-Policy", "frame-ancestors https://a.example"),
  ("Content-Security-Policy", "frame-ancestors 'self'")]) "frame-ancestors refused the response"
#guard (outcome (follow native [("Content-Security-Policy", "default-src 'none'")])).isSome
#guard refused (follow { native with above := [.tuple "https" "outer.example" none] }
  [("Content-Security-Policy", "frame-ancestors https://a.example")]) "frame-ancestors refused the response"
#guard refused (follow { native with above := [.opaque 8] }
  [("Content-Security-Policy", "frame-ancestors https:")]) "frame-ancestors refused the response"

-- A response sandbox combines with ancestor and attribute flags before assigning origin.
#guard (outcome (follow native [("Content-Security-Policy", "sandbox")])).any fun d =>
  d.frame.origin == .opaque 19 && !d.frame.scriptsMayRun && !Frames.mayAccess parentOrigin d.frame.origin
#guard (outcome (follow { native with sandbox := some "allow-scripts" } [])).any fun d =>
  d.frame.origin == .opaque 19 && d.frame.scriptsMayRun
#guard (outcome (follow { native with flags := { scripts := true } }
  [("Content-Security-Policy", "sandbox allow-scripts allow-same-origin")])).any fun d => !d.frame.scriptsMayRun

private def parentDoc := DOM.parseHtmlDocument
  "<head><meta http-equiv='Content-Security-Policy' content=\"frame-src 'self'\"><meta name='referrer' content='never'></head>"
private def childDoc := DOM.parseHtmlDocument
  "<head><meta http-equiv='Content-Security-Policy' content=\"frame-ancestors 'none'; connect-src 'none'\"><meta name='referrer' content='origin'></head>"

-- The parent meta policy blocks before DNS. The child meta policy can govern
-- its own code and referrer, without retroactively acting as frame-ancestors.
#guard refused (start { native with policies := documentPolicies [] parentDoc 0 } 1 target)
  "container policy refused the frame request"
#guard (outcome (follow native [("Referrer-Policy", "no-referrer")])).any fun d =>
  d.referrer childDoc == .origin &&
    (d.policies childDoc).all (fun p => (p.directiveFor "frame-ancestors").isNone) &&
    (d.policies childDoc).any (fun p => (p.directiveFor "connect-src").isSome)
#guard referrerPolicy [("Referrer-Policy", "unsafe-url")] parentDoc 0 == .noReferrer
#guard referrerPolicy [("Referrer-Policy", "unsafe-url")] parentDoc 0 (some "origin") == .origin

#guard match receive { native with referrer := .noReferrer } with
  | .wire _ w => PageFetch.headerGet w.headers "referer" == none &&
      PageFetch.headerGet w.headers "sec-fetch-mode" == some "navigate" &&
      PageFetch.headerGet w.headers "sec-fetch-dest" == some "iframe"
  | _ => false
#guard refused (start native 1 "http://a.example/clear") "container policy refused the frame request"
#guard refused (start native 1 "https://127.0.0.1/private") "container policy refused the frame request"

private def sameOnly := { native with policies := CspPolicy.parseList "frame-src 'self'" }
#guard refused (step sameOnly (receive sameOnly "https://a.example/first")
  { status := 302, headers := [("Location", target)] }) "container policy refused the frame request"
#guard refused (step native (receive native) { (htmlReply) with url := "https://b.example/stale.html" })
  "frame response URL differs from the request"

#guard refused (step native (receive native) { status := 204 }) "no frame document in the response"
#guard refused (step native (receive native) { status := 200, headers := [("Content-Type", "image/png")] })
  "frame response type is unavailable"
#guard (outcome (step native (receive native)
  { status := 200, headers := [("Content-Type", "application/xhtml+xml")] })).isSome

-- The final response policy is checked at the redirected URL, not at the starting one.
private def redirected := step native (receive native "https://a.example/first")
  { status := 302, headers := [("Location", target), ("Referrer-Policy", "no-referrer")] }
#guard match step native redirected { addresses := ["93.184.215.14"] } with
  | .wire _ w => w.url == target && PageFetch.headerGet w.headers "referer" == none
  | _ => false
#guard refused (step native (step native redirected { addresses := ["93.184.215.14"] })
  (htmlReply [("X-Frame-Options", "SAMEORIGIN")])) "X-Frame-Options refused the response"
#guard (outcome (step native (step native redirected { addresses := ["93.184.215.14"] })
  (htmlReply [("Content-Security-Policy", "frame-ancestors https://a.example")]))).any fun d =>
  d.url == target && !Frames.mayAccess parentOrigin d.frame.origin

private def scriptDoc := DOM.parseHtmlDocument
  r#"<head><script>early</script><meta http-equiv='Content-Security-Policy' content="script-src 'none'"><script>late</script></head>"#
private def scriptNodes := ((scriptDoc.treeOrder 0).toList.filter fun n =>
  DOM.Dom.isHtmlElement (scriptDoc.get n) "script").toArray.map fun n =>
    (n, (scriptDoc.textContent n).getD "")
#guard (outcome (follow native [])).any fun d =>
  ((d.filterScripts scriptDoc d.url scriptNodes).1.map (·.2)) == #["early"]
#guard (outcome (follow native [("Content-Security-Policy", "script-src 'none'")])).any fun d =>
  (d.filterScripts scriptDoc d.url scriptNodes).1.isEmpty

#print axioms permitsTarget_egress
#print axioms ancestorsAllowed_all
#print axioms answer_url_mismatch

end L4Factoidal.Net.FrameNavigation.Tests
