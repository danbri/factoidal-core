import L4Factoidal.DOM.OfHtml
import L4Factoidal.WasmVM.Hosts.FrameLoad

namespace L4Factoidal.Net.FrameLoad.Tests
open L4Factoidal.WasmVM
open L4Factoidal.Net.PageFetch (Page Answer)
open L4Factoidal.Net.FrameLoad

private def parentURL := "https://a.example/parent"
private def childURL := "https://b.example/frame"
private def dom := DOM.parseHtmlDocument
  r#"<body id="container"><iframe id="frame" src="https://b.example/frame" referrerpolicy="no-referrer"></iframe></body>"#
private def parent := (dom.getElementById 0 "container").getD 0
private def node := (dom.getElementById 0 "frame").getD 0
private def initial : Hosts.Dom.State := Hosts.Dom.connectFrames
  { dom, framing := true, hostLoads := true, trackFrameRequests := true, url := parentURL } #[0]
private def client : Xhr.State := { page := Page.ofUrl parentURL, client := parentURL }

private def first : Effect := Hosts.FrameLoad.start initial client 8 node 17 70

private def pending (e : Effect) : Option Pending :=
  match e with
  | .wire p _ => some p
  | _ => none

private def isStale : Effect → Bool
  | .stale => true
  | _ => false

private def giveDns (p : Pending) : Effect :=
  Hosts.FrameLoad.answer initial 8 p p.ticket { addresses := ["93.184.215.14"] }

private def html (headers : FrameNavigation.Headers := []) : Answer :=
  { status := 200, headers := ("Content-Type", "text/html") :: headers }

private def unchanged : Hosts.Dom.State := Hosts.Dom.connectFrames
  { dom, framing := true, hostLoads := true, url := parentURL } #[0]
#guard unchanged.navigations.contains (node, childURL)
#guard (Hosts.FrameLoad.current unchanged 8 node).isNone
#guard (Hosts.FrameLoad.current initial 8 node).any fun (o, u) =>
  o.session == 8 && o.node == node && o.generation == 1 && u == childURL
#guard match first with
  | .wire p w => p.ticket.hop == 0 && p.ticket.transfer == 17 && w.resolve
  | _ => false
#guard match (pending first).map giveDns with
  | some (.wire p w) => p.ticket.hop == 1 && !w.resolve && w.url == childURL &&
      PageFetch.headerGet w.headers "referer" == none
  | _ => false
#guard (pending first).any fun p => (pending (giveDns p)).any fun next =>
  isStale (Hosts.FrameLoad.answer initial 8 next p.ticket (html []))
#guard (pending first).any fun p =>
  isStale (Hosts.FrameLoad.answer initial 9 p p.ticket (html []))
#guard (pending first).any fun p =>
  let wrong := { p.ticket with owner := { p.ticket.owner with node := node + 1 } }
  isStale (Hosts.FrameLoad.answer initial 8 p wrong (html []))

-- The queue keeps the old URL for the legacy embedder, but only the latest
-- generation is eligible for the new byte path, even when the string repeats.
private def replaced := initial.queueFrameNavigation node childURL
#guard (Hosts.FrameLoad.current replaced 8 node).any fun (o, u) => o.generation == 2 && u == childURL
#guard (pending first).any fun p =>
  isStale (Hosts.FrameLoad.answer replaced 8 p p.ticket (html []))

private def detached := (Hosts.Dom.removeChild #[.i32 (UInt32.ofNat parent), .i32 (UInt32.ofNat node)] initial).1
private def reinserted := (Hosts.Dom.appendChild #[.i32 (UInt32.ofNat parent), .i32 (UInt32.ofNat node)] detached).1
#guard (Hosts.FrameLoad.current detached 8 node).isNone
#guard (Hosts.FrameLoad.current reinserted 8 node).isSome
#guard (pending first).any fun p =>
  isStale (Hosts.FrameLoad.answer reinserted 8 p p.ticket (html []))

private def denied := Hosts.FrameLoad.start initial
  { client with csp := CspPolicy.parseList "frame-src 'none'" } 8 node 17 70
#guard match denied with
  | .refused "container policy refused the frame request" => true
  | _ => false
#guard match (pending first).bind (pending ∘ giveDns) |>.map (fun p =>
    Hosts.FrameLoad.answer initial 8 p p.ticket (html [("X-Frame-Options", "DENY")])) with
  | some (.refused "X-Frame-Options refused the response") => true
  | _ => false
#guard match (pending first).bind (pending ∘ giveDns) |>.map (fun p => Hosts.FrameLoad.answer initial 8 p p.ticket (html [])) with
  | some (.ready ready) =>
    (Hosts.FrameLoad.approved initial 8 ready).any (fun a => a.url == childURL) &&
    (Hosts.FrameLoad.approved replaced 8 ready).isNone &&
    (Hosts.FrameLoad.approved reinserted 8 ready).isNone
  | _ => false

#guard match (pending first).bind (pending ∘ giveDns) |>.map (fun p =>
    Hosts.FrameLoad.answer initial 8 p p.ticket (html [("Content-Security-Policy", "frame-ancestors 'none'")])) with
  | some (.refused "frame-ancestors refused the response") => true
  | _ => false
#guard match (pending first).bind (pending ∘ giveDns) |>.map (fun p =>
    Hosts.FrameLoad.answer initial 8 p p.ticket (html [("Content-Security-Policy", "sandbox")])) with
  | some (.ready ready) =>
    (Hosts.FrameLoad.approved initial 8 ready).any fun a =>
      a.frame.origin == .opaque 70 && !a.frame.scriptsMayRun
  | _ => false

#print axioms answer_stale_owner
#print axioms answer_stale_wire
#print axioms Ready.stale_attachment

end L4Factoidal.Net.FrameLoad.Tests
