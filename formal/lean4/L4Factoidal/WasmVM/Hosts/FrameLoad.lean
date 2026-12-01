import L4Factoidal.Net.FrameLoad
import L4Factoidal.WasmVM.Hosts.Dom

namespace L4Factoidal.WasmVM.Hosts.FrameLoad
open L4Factoidal.Net
open L4Factoidal.Net.FrameLoad
open L4Factoidal.Net.PageFetch (Answer)

/-- Direct children of the page document are the first ownership cohort.
Nested documents need their own active ancestor containers and net states. -/
def current (s : Dom.State) (session node : Nat) : Option (Owner × String) := do
  if (s.dom.get node).doc == 0 then
    let req ← s.currentFrameRequest node
    pure ({ session, node, generation := req.generation, arenaStamp := req.arenaStamp }, req.url)
  else none

/-- Plan from the live page client and the iframe declaration, without
overloading the legacy host navigation message with policy inputs. -/
def start (s : Dom.State) (client : L4Factoidal.Net.Xhr.State)
    (session node transfer freshOrigin : Nat) : Effect :=
  match current s session node with
  | none => .stale
  | some (owner, url) =>
    let parent := Dom.docFrame s 0
    let attr := Dom.attrValue? s.dom node "referrerpolicy"
    let referrer := ((attr.bind L4Factoidal.Net.ReferrerPolicy.Policy.ofAttribute).orElse fun _ =>
      L4Factoidal.HTML.ReferrerSource.metaPolicy s.dom 0).getD client.policy
    let c : FrameNavigation.Container := {
      page := client.page
      url := if client.client.isEmpty then s.url else client.client
      origin := parent.origin
      flags := parent.flags
      sandbox := Dom.attrValue? s.dom node "sandbox"
      policies := client.csp
      referrer
      freshOrigin }
    L4Factoidal.Net.FrameLoad.start c owner transfer url

def answer (s : Dom.State) (session : Nat) (pending : Pending) (ticket : Ticket)
    (reply : Answer) : Effect :=
  L4Factoidal.Net.FrameLoad.answer ((current s session pending.ticket.owner.node).map (·.1))
    pending ticket reply

def approved (s : Dom.State) (session : Nat) (ready : Ready) : Option FrameNavigation.Admitted :=
  ready.documentFor ((current s session ready.owner.node).map (·.1))

end L4Factoidal.WasmVM.Hosts.FrameLoad
