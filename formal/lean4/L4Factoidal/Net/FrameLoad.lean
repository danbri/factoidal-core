import L4Factoidal.Net.FrameNavigation

namespace L4Factoidal.Net.FrameLoad
open L4Factoidal.Net.PageFetch (Answer Transfer Wire)

/-- Owner evidence from the current Lean document and frame arena. Navigation
generations distinguish repeated navigations even to the same URL. -/
structure Owner where
  session : Nat
  node : Nat
  generation : Nat
  arenaStamp : Nat
  deriving DecidableEq, Inhabited

/-- The transport echoes one ticket for each wire, including DNS. A duplicate
DNS result cannot stand in for the HTTP response carrying the same transfer ID. -/
structure Ticket where
  owner : Owner
  transfer : Nat
  hop : Nat
  deriving DecidableEq, Inhabited

structure Pending where
  ticket : Ticket
  container : FrameNavigation.Container
  transfer : Transfer

structure Ready where
  owner : Owner
  document : FrameNavigation.Admitted

inductive Effect where
  | wire (pending : Pending) (wire : Wire)
  | ready (result : Ready)
  | refused (reason : String)
  | stale

private def advance (c : FrameNavigation.Container) (owner : Owner) (hop : Nat) :
    FrameNavigation.Effect → Effect
  | .wire t wire => .wire { ticket := { owner, transfer := t.id, hop }, container := c, transfer := t } wire
  | .admitted document => .ready { owner, document }
  | .refused reason => .refused reason

def start (c : FrameNavigation.Container) (owner : Owner) (transfer : Nat) (url : String) : Effect :=
  advance c owner 0 (FrameNavigation.start c transfer url)

/-- The current owner is read again from Lean before advancing a reply.
Redirects and final admission use the same captured container policy. -/
def answer (current : Option Owner) (pending : Pending) (reply : Ticket) (a : Answer) : Effect :=
  if current ≠ some pending.ticket.owner ∨ reply ≠ pending.ticket then .stale else
    advance pending.container pending.ticket.owner (pending.ticket.hop + 1)
      (FrameNavigation.answer pending.container pending.transfer a)

/-- An accepted answer is only usable if its owner is still current when the
renderer attaches it. Body bytes remain outside this policy reducer. -/
def Ready.documentFor (ready : Ready) (current : Option Owner) : Option FrameNavigation.Admitted :=
  if current = some ready.owner then some ready.document else none

theorem answer_stale_owner (current : Option Owner) (pending : Pending) (reply : Ticket) (a : Answer)
    (h : current ≠ some pending.ticket.owner) : answer current pending reply a = .stale := by
  simp [answer, h]

theorem answer_stale_wire (current : Option Owner) (pending : Pending) (reply : Ticket) (a : Answer)
    (h : reply ≠ pending.ticket) : answer current pending reply a = .stale := by
  simp [answer, h]

theorem Ready.stale_attachment (ready : Ready) (current : Option Owner)
    (h : current ≠ some ready.owner) : ready.documentFor current = none := by
  simp [Ready.documentFor, h]

end L4Factoidal.Net.FrameLoad
