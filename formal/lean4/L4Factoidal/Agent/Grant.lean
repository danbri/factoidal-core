/-
L4Factoidal.Agent.Grant: what an agent that drives a Foafnaut tab may do.

Rules 1 to 4 and 8 of section 5 of
`docs/designissues/2026-12-08-agent-identity-and-delegation-in-the-browser.md`.
Those rules are a proposal of a Claude session. The owner asked for an
initial implementation on 2026-12-08.

State: the decision and its theorems. No browser host calls `decide` yet
(https://github.com/danbri/factoidal-core/issues/1535).

* Two kinds of authority have two types. `AsItself` is an agent with its own
  account at a site (for example a token from a Workload Authorization
  Grant). `ForPerson` is an agent that uses the person's session, under a
  grant. `decide` reads only `ForPerson`, so an identity of the agent gives
  no use of the person's session.
* With no grant the answer is a refusal.
* Payment, message, deletion, sign-in and a new grant need a confirmation by
  the person, each time, also when a grant lists them.
* A confirmation is for one action. Only the host makes one, from an input
  event of the person in the browser's own user interface. Lean cannot check
  that; it is an obligation of the host.
-/
namespace L4Factoidal.Agent

/-- The kinds of action an agent asks for. -/
inductive Action where
  | read
  | navigate
  | fill
  | submit
  | download
  | pay
  | sendMessage
  | delete
  | signIn
  | makeGrant
  deriving Repr, DecidableEq

/-- The actions that the person confirms each time. -/
def Action.needsPerson : Action → Bool
  | .pay | .sendMessage | .delete | .signIn | .makeGrant => true
  | .read | .navigate | .fill | .submit | .download => false

/-- An agent that acts as itself, with its own account: its URI. -/
structure AsItself where
  agent : String
  deriving Repr, DecidableEq

/-- An agent that acts with the person's session in this browser: a name the
browser gave it. It is not sent to sites. -/
structure ForPerson where
  agent : String
  deriving Repr, DecidableEq

/-- An amount of money in the smallest unit of a currency. -/
structure Amount where
  currency : String
  units : Nat
  deriving Repr, DecidableEq

/-- A grant of the person to one agent for one origin. -/
structure Grant where
  id : Nat
  agent : ForPerson
  /-- The serialized origin (`https://shop.example`), compared exactly. -/
  origin : String
  actions : List Action
  /-- The most one payment may be; none: no payment. -/
  limit : Option Amount := none
  /-- Seconds since the epoch; from this time the grant permits nothing. -/
  endsAt : Nat
  revoked : Bool := false
  deriving Repr, DecidableEq

/-- One action that an agent asks for. -/
structure Ask where
  /-- Made by the host; not used again. A confirmation names it. -/
  id : Nat
  agent : ForPerson
  origin : String
  action : Action
  /-- The amount of a payment. -/
  amount : Option Amount := none
  deriving Repr, DecidableEq

/-- The person confirmed this ask, with these contents. -/
structure Confirmation where
  ask : Ask
  deriving Repr, DecidableEq

inductive Decision where
  | permit
  /-- A grant covers the action; the person must confirm it now. -/
  | askPerson
  | refuse
  deriving Repr, DecidableEq

/-- A payment has an amount, in the grant's currency and within its limit. -/
def amountOk (g : Grant) (a : Ask) : Bool :=
  if a.action = .pay then
    match g.limit, a.amount with
    | some l, some m => l.currency == m.currency && Nat.ble m.units l.units
    | _, _ => false
  else true

/-- Does the grant cover the ask at this time? -/
def Grant.covers (g : Grant) (now : Nat) (a : Ask) : Bool :=
  !g.revoked && Nat.blt now g.endsAt && g.agent == a.agent && g.origin == a.origin &&
    g.actions.contains a.action && amountOk g a

/-- The decision for one action of an agent with the person's session. -/
def decide (grants : List Grant) (now : Nat) (a : Ask) (confirmed : Option Confirmation) : Decision :=
  if grants.any (fun g => g.covers now a) then
    if a.action.needsPerson then
      if confirmed = some ⟨a⟩ then .permit else .askPerson
    else .permit
  else .refuse

/-- Revoke a grant. -/
def revoke (id : Nat) (grants : List Grant) : List Grant :=
  grants.map fun g => if g.id = id then { g with revoked := true } else g

/-! ## Theorems -/

/-- **A permitted action has a grant.**

Says: when `decide` answers `permit`, a grant in the list is for this agent and
this origin, lists the action, is not revoked and has not ended.

Does not say: that the host asks `decide` before each action, or that the site
applies the grant. The site sees the person's session. -/
theorem decide_permit_grant {grants : List Grant} {now : Nat} {a : Ask} {c : Option Confirmation}
    (h : decide grants now a c = .permit) :
    ∃ g ∈ grants, g.agent = a.agent ∧ g.origin = a.origin ∧ a.action ∈ g.actions ∧
      g.revoked = false ∧ now < g.endsAt ∧ amountOk g a = true := by
  unfold decide at h
  split at h
  · rename_i hg
    obtain ⟨g, hm, hc⟩ := List.any_eq_true.mp hg
    simp only [Grant.covers, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, beq_iff_eq,
      List.contains_iff_mem] at hc
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
    exact ⟨g, hm, h3, h4, h5, h1, h2, h6⟩
  · cases h

/-- **A grant alone never permits payment, message, deletion, sign-in or a new
grant.**

Says: such an action is permitted only with a confirmation of this ask.

Does not say: that a person made the confirmation. The host must make it only
from the person's input, never from page content or model output. -/
theorem decide_needsPerson {grants : List Grant} {now : Nat} {a : Ask} {c : Option Confirmation}
    (hp : a.action.needsPerson = true) (h : decide grants now a c = .permit) : c = some ⟨a⟩ := by
  unfold decide at h
  simp only [hp, if_true] at h
  split at h
  · split at h
    · assumption
    · cases h
  · cases h

/-- A confirmation for one ask does not permit another ask. -/
theorem decide_other_confirmation {grants : List Grant} {now : Nat} {a b : Ask}
    (hp : a.action.needsPerson = true) (hne : b ≠ a) :
    decide grants now a (some ⟨b⟩) ≠ .permit := by
  intro h
  have := decide_needsPerson hp h
  simp only [Option.some.injEq, Confirmation.mk.injEq] at this
  exact hne this

/-- With no grant, every action is refused, also a confirmed one. -/
theorem decide_default_refuse (now : Nat) (a : Ask) (c : Option Confirmation) :
    decide [] now a c = .refuse := by
  simp [decide]

/-- **After all grants that cover an ask are revoked or have ended, it is
refused.** -/
theorem decide_ended_or_revoked {grants : List Grant} {now : Nat} {a : Ask} {c : Option Confirmation}
    (h : ∀ g ∈ grants, g.revoked = true ∨ g.endsAt ≤ now) : decide grants now a c = .refuse := by
  have hn : grants.any (fun g => g.covers now a) = false := by
    rw [List.any_eq_false]
    intro g hg hc
    simp only [Grant.covers, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hc
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, _⟩, _⟩, _⟩, _⟩ := hc
    rcases h g hg with hr | he
    · rw [hr] at h1; cases h1
    · omega
  simp [decide, hn]

/-- A revoked grant is revoked in the list that `revoke` gives. -/
theorem revoke_revoked {id : Nat} {grants : List Grant} {g : Grant}
    (hg : g ∈ revoke id grants) (hid : g.id = id) : g.revoked = true := by
  obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
  by_cases h : g'.id = id
  · simp [h]
  · simp [h] at hid

/-! ## Examples -/

def exampleGrant : Grant :=
  { id := 1, agent := ⟨"assistant"⟩, origin := "https://shop.example", actions := [.read, .fill, .pay],
    limit := some ⟨"EUR", 2000⟩, endsAt := 1000 }
def exampleAsk (action : Action) (amount : Option Amount := none) : Ask :=
  { id := 7, agent := ⟨"assistant"⟩, origin := "https://shop.example", action, amount }

#guard decide [exampleGrant] 999 (exampleAsk .fill) none == .permit
#guard decide [exampleGrant] 1000 (exampleAsk .fill) none == .refuse
#guard decide (revoke 1 [exampleGrant]) 999 (exampleAsk .fill) none == .refuse
#guard decide [exampleGrant] 999 (exampleAsk .submit) none == .refuse
#guard decide [exampleGrant] 999 { exampleAsk .fill with origin := "https://shop.example.evil" } none == .refuse
#guard decide [exampleGrant] 999 { exampleAsk .fill with agent := ⟨"other"⟩ } none == .refuse
#guard decide [exampleGrant] 999 (exampleAsk .pay (some ⟨"EUR", 2000⟩)) none == .askPerson
#guard decide [exampleGrant] 999 (exampleAsk .pay (some ⟨"EUR", 2000⟩))
  (some ⟨exampleAsk .pay (some ⟨"EUR", 2000⟩)⟩) == .permit
-- A confirmation of 1 EUR is not a confirmation of 20 EUR.
#guard decide [exampleGrant] 999 (exampleAsk .pay (some ⟨"EUR", 2000⟩))
  (some ⟨exampleAsk .pay (some ⟨"EUR", 100⟩)⟩) == .askPerson
#guard decide [exampleGrant] 999 (exampleAsk .pay (some ⟨"EUR", 2001⟩)) none == .refuse
#guard decide [exampleGrant] 999 (exampleAsk .pay (some ⟨"USD", 1⟩)) none == .refuse
#guard decide [exampleGrant] 999 (exampleAsk .pay) none == .refuse

end L4Factoidal.Agent
