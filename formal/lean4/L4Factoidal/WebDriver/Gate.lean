/-
L4Factoidal.WebDriver.Gate: who may use the WebDriver endpoint.

A WebDriver endpoint is remote control of the browser: whoever can send it a request can
read every page the browser shows and act as its user. This module decides, before any
command is looked at, whether the endpoint exists at all and whether a request is let in.
The host (the listener) opens the socket this module allows and passes each request's
method, path, two headers and the remote address of its connection; it decides nothing.

Threat model (record: docs/designissues/2026-11-14-input-webdriver.md, "Security"; the
network mode: docs/designissues/2026-12-03-remote-debugging-for-bubblepopview.md, 5.2):

1. A web page in any browser on this machine (this one included) can make its browser
   send HTTP requests to a loopback port (a form post or a `fetch` with a simple content
   type). Such a request carries an `Origin` header, cannot set a path it does not know,
   and after a DNS rebinding carries another `Host`. Refused: any request with an `Origin`
   header, any request whose `Host` is not this endpoint, any request whose path does not
   start with the secret.
2. Another process or user of this machine can connect to a loopback port. Refused
   without the secret: 128 bits from the machine's generator, made at start, given only
   to the process that asked for the endpoint (the host prints it for that process or
   writes it to a file only the user can read). The secret is compared without an early
   exit, and after `maxFailures` refused requests the endpoint is locked until it is
   started again, so guessing or timing the comparison gets at most `maxFailures` tries.
3. Another machine. Two modes.
   - Loopback mode (`Launch.network = none`, the default and the only mode before
     2026-12-03): the endpoint is bound to a loopback address only (`start` refuses any
     other), so no packet from outside reaches it. This mode did not change
     (`start_loopback_mode_unchanged`, `admit_loopback_unchanged`).
   - Network mode (`Launch.network = some n`, a second risk accepted by name,
     `Risk.webdriverEndpointNetwork`; for the iOS test app over Wi-Fi): the endpoint is
     bound to one private IPv4 address (RFC 1918: 10.0.0.0/8, 172.16.0.0/12,
     192.168.0.0/16); `start` refuses the wildcard address, loopback, a public address and
     IPv6. One client address, also private, is let in (`Gate.admit` checks the peer
     address of each connection); `Host` must be this address and port. A refused peer is
     counted toward the lock. The client may equal the bound address: a test on one machine
     connects from that machine's own address to that address. This adds nothing that the
     loopback mode does not give (only processes of the device itself pass the peer check),
     and a refusal would make a single-machine end-to-end test impossible.
     NOT protected in network mode: HTTP is in clear text, so a device that can read the
     network's traffic reads the secret, the commands and the page's answers, and with the
     secret controls the page while the endpoint is on. The peer check does not stop a
     device that can take the client's address on that network. Use only on a network
     where each device is trusted. TLS or signed requests are a later decision.
4. A user who did not ask for it. The endpoint is off by default: `start` refuses unless
   the user's flag is set, and refuses when the machine has no generator.

Proved: `start_off`, `start_not_loopback`, `start_no_entropy` (refusals of `start`),
`start_secret_length` (a started endpoint has a 32 character secret),
`start_loopback_mode_unchanged`, `start_loopback_ok` (the loopback mode binds loopback),
`start_network_private` (the network mode binds and lets in private addresses only),
`isPrivateIPv4_parts`, `isPrivateIPv4_not_loopback`, `isPrivateIPv4_not_wildcard`,
`sameText_iff` (the comparison is equality), `admit_ok` (a request that is let in carried
the secret, no `Origin`, this endpoint's `Host` and, in network mode, the client's peer
address), `admit_ok_network`, `admit_no_secret`, `admit_origin`, `admit_origin_refusal`,
`admit_peer`, `admit_locked` (the refusals), `admit_loopback_unchanged`,
`admit_loopback_peer`, `admit_failures_mono` (the count of refusals never falls),
`admit_refused_counts` (every refusal but the lock's is counted).
Not shown: that the compiled comparison takes the same time for every input (it reads
every character; the branch on each is data-dependent). The lock bounds what that leaks.
Not shown: that the host binds exactly the address `start` allowed, and that the peer
address it passes is the connection's (host plumbing; read the listener).
-/

import L4Factoidal.Risk

namespace L4Factoidal.WebDriver.Gate

/-! ## Addresses -/

/-- A loopback address: the only kind the endpoint may be bound to in loopback mode. -/
def isLoopback (address : String) : Bool := address == "127.0.0.1" || address == "::1"

/-- One part of a dotted IPv4 literal: one to three decimal digits, no leading zero in a
part of more than one digit, a value of at most 255. -/
def ipv4Part (cs : List Char) : Option Nat :=
  if cs.isEmpty || cs.length > 3 || !cs.all Char.isDigit then none
  else if cs.length > 1 && cs.head? == some '0' then none
  else
    let n := cs.foldl (fun n c => n * 10 + (c.toNat - 48)) 0
    if n ≤ 255 then some n else none

/-- The text between dots, in order (a tail call with accumulators). -/
def splitDots : List Char → List Char → List (List Char) → List (List Char)
  | [], cur, acc => acc ++ [cur]
  | c :: cs, cur, acc =>
    if c == '.' then splitDots cs [] (acc ++ [cur]) else splitDots cs (cur ++ [c]) acc

/-- The longest dotted IPv4 literal ("255.255.255.255"). -/
def maxIPv4Length : Nat := 15

/-- The four parts of a dotted IPv4 literal: decimal digits only, each 0 to 255, no empty
part, no leading zero in a part of more than one digit, exactly four parts. A text longer
than `maxIPv4Length` is refused before it is split. -/
def parseIPv4 (s : String) : Option (Nat × Nat × Nat × Nat) :=
  let cs := s.toList
  if cs.length > maxIPv4Length then none
  else match splitDots cs [] [] with
    | [a, b, c, d] => do
      let a ← ipv4Part a
      let b ← ipv4Part b
      let c ← ipv4Part c
      let d ← ipv4Part d
      pure (a, b, c, d)
    | _ => none

/-- The private-use ranges of RFC 1918 on parsed parts. -/
def isPrivateParts (p : Nat × Nat × Nat × Nat) : Bool :=
  p.1 == 10 || (p.1 == 172 && 16 ≤ p.2.1 && p.2.1 ≤ 31) || (p.1 == 192 && p.2.1 == 168)

/-- A private-use IPv4 address (RFC 1918): 10.0.0.0/8, 172.16.0.0/12, 192.168.0.0/16. -/
def isPrivateIPv4 (s : String) : Bool :=
  match parseIPv4 s with
  | some p => isPrivateParts p
  | none => false

/-! ## Starting the endpoint -/

/-- The network mode of a launch: the second risk accepted by name, and the one address
that may connect. -/
structure Network where
  /-- `Risk.webdriverEndpointNetwork`, accepted by the host's `dangerously` option. -/
  accepted : Risk.Accepted .webdriverEndpointNetwork
  /-- The one peer address let in (a private IPv4 address). -/
  client : String

/-- What the host asks to start an endpoint with. -/
structure Launch where
  /-- The user's flag: the risk accepted by name (`Risk.webdriverEndpoint`; the test
  runner's `--dangerously-enable-webdriver-endpoint` is the only caller of
  `Risk.dangerouslyAccept` for it). Off unless the user set it. -/
  enabled : Option (Risk.Accepted .webdriverEndpoint) := none
  /-- The address to bind. -/
  address : String := "127.0.0.1"
  /-- Bytes of the machine's generator; empty when it has none. -/
  entropy : ByteArray := ByteArray.empty
  /-- `none`: the loopback mode. `some n`: the network mode, with client `n.client`. -/
  network : Option Network := none

/-- The secret needs this many bytes of the generator (128 bits). -/
def secretBytes : Nat := 16

def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- The first `secretBytes` bytes as lower-case hexadecimal. -/
def secretOf (entropy : ByteArray) : String :=
  String.ofList ((List.range secretBytes).flatMap fun i =>
    let b := (entropy.get! i).toNat
    [hexDigit (b / 16), hexDigit (b % 16)])

inductive StartRefusal where
  | off | notLoopback | noEntropy | notPrivate | clientNotPrivate
  deriving DecidableEq, Repr, Inhabited

/-- The loopback mode: the definition of `start` before the network mode, unchanged. -/
def startLoopback (l : Launch) : Except StartRefusal String :=
  if l.enabled.isNone then .error .off
  else if !isLoopback l.address then .error .notLoopback
  else if l.entropy.size < secretBytes then .error .noEntropy
  else .ok (secretOf l.entropy)

/-- Whether the endpoint starts, and with which secret. -/
def start (l : Launch) : Except StartRefusal String :=
  match l.network with
  | none => startLoopback l
  | some n =>
    if l.enabled.isNone then .error .off
    else if !isPrivateIPv4 l.address then .error .notPrivate
    else if !isPrivateIPv4 n.client then .error .clientNotPrivate
    else if l.entropy.size < secretBytes then .error .noEntropy
    else .ok (secretOf l.entropy)

/-! ## Letting a request in -/

/-- The characters that differ at the same place in two lists of the same length. -/
def mismatches : List Char → List Char → Nat
  | a :: as, b :: bs => (if a == b then 0 else 1) + mismatches as bs
  | _, _ => 0

/-- Equality of two texts that reads every character (no early exit on the first
difference). -/
def sameText (a b : String) : Bool :=
  a.length == b.length && mismatches a.toList b.toList == 0

structure Config where
  secret : String
  port : Nat
  /-- The bound address in network mode (the `Host` must name it); unused in loopback mode. -/
  address : String := ""
  /-- `none`: loopback mode. `some c`: network mode; only peer `c` is let in. -/
  client : Option String := none

/-- The configuration of an endpoint that `start l` started with `secret`, on `port`: the
address and the client come from the launch, so the gate admits in the mode that `start`
checked. Hosts make a `Config` only with this function. -/
def configOf (l : Launch) (secret : String) (port : Nat) : Config :=
  { secret, port, address := l.address, client := l.network.map (·.client) }

/-- Says: a launch in the loopback mode gives a configuration with no client, so `admit` is
`admitLoopback` (`admit_loopback_unchanged`). Does not say: that `start l` succeeded, or
anything about the secret or the port. -/
theorem configOf_loopback (l : Launch) (secret : String) (port : Nat) (h : l.network = none) :
    (configOf l secret port).client = none := by
  simp [configOf, h]

/-- Says: a launch in the network mode gives a configuration whose client is the launch's
client and whose address is the launch's address, the two that `start` checked as private IPv4
addresses. Does not say: that `start l` succeeded, or that the listener bound that address. -/
theorem configOf_network (l : Launch) (n : Network) (secret : String) (port : Nat)
    (h : l.network = some n) :
    (configOf l secret port).client = some n.client ∧ (configOf l secret port).address = l.address := by
  simp [configOf, h]

/-- What the gate reads of a request: its path, two headers and the peer address. -/
structure Request where
  path : String
  host : String := ""
  origin : Option String := none
  /-- The remote address of the connection, as the listener's socket gives it. -/
  peer : String := ""

/-- The gate's own state: how many requests it refused. -/
structure State where
  failures : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Refused requests before the endpoint locks. -/
def maxFailures : Nat := 16

inductive Refusal where
  | locked | origin | host | secret | peer
  deriving DecidableEq, Repr, Inhabited

/-- The `Host` header names this endpoint on a loopback name. -/
def hostOk (port : Nat) (host : String) : Bool :=
  let p := ":" ++ toString port
  host == "127.0.0.1" ++ p || host == "localhost" ++ p || host == "[::1]" ++ p

/-- The `Host` header names this endpoint: a loopback name in loopback mode, the bound
address in network mode. -/
def hostOkFor (cfg : Config) (host : String) : Bool :=
  match cfg.client with
  | none => hostOk cfg.port host
  | some _ => host == cfg.address ++ ":" ++ toString cfg.port

/-- The connection comes from the client (network mode); any peer in loopback mode. -/
def peerOk (cfg : Config) (peer : String) : Bool :=
  match cfg.client with
  | none => true
  | some c => peer == c

/-- The first segment of a path and the segments after it, without the query. -/
def splitPath (path : String) : String × List String :=
  let noQuery := String.ofList (path.toList.takeWhile (· != '?'))
  match noQuery.splitOn "/" with
  | "" :: first :: rest => (first, rest.filter (· != ""))
  | _ => ("", [])

/-- The admission before the network mode, unchanged (the loopback mode's). -/
def admitLoopback (cfg : Config) (g : State) (r : Request) : State × Except Refusal (List String) :=
  if g.failures ≥ maxFailures then (g, .error .locked)
  else if r.origin.isSome then ({ failures := g.failures + 1 }, .error .origin)
  else if !hostOk cfg.port r.host then ({ failures := g.failures + 1 }, .error .host)
  else if sameText (splitPath r.path).1 cfg.secret then (g, .ok (splitPath r.path).2)
  else ({ failures := g.failures + 1 }, .error .secret)

/-- Let a request in or refuse it. In: the path segments after the secret. -/
def admit (cfg : Config) (g : State) (r : Request) : State × Except Refusal (List String) :=
  if g.failures ≥ maxFailures then (g, .error .locked)
  else if !peerOk cfg r.peer then ({ failures := g.failures + 1 }, .error .peer)
  else if r.origin.isSome then ({ failures := g.failures + 1 }, .error .origin)
  else if !hostOkFor cfg r.host then ({ failures := g.failures + 1 }, .error .host)
  else if sameText (splitPath r.path).1 cfg.secret then (g, .ok (splitPath r.path).2)
  else ({ failures := g.failures + 1 }, .error .secret)

/-! ## Theorems: addresses -/

/-- Private ranges. Says: an address that `isPrivateIPv4` accepts is a dotted IPv4 literal
whose parsed parts are in 10.0.0.0/8, 172.16.0.0/12 or 192.168.0.0/16. Does not say: that
the address belongs to this device, or that the network it is on is trusted. -/
theorem isPrivateIPv4_parts (s : String) (h : isPrivateIPv4 s = true) :
    ∃ a b c d, parseIPv4 s = some (a, b, c, d) ∧
      (a = 10 ∨ (a = 172 ∧ 16 ≤ b ∧ b ≤ 31) ∨ (a = 192 ∧ b = 168)) := by
  unfold isPrivateIPv4 at h
  split at h
  · rename_i p hp
    obtain ⟨a, b, c, d⟩ := p
    refine ⟨a, b, c, d, hp, ?_⟩
    simp [isPrivateParts] at h
    omega
  · simp at h

/-- Not loopback. Says: no private address is a loopback address, so the network mode
never binds 127.0.0.1 or ::1. Does not say: anything of the loopback mode. -/
theorem isPrivateIPv4_not_loopback (s : String) (h : isPrivateIPv4 s = true) : isLoopback s = false := by
  have h1 : s ≠ "127.0.0.1" := by
    rintro rfl
    revert h
    decide
  have h2 : s ≠ "::1" := by
    rintro rfl
    revert h
    decide
  simp [isLoopback, h1, h2]

/-- Not the wildcard. Says: the network mode never binds 0.0.0.0 (every interface) or the
broadcast address. Does not say: which interface the private address is on. -/
theorem isPrivateIPv4_not_wildcard (s : String) (h : isPrivateIPv4 s = true) :
    s ≠ "0.0.0.0" ∧ s ≠ "255.255.255.255" := by
  constructor
  · rintro rfl
    revert h
    decide
  · rintro rfl
    revert h
    decide

/-! ## Theorems: starting -/

/-- Off by default. Says: without the user's flag no endpoint starts, whatever the mode,
the address and the entropy. Does not say: who may set the flag (the host's command line). -/
theorem start_off (l : Launch) (h : l.enabled = none) : start l = .error .off := by
  unfold start startLoopback
  split <;> simp [h]

/-- Default launch. Says: a launch nobody configured is refused. Does not say: more than
`start_off` (it is the default's instance). -/
theorem start_default : start {} = .error .off := rfl

/-- The loopback mode is unchanged. Says: with no network mode, `start` is
`startLoopback`, the definition of before the network mode. Does not say: anything of the
network mode. -/
theorem start_loopback_mode_unchanged (l : Launch) (h : l.network = none) : start l = startLoopback l := by
  simp [start, h]

/-- Loopback only. Says: in loopback mode an address that is not 127.0.0.1 or ::1 is
refused, so the endpoint is never reachable from another machine. Does not say: that the
host binds exactly the address it asked about (host plumbing; read the listener). -/
theorem start_not_loopback (l : Launch) (hn : l.network = none) (h : isLoopback l.address = false) :
    ∃ r, start l = .error r := by
  rw [start_loopback_mode_unchanged l hn]
  unfold startLoopback
  split
  · exact ⟨_, rfl⟩
  · rw [if_pos (by simp [h])]
    exact ⟨_, rfl⟩

/-- Loopback mode binds loopback. Says: an endpoint started in loopback mode has a
loopback address. Does not say: more than `start_not_loopback` (its positive form). -/
theorem start_loopback_ok (l : Launch) (s : String) (hn : l.network = none) (h : start l = .ok s) :
    isLoopback l.address = true := by
  rw [start_loopback_mode_unchanged l hn] at h
  unfold startLoopback at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i hl
      simpa using hl

/-- Needs a generator. Says: with fewer than 16 bytes of entropy no endpoint starts in
either mode: there is never an endpoint with a guessable secret. Does not say: that the
bytes are random (the machine's generator is trusted). -/
theorem start_no_entropy (l : Launch) (h : l.entropy.size < secretBytes) :
    ∃ r, start l = .error r := by
  unfold start startLoopback
  split
  all_goals
    repeat' split
  all_goals first | exact ⟨_, rfl⟩ | (exfalso; omega)

/-- A started endpoint's secret is made from the entropy. Says: in either mode, the
secret is `secretOf` of the launch's entropy. Does not say: that the entropy is fresh. -/
theorem start_ok_secret (l : Launch) (s : String) (h : start l = .ok s) : s = secretOf l.entropy := by
  unfold start startLoopback at h
  split at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · simp only [Except.ok.injEq] at h
          exact h.symm
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · simp only [Except.ok.injEq] at h
            exact h.symm

/-- Secret size. Says: a started endpoint's secret has 32 characters (128 bits as
hexadecimal), in either mode. Does not say: that they are unpredictable (as above). -/
theorem start_secret_length (l : Launch) (s : String) (h : start l = .ok s) : s.length = 32 := by
  rw [start_ok_secret l s h]
  simp [secretOf, secretBytes, List.length_flatMap]
  rfl

/-- Network mode: private addresses only. Says: an endpoint started in network mode is
bound to a private IPv4 address (RFC 1918) and lets in a private IPv4 client; with
`isPrivateIPv4_not_loopback` and `isPrivateIPv4_not_wildcard` it is never the wildcard
address, a public address, loopback or IPv6. The client may equal the bound address (one
machine testing itself). Does not say: that the traffic is confidential (clear-text HTTP,
`Risk.webdriverEndpointNetwork`), or that the network is trusted. -/
theorem start_network_private (l : Launch) (n : Network) (s : String) (hn : l.network = some n)
    (h : start l = .ok s) : isPrivateIPv4 l.address = true ∧ isPrivateIPv4 n.client = true := by
  unfold start at h
  rw [hn] at h
  simp only at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i ha
      split at h
      · simp at h
      · rename_i hc
        exact ⟨by simpa using ha, by simpa using hc⟩

/-! ## Theorems: letting a request in -/

theorem mismatches_zero_iff : ∀ (a b : List Char), a.length = b.length → (mismatches a b = 0 ↔ a = b)
  | [], [], _ => by simp [mismatches]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    have ih := mismatches_zero_iff xs ys (by simpa using h)
    by_cases hxy : x = y
    · subst hxy
      simp [mismatches, ih]
    · simp [mismatches, hxy]

/-- Comparison. Says: `sameText` answers true exactly for equal texts: a request is let in
only with the whole secret, and the whole secret always lets it in. Does not say: how
long the comparison takes. -/
theorem sameText_iff (a b : String) : sameText a b = true ↔ a = b := by
  unfold sameText
  constructor
  · intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hl : a.toList.length = b.toList.length := by
      have := h.1
      simp only [String.length_toList] at *
      exact this
    exact String.toList_inj.mp ((mismatches_zero_iff _ _ hl).mp h.2)
  · intro h
    subst h
    simp [(mismatches_zero_iff a.toList a.toList rfl).mpr rfl]

/-- Let in. Says: a request that is let in had the secret as its first path segment, no
`Origin` header, the endpoint's own `Host`, a peer the mode lets in, and the gate was not
locked. Does not say: that the request is a valid command. -/
theorem admit_ok (cfg : Config) (g : State) (r : Request) (g' : State) (segs : List String)
    (h : admit cfg g r = (g', .ok segs)) :
    (splitPath r.path).1 = cfg.secret ∧ r.origin = none ∧ hostOkFor cfg r.host = true ∧
      peerOk cfg r.peer = true ∧ g.failures < maxFailures ∧ g' = g := by
  unfold admit at h
  split at h
  · simp at h
  · rename_i hlock
    split at h
    · simp at h
    · rename_i hpeer
      split at h
      · simp at h
      · rename_i horigin
        split at h
        · simp at h
        · rename_i hhost
          split at h
          · rename_i hsecret
            simp only [Prod.mk.injEq, Except.ok.injEq] at h
            refine ⟨(sameText_iff _ _).mp hsecret, ?_, ?_, ?_, ?_, h.1.symm⟩
            · simpa using horigin
            · simpa using hhost
            · simpa using hpeer
            · omega
          · simp at h

/-- Let in, network mode. Says: in network mode a request that is let in came from the
client's address and named the bound address and port in `Host`. Does not say: that the
peer address is not spoofed on the network (`Risk.webdriverEndpointNetwork`). -/
theorem admit_ok_network (cfg : Config) (c : String) (hc : cfg.client = some c) (g : State) (r : Request)
    (g' : State) (segs : List String) (h : admit cfg g r = (g', .ok segs)) :
    r.peer = c ∧ r.host = cfg.address ++ ":" ++ toString cfg.port := by
  obtain ⟨_, _, hhost, hpeer, _, _⟩ := admit_ok cfg g r g' segs h
  simp only [peerOk, hostOkFor, hc, beq_iff_eq] at hhost hpeer
  exact ⟨hpeer, hhost⟩

/-- No secret. Says: a request whose first path segment is not the secret is refused,
whatever else it carries and whatever the gate's state. Does not say: which refusal it
gets (the lock, the peer, the `Origin`, the `Host` or the secret, in that order). -/
theorem admit_no_secret (cfg : Config) (g : State) (r : Request) (h : (splitPath r.path).1 ≠ cfg.secret) :
    ∃ g' why, admit cfg g r = (g', .error why) := by
  unfold admit
  split
  · exact ⟨_, _, rfl⟩
  · split
    · exact ⟨_, _, rfl⟩
    · split
      · exact ⟨_, _, rfl⟩
      · split
        · exact ⟨_, _, rfl⟩
        · split
          · rename_i hs
            exact absurd ((sameText_iff _ _).mp hs) h
          · exact ⟨_, _, rfl⟩

/-- Pages. Says: a request with an `Origin` header (every request a page's script or form
makes across origins) is refused even with the right secret, in either mode. Does not say:
anything of a client that sends no `Origin` (a WebDriver client does not). -/
theorem admit_origin (cfg : Config) (g : State) (r : Request) (o : String) (h : r.origin = some o) :
    ∃ g' why, admit cfg g r = (g', .error why) := by
  unfold admit
  split
  · exact ⟨_, _, rfl⟩
  · split
    · exact ⟨_, _, rfl⟩
    · simp [h]

/-- Pages, the refusal. Says: from a peer the mode lets in, on an unlocked gate, a request
with an `Origin` header is refused as `origin` and counted. Does not say: more than
`admit_origin` (which refusal it is). -/
theorem admit_origin_refusal (cfg : Config) (g : State) (r : Request) (o : String) (h : r.origin = some o)
    (hp : peerOk cfg r.peer = true) (hl : g.failures < maxFailures) :
    admit cfg g r = ({ failures := g.failures + 1 }, .error .origin) := by
  have : ¬ maxFailures ≤ g.failures := by omega
  simp [admit, h, hp, this]

/-- Other machines, network mode. Says: in network mode, on an unlocked gate, a request
whose connection does not come from the client is refused as `peer` and counted, whatever
its path, `Host` and `Origin` (the right secret included). Does not say: anything of a
device that takes the client's address on the network (`Risk.webdriverEndpointNetwork`). -/
theorem admit_peer (cfg : Config) (c : String) (hc : cfg.client = some c) (g : State) (r : Request)
    (hp : r.peer ≠ c) (hl : g.failures < maxFailures) :
    admit cfg g r = ({ failures := g.failures + 1 }, .error .peer) := by
  have : ¬ maxFailures ≤ g.failures := by omega
  simp [admit, peerOk, hc, hp, this]

/-- The loopback mode is unchanged. Says: with no client (loopback mode) `admit` is
`admitLoopback`, the definition of before the network mode. Does not say: anything of the
network mode. -/
theorem admit_loopback_unchanged (cfg : Config) (h : cfg.client = none) (g : State) (r : Request) :
    admit cfg g r = admitLoopback cfg g r := by
  simp [admit, admitLoopback, peerOk, hostOkFor, h]

/-- The peer is not read in loopback mode. Says: with no client, the answer and the new
state do not depend on the peer address. Does not say: more than
`admit_loopback_unchanged` (`admitLoopback` does not read the peer). -/
theorem admit_loopback_peer (cfg : Config) (h : cfg.client = none) (g : State) (r : Request) (p : String) :
    admit cfg g { r with peer := p } = admit cfg g r := by
  rw [admit_loopback_unchanged cfg h, admit_loopback_unchanged cfg h]
  rfl

/-- Lock. Says: after `maxFailures` refusals every request is refused, the right secret
included, until the endpoint is started again: a guesser has at most `maxFailures` tries.
Does not say: that the owner is told (the host logs it). -/
theorem admit_locked (cfg : Config) (g : State) (r : Request) (h : maxFailures ≤ g.failures) :
    admit cfg g r = (g, .error .locked) := by
  simp [admit, h]

/-- The count never falls. Says: no request lowers the count of refusals, so the lock,
once reached, stays. Does not say: that it rises on every request (not on one let in). -/
theorem admit_failures_mono (cfg : Config) (g : State) (r : Request) :
    g.failures ≤ (admit cfg g r).1.failures := by
  unfold admit
  repeat' split
  all_goals simp

/-- Refusals count. Says: a request refused for its peer, its `Origin`, its `Host` or its
secret raises the count by one. Does not say: anything of the lock's own refusals (the
count is already at the limit). -/
theorem admit_refused_counts (cfg : Config) (g : State) (r : Request) (g' : State) (why : Refusal)
    (h : admit cfg g r = (g', .error why)) (hw : why ≠ .locked) : g'.failures = g.failures + 1 := by
  unfold admit at h
  split at h
  · simp only [Prod.mk.injEq, Except.error.injEq] at h
    exact absurd h.2.symm hw
  · split at h
    · simp only [Prod.mk.injEq] at h
      rw [← h.1]
    · split at h
      · simp only [Prod.mk.injEq] at h
        rw [← h.1]
      · split at h
        · simp only [Prod.mk.injEq] at h
          rw [← h.1]
        · split at h
          · simp at h
          · simp only [Prod.mk.injEq] at h
            rw [← h.1]

/-! ## Tests -/

/-- The refusal of an answer, if any. -/
private def err {ε α : Type} : Except ε α → Option ε
  | .error e => some e
  | .ok _ => none

private def cfg : Config := { secret := "00112233445566778899aabbccddeeff", port := 4444 }
private def ok (path : String) (host : String := "127.0.0.1:4444") (origin : Option String := none) (failures : Nat := 0) : Bool :=
  match (admit cfg { failures } { path, host, origin }).2 with
  | .ok _ => true
  | .error _ => false

#guard ok "/00112233445566778899aabbccddeeff/session"
#guard ok "/00112233445566778899aabbccddeeff/status" "localhost:4444"
#guard !ok "/session"
#guard !ok "/00112233445566778899aabbccddeef0/session"
#guard !ok "/00112233445566778899aabbccddeeff/session" "evil.example:4444"
#guard !ok "/00112233445566778899aabbccddeeff/session" "127.0.0.1:4445"
#guard !ok "/00112233445566778899aabbccddeeff/session" "127.0.0.1:4444" (some "https://evil.example")
#guard !ok "/00112233445566778899aabbccddeeff/session" "127.0.0.1:4444" none 16
#guard (admit cfg {} { path := "/00112233445566778899aabbccddeeff/session/abc/element?x=1", host := "127.0.0.1:4444" }).2.toOption == some ["session", "abc", "element"]
#guard (start { enabled := some (Risk.dangerouslyAccept .webdriverEndpoint), entropy := ByteArray.mk (Array.range 16 |>.map (·.toUInt8)) }).toOption == some "000102030405060708090a0b0c0d0e0f"
#guard (start { enabled := some (Risk.dangerouslyAccept .webdriverEndpoint), address := "0.0.0.0", entropy := ByteArray.mk (Array.range 16 |>.map (·.toUInt8)) }).toOption == none
#guard (start { enabled := some (Risk.dangerouslyAccept .webdriverEndpoint) }).toOption == none
-- the loopback mode still refuses a private address
#guard err ((start { enabled := some (Risk.dangerouslyAccept .webdriverEndpoint), address := "192.168.1.23", entropy := ByteArray.mk (Array.range 16 |>.map (·.toUInt8)) })) == some .notLoopback
#guard sameText "abc" "abc" && !sameText "abc" "abd" && !sameText "abc" "ab" && !sameText "" "a"

-- dotted IPv4 literals
#guard parseIPv4 "192.168.1.23" == some (192, 168, 1, 23)
#guard parseIPv4 "0.0.0.0" == some (0, 0, 0, 0)
#guard parseIPv4 "255.255.255.255" == some (255, 255, 255, 255)
#guard parseIPv4 "192.168.01.1" == none
#guard parseIPv4 "192.168.1.256" == none
#guard parseIPv4 "+10.0.0.1" == none
#guard parseIPv4 "-1.0.0.1" == none
#guard parseIPv4 " 10.0.0.1" == none
#guard parseIPv4 "10.0.0.1 " == none
#guard parseIPv4 "10.0 .0.1" == none
#guard parseIPv4 "10..0.1" == none
#guard parseIPv4 "10.0.0." == none
#guard parseIPv4 "10.0.0" == none
#guard parseIPv4 "10.0.0.1.2" == none
#guard parseIPv4 "1000.0.0.1" == none
#guard parseIPv4 "0010.0.0.1" == none
#guard parseIPv4 "" == none
#guard parseIPv4 "::1" == none
#guard parseIPv4 "10.0.0.1_" == none
#guard isPrivateIPv4 "10.1.2.3" && isPrivateIPv4 "172.16.0.1" && isPrivateIPv4 "172.31.255.255" && isPrivateIPv4 "192.168.0.1"
#guard !isPrivateIPv4 "172.15.0.1" && !isPrivateIPv4 "172.32.0.1" && !isPrivateIPv4 "192.169.0.1" && !isPrivateIPv4 "11.0.0.1"
#guard !isPrivateIPv4 "8.8.8.8" && !isPrivateIPv4 "127.0.0.1" && !isPrivateIPv4 "0.0.0.0" && !isPrivateIPv4 "::1" && !isPrivateIPv4 ""

-- the network mode
private def net (address client : String) (entropy : Nat := 16) : Except StartRefusal String :=
  start { enabled := some (Risk.dangerouslyAccept .webdriverEndpoint), address,
          entropy := ByteArray.mk (Array.range entropy |>.map (·.toUInt8)),
          network := some { accepted := Risk.dangerouslyAccept .webdriverEndpointNetwork, client } }

#guard (net "192.168.1.23" "192.168.1.10").toOption == some "000102030405060708090a0b0c0d0e0f"
#guard (net "10.0.0.5" "10.0.0.7").toOption.isSome
-- one machine testing itself: the client may equal the bound address
#guard (net "192.168.1.23" "192.168.1.23").toOption.isSome
#guard err (net "0.0.0.0" "192.168.1.10") == some .notPrivate
#guard err (net "8.8.8.8" "192.168.1.10") == some .notPrivate
#guard err (net "127.0.0.1" "192.168.1.10") == some .notPrivate
#guard err (net "172.32.0.1" "192.168.1.10") == some .notPrivate
#guard err (net "192.168.1.256" "192.168.1.10") == some .notPrivate
#guard err (net "192.168.01.1" "192.168.1.10") == some .notPrivate
#guard err (net "10.0.0" "192.168.1.10") == some .notPrivate
#guard err (net "::1" "192.168.1.10") == some .notPrivate
#guard err (net "192.168.1.23" "") == some .clientNotPrivate
#guard err (net "192.168.1.23" "8.8.8.8") == some .clientNotPrivate
#guard err (net "192.168.1.23" "127.0.0.1") == some .clientNotPrivate
#guard err (net "192.168.1.23" "192.168.1.10" 15) == some .noEntropy
-- the network token alone does not start an endpoint
private def netOnly : Launch :=
  { address := "192.168.1.23", entropy := ByteArray.mk (Array.range 16 |>.map (·.toUInt8)),
    network := some { accepted := Risk.dangerouslyAccept .webdriverEndpointNetwork, client := "192.168.1.10" } }
#guard err (start netOnly) == some .off

private def ncfg : Config := { secret := "00112233445566778899aabbccddeeff", port := 4444, address := "192.168.1.23", client := some "192.168.1.10" }
private def nok (peer : String) (host : String := "192.168.1.23:4444") (origin : Option String := none) : Except Refusal (List String) :=
  (admit ncfg {} { path := "/00112233445566778899aabbccddeeff/session", host, origin, peer }).2

#guard (nok "192.168.1.10").toOption == some ["session"]
#guard err (nok "192.168.1.11") == some .peer
#guard err (nok "") == some .peer
#guard err (nok "127.0.0.1") == some .peer
#guard err (nok "192.168.1.10" "127.0.0.1:4444") == some .host
#guard err (nok "192.168.1.10" "localhost:4444") == some .host
#guard err (nok "192.168.1.10" "192.168.1.23:4445") == some .host
#guard err (nok "192.168.1.10" "192.168.1.23:4444" (some "http://192.168.1.10")) == some .origin
#guard (admit ncfg {} { path := "/00112233445566778899aabbccddeeff/session", host := "192.168.1.23:4444", peer := "192.168.1.99" }).1.failures == 1
#guard err (admit ncfg { failures := 16 } { path := "/00112233445566778899aabbccddeeff/session", host := "192.168.1.23:4444", peer := "192.168.1.10" }).2 == some .locked

end L4Factoidal.WebDriver.Gate
