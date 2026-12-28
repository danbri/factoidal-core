import EthereumWallet.SepoliaDemo
import EthereumWallet.SepoliaNativeFixture

/-! Offline Foafnaut form, issue #1722. Only public fixture data.
The host supplies a fresh 128-bit form token for each response. It moves
one request at a time. No transaction bytes or signing key reach the page. -/
namespace EthereumWallet.Sepolia.Screen
open RoundTripTests EVMCleanroom.Precompiles

inductive State where
  | idle
  | reviewing (token : String) (request : Request)
  | consumed
  deriving DecidableEq

inductive Action where
  | start
  | evidence
  | preview (request : Request)
  | confirm (token : String)
  | cancel
  | invalid
  deriving DecidableEq

private def units (scale wei : Nat) : String :=
  let whole := toString (wei / scale)
  let frac := ((toString (scale + wei % scale)).drop 1).dropEndWhile (· == '0')
  whole ++ (if frac.isEmpty then "" else "." ++ frac.toString)

def eth := units (10^18)
def gwei := units (10^9)

def amount? (s : String) : Option Nat := do
  guard (s.utf8ByteSize ≤ 42)
  let (whole, frac) ← match s.splitOn "." with
    | [w] => some (w, "")
    | [w, f] => if f.isEmpty then none else some (w, f)
    | _ => none
  guard (whole != "" && whole.all Char.isDigit && frac.length ≤ 18 && frac.all Char.isDigit)
  let units ← whole.toNat?
  let part ← ("0" ++ frac).toNat?
  return units * 10^18 + part * 10^(18 - frac.length)

def address (n : Nat) : String := "0x" ++ toHex (natToBE 20 n)

def preview? (recipient value : String) : Option Request := do
  guard (recipient.utf8ByteSize == 42 && recipient.startsWith "0x")
  let bytes ← ofHex? (recipient.drop 2).toString
  let amount ← amount? value
  let r := { outbound with recipient := Secp.bytesToNat bytes, amount }
  guard (valid r && r.maxDebit ≤ account.balance)
  return r

/-- The field alphabet is deliberately limited to plain ASCII hex and decimal.
Refuse duplicate fields, escapes and additional parameters. -/
def parse (line : String) : Action :=
  if line.utf8ByteSize > 256 then .invalid
  else if line == "GET /" then .start
  else if line == "GET /evidence" then .evidence
  else if line == "POST /cancel " then .cancel
  else if line.startsWith "POST /confirm ticket=" then
    .confirm (line.drop "POST /confirm ticket=".length).toString
  else if line.startsWith "POST /review to=" then
    match (line.drop "POST /review to=".length).toString.splitOn "&amount=" with
    | [a, v] => match preview? a v with
      | some r => .preview r
      | none => .invalid
    | _ => .invalid
  else .invalid

def tokenOk (s : String) : Bool :=
  s.utf8ByteSize == 32 && (ofHex? s).isSome

/-- The only transition that can hand a request to the test signer. -/
def authorised : State → Action → Option Request
  | .reviewing ticket r, .confirm supplied =>
    if ticket = supplied ∧ tokenOk ticket = true ∧ r = outbound then some r else none
  | _, _ => none

theorem authorised_fixture (s : State) (a : Action) (r : Request)
    (h : authorised s a = some r) :
    r = outbound ∧ ∃ t, s = .reviewing t r ∧ a = .confirm t ∧ tokenOk t = true := by
  cases s <;> cases a <;> simp [authorised] at h
  obtain ⟨⟨rfl, ht, rfl⟩, rfl⟩ := h
  exact ⟨rfl, _, rfl, rfl, ht⟩

theorem cancel_never_signs (s : State) : authorised s .cancel = none := by
  cases s <;> rfl

private def frame (balance nonce : Nat) (content : String) : String :=
  "<!doctype html><html><head><meta charset=utf-8><title>Foafnaut | Sepolia lab</title>" ++
  "<style>body{background:#eef3f7;color:#16304b;font:17px sans-serif;margin:24px}" ++
  "main{background:white;padding:24px;max-width:720px;margin:auto;border:1px solid #cedae4}" ++
  "h1{font-size:32px;margin:12px 0}h2{font-size:21px}p{margin:12px 0}" ++
  "code{font:15px monospace}strong{color:#00675c}input{padding:9px;font:16px monospace;width:90%}" ++
  "button{background:#084f67;color:white;padding:12px 20px;border:0;font-size:17px}" ++
  "form{margin:14px 0}a{color:#084f67}.note{background:#fff1cf;padding:12px;color:#713d04}" ++
  "</style></head><body><main><strong>FOAFNAUT &nbsp; / &nbsp; SEPOLIA &nbsp; 11155111</strong>" ++
  "<p class=note>Offline simulation. Public test keys. Never send funds to these addresses.</p>" ++
  "<h1>" ++ eth balance ++ " test ETH</h1><p>Bob &nbsp; · &nbsp; Nonce " ++ toString nonce ++
  "</p><code>" ++ address account.address ++ "</code>" ++ content ++ "</main></body></html>"

private def home (notice : String) : String :=
  frame account.balance account.nonce (notice ++
    "<p><strong>Received " ++ eth inbound.amount ++ " test ETH from Alice</strong> · Simulated block 16</p>" ++
    "<h2>Return test ETH</h2><form method=post action=/review>" ++
    "<p>Recipient</p><input name=to maxlength=42 value='" ++ address outbound.recipient ++ "'>" ++
    "<p>Amount in test ETH</p><input name=amount maxlength=42 value='" ++ eth outbound.amount ++ "'>" ++
    "<p><button type=submit>Review transfer</button></p></form>" ++
    "<p>Only the example transfer can be signed offline. Other values are preview only.</p>" ++
    "<p><a href='/evidence'>Inspect incoming transfer</a></p>")

private def review (plan : Replay.ReturnPlan.Plan) (ticket : String) (r : Request) : String :=
  let maximum := r.maxDebit - r.amount
  let estimate := Replay.ReturnPlan.estimatedFee plan.account r
  frame plan.account.balance plan.account.nonce (
    "<h2>Review " ++ eth r.amount ++ " test ETH</h2><p>To <code>" ++ address r.recipient ++
    "</code></p><p>Gas limit " ++ toString r.transaction.gasLimit ++ " · Fee cap " ++ gwei r.cap ++
    " gwei · Tip cap " ++ gwei r.tip ++ " gwei</p>" ++
    "<p>Estimated fee " ++ eth estimate ++ " test ETH · Maximum fee " ++ eth maximum ++
    " test ETH</p><p><strong>Maximum debit " ++ eth r.maxDebit ++ " test ETH</strong></p>" ++
    (if r == plan.request then
      "<form method=post action=/confirm><input type=hidden name=ticket value='" ++ ticket ++
      "'><button type=submit>Confirm offline signature</button></form>"
    else "<p>Preview only. This differs from the published example.</p>") ++
    "<form method=post action=/cancel><button type=submit>Cancel</button></form>" ++
    "<p>Quote at simulated block " ++ toString plan.block.height ++ " · Pending nonce " ++
    toString plan.account.nonce ++ " · Base fee " ++ gwei plan.account.baseFee ++ " gwei</p>")

private def evidencePanel (e : Replay.Reader.Evidence) : String :=
  let gas := e.inclusion.cumulative - e.inclusion.previous
  let source := if e.index == 0 then "parent accounts" else "supplied intermediate state"
  "<p><strong>Receipt succeeded</strong> · Simulated block " ++ toString e.pins.block.number ++
  " · Index " ++ toString e.index ++ "</p><p>Gas used " ++ toString gas ++ " at " ++
  gwei (price e.pins e.request) ++ " gwei · Fee " ++ eth (e.tip + e.burned) ++ " test ETH</p>" ++
  "<p>Burned " ++ eth e.burned ++ " · Beneficiary tip " ++ eth e.tip ++ " test ETH</p>" ++
  "<h2>What Lean checked</h2><p>Signature and sender, transaction and receipt proofs, " ++
  "and both account balances. Execution from " ++ source ++ " matched.</p>" ++
  "<p class=note>Proofs depend on the supplied roots. No live chain or finality check.</p>"

private def incomingPage (e : Replay.Reader.Evidence) : String :=
  frame e.child.recipient.balance e.child.recipient.nonce (
    "<h2>Received " ++ eth e.request.amount ++ " test ETH from Alice</h2>" ++
    "<p>Sender</p><code>" ++ address e.request.sender ++ "</code>" ++
    "<p>Incoming transaction hash</p><code>0x" ++ hashIn ++ "</code>" ++ evidencePanel e ++
    "<p><a href='/'>Back to wallet</a></p>")

private def donePage (e : Replay.Reader.Evidence) : String :=
  frame e.child.sender.balance e.child.sender.nonce (
    "<h2>Return transfer checked</h2><p><strong>Offline only. Nothing was broadcast.</strong></p>" ++
    "<p>Alice received " ++ eth e.request.amount ++ " test ETH.</p>" ++
    "<p>Return transaction hash</p><code>0x" ++ hashOut ++ "</code>" ++ evidencePanel e ++
    "<p><a href='/'>Reset simulation</a></p>")

private def stepChecked (demo : Demo.RoundTrip) (ok : Bool) (state : State) (a : Action) (fresh : String) : State × String :=
  if !ok then
    (.idle, "Incoming fixture failed verification.")
  else match a with
  | .evidence => (.idle, incomingPage demo.received)
  | .start => (.idle, home "")
  | .preview r =>
    if tokenOk fresh && valid r && r.maxDebit ≤ account.balance then
      (.reviewing fresh r, review demo.plan fresh r)
    else (.idle, home "<p>Review refused.</p>")
  | .cancel => (.idle, home "<p>Cancelled. Nothing was signed.</p>")
  | .invalid => (.idle, home "<p>Check the address, amount and funds available for fees.</p>")
  | .confirm _ => (.consumed,
    match authorised state a with
    | none => home "<p>Review expired. Nothing was signed.</p>"
    | some r => match NativeFixture.confirmedReturn r with
      | some (.included true fee true) =>
        if fee == demo.returned.tip + demo.returned.burned then donePage demo.returned
        else home "<p>Fee mismatch.</p>"
      | _ => home "<p>Offline verification failed.</p>")

def step (demo : Demo.RoundTrip) := stepChecked demo (incoming == some (.included true 52500000000000 true))

/-- Confirmation always consumes the review, even on a mismatch or failure. -/
theorem confirm_consumes (demo : Demo.RoundTrip) (s : State) (ticket fresh next : String) :
    authorised (step demo s (.confirm ticket) fresh).1 (.confirm next) = none := by
  unfold step
  generalize (incoming == some (.included true 52500000000000 true)) = ok
  cases ok <;> rfl

#print axioms confirm_consumes
#print axioms authorised_fixture
#print axioms cancel_never_signs
end EthereumWallet.Sepolia.Screen

namespace EthereumWallet.Sepolia.Screen
open RoundTripTests

#guard eth 1 == "0.000000000000000001"
#guard eth 1000000000000000000 == "1"
#guard amount? "0.009" == some outbound.amount
#guard amount? "0.0000000000000000001" == none
#guard amount? "1e-3" == none
#guard amount? "-1" == none
#guard preview? (address outbound.recipient) "0.01" == none
#guard preview? (address outbound.sender) "0.001" == none
#guard preview? (address outbound.recipient) "0.009" == some outbound
#guard parse ("POST /review to=" ++ address outbound.recipient ++ "&amount=0.009&amount=0.01") == .invalid
#guard parse "POST /review to=<script>&amount=1" == .invalid
#guard authorised .consumed (.confirm "stale") == none
#guard authorised (.reviewing "123" outbound) (.confirm "123") == none
end EthereumWallet.Sepolia.Screen
