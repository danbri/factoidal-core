import EthereumWallet.SepoliaReturn
import EthereumWallet.RoundTripTests

/-! Offline only. Reuse the compiled capture reader. No caller-supplied
file paths, key material, external transport or signature generation. -/
namespace EthereumWallet.Sepolia.Demo
open RoundTripTests Replay.Reader EVMCleanroom.Precompiles

structure RoundTrip where
  received : Evidence
  returned : Evidence
  plan : Replay.ReturnPlan.Plan

private def withRows {α} (lines : List String) (run : Exchange → IO α) : IO α := do
  let rows ← IO.mkRef lines
  let exchange : Exchange := fun request limit => do
    let q :: reply :: rest ← rows.get | throw (IO.userError "short capture")
    unless q == request && reply.utf8ByteSize ≤ limit do
      throw (IO.userError "wrong request or oversized reply")
    rows.set rest
    return reply
  let value ← run exchange
  unless (← rows.get) == [""] do throw (IO.userError "trailing capture data")
  return value

private def recording (data hash raw : String) (r : Request) : IO Evidence :=
  withRows (data.splitOn "\n") fun exchange => do
    let record ← IO.mkRef (none : Option Evidence)
    let expected : Replay.Expected := ⟨hex hash, r.sender, r.recipient, r.amount⟩
    let (_, passed) ← replay exchange (fun e => record.set (some e)) .execution expected 0 (requireLink := true)
    let some result ← record.get | throw (IO.userError "missing execution")
    unless passed && result.request == r &&
        toHex result.envelope == raw do throw (IO.userError "unexpected transfer")
    return result

def linked (a b : Evidence) : Bool :=
  decide (a.pins.block.hash.data = b.pins.parent.hash.data ∧
    a.pins.block.number = b.pins.parent.number ∧ a.child.root.data = b.parent.root.data ∧
    a.child.sender.address = b.parent.recipient.address ∧
    a.child.sender.balance = b.parent.recipient.balance ∧
    a.child.sender.nonce = b.parent.recipient.nonce ∧
    a.child.recipient.address = b.parent.sender.address ∧
    a.child.recipient.balance = b.parent.sender.balance ∧
    a.child.recipient.nonce = b.parent.sender.nonce)

theorem linked_credit {a b : Evidence} (h : linked a b = true) :
    a.child.root.data = b.parent.root.data ∧
    a.child.recipient.address = b.parent.sender.address ∧
    a.child.recipient.balance = b.parent.sender.balance ∧
    a.child.recipient.nonce = b.parent.sender.nonce := by
  unfold linked at h
  obtain ⟨_, _, root, _, _, _, bob⟩ := of_decide_eq_true h
  exact ⟨root, bob⟩

private def agreesWith (s t : Snapshot) : Bool :=
  s.network == t.network && s.number == t.number && s.hash.data == t.hash.data &&
  s.sender == t.sender && s.recipient == t.recipient && s.senderNonce == t.senderNonce &&
  s.senderBalance == t.senderBalance && s.recipientBalance == t.recipientBalance

def load : IO RoundTrip := do
  let firstData := include_str "../vectors/sepolia-first.jsonl"
  let a ← recording firstData hashIn rawIn inbound
  let b ← recording (include_str "../vectors/sepolia-second.jsonl") hashOut rawOut outbound
  unless linked a b && agreesWith a.pins.parent first.parent && agreesWith a.pins.block first.block &&
      agreesWith b.pins.parent second.parent && agreesWith b.pins.block second.block &&
      a.pins.baseFee == first.baseFee && b.pins.baseFee == second.baseFee do
    throw (IO.userError "disconnected fixture observations")
  let rows := (include_str "../vectors/sepolia-return.jsonl").splitOn "\n"
  -- The first 19 exchanges must be identical to the checked incoming recording.
  unless rows.take 38 == (firstData.splitOn "\n").take 38 do
    throw (IO.userError "different incoming recording")
  let credit : Replay.ReturnPlan.Credit := ⟨a.request, hex hashIn, a.index, a.pins, a.child⟩
  let q ← withRows (rows.drop 38) fun exchange => Replay.ReturnPlan.quote exchange 0 credit true
  let some plan := Replay.ReturnPlan.prepare credit q ⟨outbound.amount, outbound.tip, outbound.cap⟩
    | throw (IO.userError "return preflight failed")
  unless plan.request == b.request && plan.root.data == b.parent.root.data &&
      plan.block.hash.data == b.pins.parent.hash.data && plan.account.balance == account.balance &&
      plan.account.baseFee == account.baseFee do throw (IO.userError "return quote mismatch")
  return ⟨a, b, plan⟩

#print axioms linked_credit
end EthereumWallet.Sepolia.Demo
