import EthereumWallet.SepoliaReader

/-! Two independently recorded transfers, #1722. Account proofs are
conditional on the supplied roots. A gap is not an ancestry proof. -/
namespace EthereumWallet.Sepolia.Replay.Journey
open Reader

/-- The return must spend the recipient's next nonce, with the entire
maximum debit covered by the incoming value. If the same block appears
in both captures, require exactly the same observed accounts and root. -/
def linked (a b : CreditEvidence) : Bool :=
  decide (a.request.sender = b.request.recipient ∧
    a.request.recipient = b.request.sender ∧
    b.request.maxDebit ≤ a.request.amount ∧
    a.after.recipient.nonce = b.request.nonce ∧
    a.after.sender.nonce ≤ b.before.recipient.nonce ∧
    a.pins.block.number ≤ b.pins.parent.number ∧
    a.pins.block.hash.data ≠ b.pins.block.hash.data ∧
    a.pins.parent.hash.data ≠ b.pins.block.hash.data ∧
    a.pins.parent.hash.data ≠ b.pins.parent.hash.data ∧
    ((a.pins.block.number = b.pins.parent.number) ↔
      a.pins.block.hash.data = b.pins.parent.hash.data) ∧
    (a.pins.block.number = b.pins.parent.number →
      a.after.root.data = b.before.root.data ∧
      a.after.sender.balance = b.before.recipient.balance ∧
      a.after.sender.nonce = b.before.recipient.nonce ∧
      a.after.recipient.balance = b.before.sender.balance ∧
      a.after.recipient.nonce = b.before.sender.nonce))

theorem linked_budget {a b} (h : linked a b = true) :
    a.request.sender = b.request.recipient ∧ a.request.recipient = b.request.sender ∧
    b.request.maxDebit ≤ a.request.amount ∧ a.after.recipient.nonce = b.request.nonce ∧
    (a.pins.block.number < b.pins.parent.number ∨
      (a.pins.block.hash.data = b.pins.parent.hash.data ∧
        a.after.root.data = b.before.root.data)) := by
  unfold linked at h
  obtain ⟨x, y, budget, nonce, _, order, _, _, _, same, pin⟩ := of_decide_eq_true h
  refine ⟨x, y, budget, nonce, ?_⟩
  rcases Nat.lt_or_eq_of_le order with gap | adjacent
  · exact .inl gap
  · exact .inr ⟨same.mp adjacent, (pin adjacent).1⟩

private def readLeg (exchange : Exchange) (e : Expected) (offset : UInt64)
    (mode : Mode) (requireLink : Bool) :
    IO (String × CreditEvidence) := do
  let result ← IO.mkRef (none : Option CreditEvidence)
  let (report, passed) ← replay exchange (fun _ => pure ()) mode e offset
    (fun leg => result.set (some leg)) requireLink
  let some leg ← result.get | throw (IO.userError "missing successful isolated transfer")
  unless passed do throw (IO.userError "leg failed")
  return (report, leg)

private def delta (old current : Nat) : String :=
  toString ((Int.ofNat current) - (Int.ofNat old))

def inspect (exchange : Exchange) (next : IO Unit) (incoming outgoing : Expected)
    (mode : Mode) (requireLink : Bool) (reviewed : Option ByteArray)
    (offset : UInt64) : IO (String × Bool) := do
  if mode == .rpc then throw (IO.userError "account proofs required")
  let (received, a) ← readLeg exchange incoming offset mode requireLink
  next
  let (returned, b) ← readLeg exchange outgoing offset mode requireLink
  unless linked a b do throw (IO.userError "unlinked transfers")
  -- A match binds the unsigned fields, not consent or the quote block.
  if let some expected := reviewed then
    unless expected.data == (Tx.signingHash b.request.transaction).data do
      throw (IO.userError "return signing hash differs from review")
  let gap := b.pins.parent.number - a.pins.block.number
  if gap == 0 then
    unless b.parent.parent.data == a.pins.parent.hash.data &&
        b.parent.baseFee == a.pins.baseFee && atIndex b.parentJson a.index incoming.hash do
      throw (IO.userError "conflicting shared block")
  else if (gap == 1) != (b.parent.parent.data == a.pins.block.hash.data) ||
      b.parent.parent.data == a.pins.parent.hash.data ||
      b.parent.parent.data == b.pins.block.hash.data then
    throw (IO.userError "conflicting parent link")
  let alice := delta a.after.sender.balance b.before.recipient.balance
  let bob := delta a.after.recipient.balance b.before.sender.balance
  let spent := b.before.recipient.nonce - a.after.sender.nonce
  let fees := price a.pins a.request * a.request.transaction.gasLimit +
    price b.pins b.request * b.request.transaction.gasLimit
  let checked := if reviewed.isSome then "\"returnSigningHashMatched\":true," else ""
  return ("{\"trust\":\"supplied-state-roots\"," ++ checked ++ "\"received\":" ++ received ++
    ",\"returned\":" ++ returned ++ ",\"interveningBlocks\":" ++ toString gap ++
    ",\"aliceGapWei\":\"" ++ alice ++ "\",\"bobGapWei\":\"" ++ bob ++
    "\",\"aliceGapNonce\":\"" ++ toString spent ++ "\",\"totalFeeWei\":\"" ++
    toString fees ++ "\"}", true)

#print axioms linked_budget
end EthereumWallet.Sepolia.Replay.Journey
