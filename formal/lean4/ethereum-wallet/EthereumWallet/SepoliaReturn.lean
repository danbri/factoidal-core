import EthereumWallet.SepoliaReader

/-! #1722. Construct an unsigned return from a checked incoming capture.
No keys, approval, transport endpoint or transaction submission. -/
namespace EthereumWallet.Sepolia.Replay.ReturnPlan
open EVMCleanroom Reader

structure Terms where
  amount : Nat
  tip : Nat
  cap : Nat

def terms (amount tip cap : String) : Option Terms := do
  let decimal (s : String) : Option Nat := do
    guard (s.utf8ByteSize ≤ 78 && s.all Char.isDigit)
    let n ← s.toNat?
    guard (n < 2^256 && s == toString n)
    return n
  let t : Terms := ⟨← decimal amount, ← decimal tip, ← decimal cap⟩
  guard (t.amount > 0 && t.cap > 0 && t.tip ≤ t.cap)
  return t

structure Credit where
  received : Request
  hash : ByteArray
  index : Nat
  pins : Pinned
  accounts : Pair

structure Quote where
  block : Block
  accounts : Pair
  pending : Nat

structure Plan where
  request : Request
  account : Sepolia.Account
  block : Block
  root : ByteArray

/-- This profile returns at most the incoming credit including the maximum
gas debit. A pending nonce or intervening spend requires a fresh review. -/
def admissible (credit : Credit) (q : Quote) (r : Request) : Bool :=
  decide (r.network = chainId ∧ r.sender = credit.received.recipient ∧
    r.recipient = credit.received.sender ∧ r.sender = q.accounts.sender.address ∧
    r.recipient = q.accounts.recipient.address ∧ r.sender ≥ 65536 ∧ r.recipient ≥ 65536 ∧
    r.nonce = credit.accounts.recipient.nonce ∧ r.nonce = q.accounts.sender.nonce ∧
    r.nonce = q.pending ∧ r.maxDebit ≤ credit.received.amount ∧
    r.maxDebit ≤ q.accounts.sender.balance ∧ q.block.baseFee ≤ r.cap ∧ valid r = true)

theorem bounded_return {credit q r} (h : admissible credit q r = true) :
    r.sender = credit.received.recipient ∧ r.recipient = credit.received.sender ∧
    r.nonce = q.pending ∧ r.maxDebit ≤ credit.received.amount ∧
    r.maxDebit ≤ q.accounts.sender.balance := by
  unfold admissible at h
  obtain ⟨_, sender, recipient, _, _, _, _, _, _, nonce, budget, funds, _, _⟩ :=
    of_decide_eq_true h
  exact ⟨sender, recipient, nonce, budget, funds⟩

def prepare (credit : Credit) (q : Quote) (t : Terms) : Option Plan := do
  let bob := q.accounts.sender
  let r : Request := ⟨chainId, credit.received.recipient, credit.received.sender,
    bob.nonce, t.amount, t.tip, t.cap, transferGas⟩
  guard (admissible credit q r)
  let a : Sepolia.Account := ⟨chainId, bob.address, bob.nonce, bob.balance, q.block.baseFee⟩
  return ⟨r, a, q.block, q.accounts.root⟩

private def need {α} (label : String) : Option α → IO α
  | some value => pure value
  | none => throw (IO.userError label)

private def latest (j : Eip712.Json) : Option (Block × ByteArray) := do
  let b ← readBlock (← fixedData j "hash" 32) j
  return (b, ← fixedData j "stateRoot" 32)

private def validateHeader (required : Bool) (j : Eip712.Json) : IO Unit := do
  if required && !RawBlock.matchesHash Keccak.dangerouslyAcceptUnverified j then
    throw (IO.userError "quote header hash mismatch")

def quote (exchange : Exchange) (offset : UInt64) (credit : Credit)
    (requireLink : Bool) : IO Quote := do
  let prior := credit.pins.block
  let canonical ← fetch exchange (offset+20) (.numbered (some prior.number))
  validateHeader requireLink canonical
  let current ← need "incoming block changed" (readBlock prior.hash canonical)
  let root ← need "incoming state root" (fixedData canonical "stateRoot" 32)
  unless atIndex canonical credit.index credit.hash && current.height == prior.number && current.baseFee == credit.pins.baseFee &&
      current.parent.data == credit.pins.parent.hash.data && root.data == credit.accounts.root.data do
    throw (IO.userError "inconsistent incoming block")
  let header ← fetch exchange (offset+21) .latest
  validateHeader requireLink header
  let (b, state) ← need "quote header" (latest header)
  if b.height < prior.number || ((b.height == prior.number) != (b.hash.data == prior.hash.data)) ||
      (b.height == prior.number && (!atIndex header credit.index credit.hash || state.data != root.data || b.baseFee != current.baseFee ||
        b.parent.data != current.parent.data)) ||
      (b.height == prior.number+1 && b.parent.data != prior.hash.data) then
    throw (IO.userError "quote precedes or conflicts with credit")
  let sender := credit.received.recipient
  let recipient := credit.received.sender
  let balance ← need "return balance" (scalar (← fetch exchange (offset+22) (.account .balance sender b.hash)))
  let other ← need "peer balance" (scalar (← fetch exchange (offset+23) (.account .balance recipient b.hash)))
  let nonce ← need "return nonce" (scalar (← fetch exchange (offset+24) (.account .nonce sender b.hash)))
  let snapshot : Snapshot := ⟨chainId, b.height, b.hash, sender, recipient, nonce, balance, other⟩
  let accounts ← proveSnapshot exchange (offset+25) snapshot header
  let pending ← need "pending nonce" (scalar (← fetch exchange (offset+27) (.pendingNonce sender)))
  let recheck ← fetch exchange (offset+28) .latest
  validateHeader requireLink recheck
  let (again, commitment) ← need "quote recheck" (latest recheck)
  unless (b.height != prior.number || atIndex recheck credit.index credit.hash) &&
      b.hash.data == again.hash.data && state.data == commitment.data &&
      b.height == again.height && b.parent.data == again.parent.data && b.baseFee == again.baseFee do
    throw (IO.userError "quote head changed")
  return ⟨b, accounts, pending⟩

def estimatedFee (a : Sepolia.Account) (r : Request) : Nat :=
  min r.cap (a.baseFee + r.tip) * r.transaction.gasLimit

def report (p : Plan) : String :=
  let r := p.request
  let estimate := estimatedFee p.account r
  "{\"trust\":\"rpc-only\",\"action\":\"unsigned-return\",\"chainId\":11155111,\"sender\":\"" ++
    addressHex r.sender ++ "\",\"recipient\":\"" ++ addressHex r.recipient ++
    "\",\"amountWei\":\"" ++ toString r.amount ++ "\",\"nonce\":\"" ++ toString r.nonce ++
    "\",\"balanceWei\":\"" ++ toString p.account.balance ++ "\",\"height\":" ++ toString p.block.height ++
    ",\"blockHash\":\"" ++ dataHex p.block.hash ++ "\",\"stateRoot\":\"" ++ dataHex p.root ++
    "\",\"baseFeeWei\":\"" ++ toString p.account.baseFee ++ "\",\"gasLimit\":21000,\"tipCapWei\":\"" ++
    toString r.tip ++ "\",\"feeCapWei\":\"" ++ toString r.cap ++ "\",\"estimatedFeeWei\":\"" ++
    toString estimate ++ "\",\"maxDebitWei\":\"" ++ toString r.maxDebit ++ "\",\"signingHash\":\"" ++
    dataHex (Tx.signingHash r.transaction) ++ "\"}"

def preview (exchange : Exchange) (e : Expected) (t : Terms) (requireLink : Bool) (offset : UInt64) : IO (String × Bool) := do
  let result ← IO.mkRef (none : Option Credit)
  let (incoming, passed) ← replay exchange (fun _ => pure ()) .accounts e offset
    (fun leg => result.set (some ⟨leg.request, e.hash, leg.index, leg.pins, leg.after⟩)) requireLink
  unless passed do return (incoming, false)
  let credit ← need "missing credit" (← result.get)
  let p ← need "unsafe return terms or nonce" (prepare credit (← quote exchange offset credit requireLink) t)
  let checks := if requireLink then ",\"quoteHeaderHashesChecked\":true" else ""
  return ("{\"incoming\":" ++ incoming ++ checks ++ ",\"plan\":" ++ report p ++ "}", true)

#print axioms bounded_return
end EthereumWallet.Sepolia.Replay.ReturnPlan
