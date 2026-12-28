import EthereumWallet.SepoliaNative
import EthereumWallet.SepoliaReturn

/-! #1722. Experimental, native Linux operator boundary. No page, CLI
argument, environment variable or capture can supply an account secret.
No built-in transport. The browser demo does not call interactive.
The runtime, terminal, device files and host are trusted. Process exit is
required after one operation. Lean heap and OS buffer erasure are unproved. -/
namespace EthereumWallet.Sepolia.Session
open EVMCleanroom hiding Plan
open L4Factoidal.Crypto Replay Replay.Reader Replay.ReturnPlan

private def sample (draw : IO ByteArray) : Nat → IO (Option K256.SecretKey)
  | 0 => pure none
  | fuel+1 => do
    let bytes ← draw
    if bytes.size != 32 then return none
    match K256.SecretKey.ofBytes? bytes with
    | some key => return some key
    | none => sample draw fuel

/-- The kernel random device is a host assumption. A short read or I/O
error aborts. No reduction of a random integer and no software PRNG. -/
private def kernelDraw : IO ByteArray :=
  IO.FS.withFile "/dev/random" .read fun h => h.read 32

def unchanged (p q : Plan) : Bool :=
  decide (p.request = q.request ∧ p.account.network = q.account.network ∧
    p.account.address = q.account.address ∧ p.account.nonce = q.account.nonce ∧
    p.account.balance = q.account.balance ∧ p.account.baseFee = q.account.baseFee ∧
    p.block.hash.data = q.block.hash.data ∧ p.block.height = q.block.height ∧
    p.block.parent.data = q.block.parent.data ∧ p.block.baseFee = q.block.baseFee ∧
    p.root.data = q.root.data)

/-- Approval for one quote cannot carry over to a different snapshot. -/
def finish (key : K256.SecretKey) (reviewed fresh : Plan) (consent : Option Request) :
    Option TxSign.Signed :=
  if unchanged reviewed fresh then
    Native.signApproved Keccak.dangerouslyAcceptUnverified SecpRecovery.dangerouslyAcceptUnverified
      key fresh.account fresh.request consent
  else none

theorem finish_bound {key reviewed fresh consent signed}
    (h : finish key reviewed fresh consent = some signed) :
    consent = some reviewed.request ∧ reviewed.request = fresh.request ∧
    reviewed.block.hash.data = fresh.block.hash.data ∧ reviewed.root.data = fresh.root.data ∧
    fresh.account.network = chainId ∧ fresh.request.maxDebit ≤ fresh.account.balance := by
  unfold finish at h
  split at h
  · rename_i same
    unfold unchanged at same
    obtain ⟨r, _, _, _, _, _, block, _, _, _, root⟩ := of_decide_eq_true same
    obtain ⟨_, approved, network, _, _, funds⟩ := Native.signApproved_requires_approval h
    exact ⟨by rw [r, approved], r, block, root, network, funds⟩
  · contradiction

private def acceptable (address : Nat) (p : Plan) : Bool :=
  p.request.sender == address && p.account.address == address && p.account.network == chainId &&
    p.request.network == chainId && p.account.nonce == p.request.nonce &&
    p.request.maxDebit ≤ p.account.balance && p.account.baseFee == p.block.baseFee &&
    p.account.baseFee ≤ p.request.cap && p.block.hash.size == 32 && p.root.size == 32 &&
    p.request.sender ≥ 65536 && p.request.recipient ≥ 65536 && valid p.request

/-- No handle escapes. The host sees a public address, then a public
plan. There is one straight-line attempt and no retry after consent.
Fresh observations are requested only after the exact review succeeds. -/
private def once (create : IO Bool) (draw : IO ByteArray)
    (preparePlan : Nat → IO (Option (Plan × IO (Option Plan))))
    (confirm : Plan → IO Bool) : IO (Option (Plan × TxSign.Signed)) := do
  try
    unless ← create do return none
    let some key ← sample draw 4 | return none
    let some address := Native.addressOf key | return none
    let some (reviewed, refresh) ← preparePlan address | return none
    unless acceptable address reviewed do return none
    unless ← confirm reviewed do return none
    let some fresh ← refresh | return none
    return (finish key reviewed fresh (some reviewed.request)).map (fresh, ·)
  catch _ =>
    -- Neither exception text nor partial inputs belong in a host log.
    return none

private def prompt (message answer : String) : IO Bool := do
  let input ← IO.getStdin
  let output ← IO.getStderr
  unless (← input.isTty) && (← output.isTty) do return false
  output.putStrLn message
  output.putStrLn ("Type " ++ answer ++ " to proceed. Anything else cancels.")
  output.flush
  return (← input.getLine) == answer ++ "\n"

private def creation : IO Bool := do
  unless System.Platform.target.contains "linux" do return false
  prompt ("EXPERIMENTAL UNDER-REVIEWED CODE - USE WITH CARE - DO NOT CREATE PUBLIC SERVICES " ++
    "USING THIS WITHOUT CAREFUL INDEPENDENT EXPERT REVIEW.\nSepolia 11155111 only. " ++
    "Create one disposable test account? No backup. Closing loses access. Never use real funds.")
    "CREATE SEPOLIA TEST ACCOUNT"

private def confirmation (p : Plan) : IO Bool := do
  let r := p.request
  let digest := dataHex (Tx.signingHash r.transaction)
  prompt ("Sign one Sepolia 11155111 test transfer? This does not broadcast.\n" ++
    "From " ++ addressHex r.sender ++ "\nTo " ++ addressHex r.recipient ++
    "\nValue in wei " ++ toString r.amount ++ "   Nonce " ++ toString r.nonce ++
    "\nGas 21000   Tip cap in wei " ++ toString r.tip ++ "   Fee cap in wei " ++ toString r.cap ++
    "\nEstimated fee in wei " ++ toString (estimatedFee p.account r) ++
    "\nMaximum debit in wei " ++ toString r.maxDebit ++
    "\nBalance in wei " ++ toString p.account.balance ++
    "\nRPC-supplied block " ++ dataHex p.block.hash ++ "\nSigning hash " ++ digest)
    ("SIGN SEPOLIA " ++ (digest.takeEnd 8).toString)

private def captured (create : IO Bool) (draw : IO ByteArray) (confirm : Plan → IO Bool)
    (exchange : Exchange) (input : Nat → IO (Option (Expected × Terms))) :
    IO (Option (Plan × TxSign.Signed)) :=
  once create draw (fun address => do
    let some (e, terms) ← input address | return none
    unless e.recipient == address do return none
    let result ← IO.mkRef (none : Option Credit)
    let (_, passed) ← replay exchange (fun _ => pure ()) .accounts e 0
      (fun leg => result.set (some ⟨leg.request, leg.pins, leg.after⟩))
    unless passed do return none
    let some credit ← result.get | return none
    let some p := prepare credit (← quote exchange 0 credit) terms | return none
    let refresh : IO (Option Plan) := do
      let some network := scalar (← fetch exchange 119 .chain) | return none
      unless network == chainId do return none
      return prepare credit (← quote exchange 100 credit) terms
    return some (p, refresh)) confirm

/-- After dispatch, even an RPC error cannot rule out propagation.
The only public identifier retained is computed locally. -/
inductive Outcome where
  | declined
  | stale
  | uncertain
  | acknowledged
  deriving BEq

def acknowledges (hash : ByteArray) (body : String) : Bool :=
  decide (hash.size = 32 ∧ hash.data ≠ (K256.natTo32 0).data ∧
    (rawResult 132 body).map ByteArray.data = some hash.data)

theorem ack_bound {hash body} (h : acknowledges hash body = true) :
    hash.size = 32 ∧ (rawResult 132 body).map ByteArray.data = some hash.data := by
  obtain ⟨length, _, matchesHash⟩ := of_decide_eq_true h
  exact ⟨length, matchesHash⟩

private def current (exchange : Exchange) (p : Plan) : IO Bool := do
  unless scalar (← fetch exchange 129 .chain) == some chainId do return false
  unless scalar (← fetch exchange 130 (.pendingNonce p.request.sender)) == some p.request.nonce do
    return false
  let j ← fetch exchange 131 .latest
  let some b := readBlock p.block.hash j | return false
  let some root := fixedData j "stateRoot" 32 | return false
  return b.height == p.block.height && b.parent.data == p.block.parent.data &&
    b.baseFee == p.block.baseFee && root.data == p.root.data

/-- Called only with the result of finish. No retry, even on transport failure.
The host must disable redirects, retries and request logging. -/
private def attempt (exchange : Exchange) (confirm : Plan → ByteArray → IO Bool)
    (p : Plan) (s : TxSign.Signed) : IO Outcome := do
  try
    unless ← confirm p s.hash do return .declined
    unless ← current exchange p do return .stale
  catch _ => return .stale
  let message := "{\"jsonrpc\":\"2.0\",\"id\":132,\"method\":\"eth_sendRawTransaction\"," ++
    "\"params\":[\"" ++ dataHex s.raw ++ "\"]}"
  try
    if acknowledges s.hash (← exchange message 2048) then return .acknowledged
    return .uncertain
  catch _ => return .uncertain

private def submission (p : Plan) (hash : ByteArray) : IO Bool := do
  let r := p.request
  prompt ("Broadcast once on Sepolia 11155111? This cannot be undone.\nFrom " ++
    addressHex r.sender ++ "\nTo " ++ addressHex r.recipient ++
    "\nValue in wei " ++ toString r.amount ++ "   Nonce " ++ toString r.nonce ++
    "\nMaximum debit in wei " ++ toString r.maxDebit ++ "\nTransaction hash " ++ dataHex hash)
    ("SUBMIT SEPOLIA " ++ ((dataHex hash).takeEnd 8).toString)

/-- Future native host integration only. No CLI or browser entry.
The operator supplies the expected credit and terms. The exchange must
use one pinned provider. Never expose the envelope to page code. -/
def interactive (exchange : Exchange) (input : Nat → IO (Option (Expected × Terms))) :
    IO (Option (ByteArray × Outcome)) := do
  let some (p, signed) ← captured creation kernelDraw confirmation exchange input | return none
  return some (signed.hash, ← attempt exchange submission p signed)

private def checkAttempt (p : Plan) (signed : TxSign.Signed) (raw : ByteArray) : IO Bool := do
  let rows := (include_str "../vectors/sepolia-return.jsonl").splitOn "\n"
  let some block := rows[55]? | return false
  let headReply := block.replace "\"id\":28," "\"id\":131,"
  let hash := dataHex signed.hash
  let reply := "{\"jsonrpc\":\"2.0\",\"id\":132,\"result\":\"" ++ hash ++ "\"}"
  let send := "{\"jsonrpc\":\"2.0\",\"id\":132,\"method\":\"eth_sendRawTransaction\",\"params\":[\"" ++
    dataHex raw ++ "\"]}"
  let cases : List (String × Nat × Outcome) := [
    ("cancel", 0, .declined), ("chain", 1, .stale), ("nonce", 2, .stale),
    ("head", 3, .stale), ("timeout", 4, .uncertain), ("mismatch", 4, .uncertain),
    ("rpcError", 4, .uncertain), ("", 4, .acknowledged)]
  for (change, count, outcome) in cases do
    let calls ← IO.mkRef 0
    let approved ← IO.mkRef false
    let exchange : Exchange := fun request limit => do
      calls.modify (· + 1)
      unless ← approved.get do throw (IO.userError "early request")
      match ← calls.get with
      | 1 =>
        unless request == Query.chain.encode 129 do return ""
        let id := if change == "chain" then "0x1" else "0xaa36a7"
        return "{\"jsonrpc\":\"2.0\",\"id\":129,\"result\":\"" ++ id ++ "\"}"
      | 2 =>
        unless request == (Query.pendingNonce p.request.sender).encode 130 do return ""
        let n := if change == "nonce" then "0x1" else "0x0"
        return "{\"jsonrpc\":\"2.0\",\"id\":130,\"result\":\"" ++ n ++ "\"}"
      | 3 =>
        unless request == Query.latest.encode 131 do return ""
        return if change == "head" then headReply.replace "0x10" "0x11" else headReply
      | 4 =>
        unless request == send && limit == 2048 do return ""
        if change == "timeout" then throw (IO.userError "lost reply")
        if change == "mismatch" then return reply.replace hash (dataHex (K256.natTo32 1))
        if change == "rpcError" then return "{\"jsonrpc\":\"2.0\",\"id\":132,\"error\":{}}"
        return reply
      | _ => throw (IO.userError "retry")
    let consent := fun q h => do
      approved.set (unchanged p q && dataHex h == hash && change != "cancel")
      approved.get
    unless (← attempt exchange consent p signed) == outcome && (← calls.get) == count do
      return false
  for bad in ["", "{}", reply.replace hash (dataHex (K256.natTo32 1)),
    reply.replace hash (dataHex (K256.natTo32 0)), reply.replace "132," "131,",
    reply.replace "132," "132,\"id\":132,", reply.replace "132," "132,\"error\":{},",
    reply ++ String.ofList (List.replicate 2048 ' ')] do
    if acknowledges signed.hash bad then return false
  return true

/- Native self-test only. No use of the kernel device or operator prompt.
   Candidate bytes are public examples, including zero and the group order. -/
private def fixtureDraw (items : IO.Ref (List ByteArray)) : IO ByteArray := do
  let head :: tail ← items.get | throw (IO.userError "exhausted fixture")
  items.set tail
  return head

private def fixtureCapture (p : Plan) (expected : Expected) (change : String)
    (answers : IO.Ref Nat) : IO (Option (Plan × TxSign.Signed)) := do
  let original := ((include_str "../vectors/sepolia-return.jsonl").splitOn "\n").take 56
  -- Recheck chain at 119 and collect a second quote at IDs 120 through 128.
  let mut rows := original
  for id in [19:29] do
    let src := if id == 19 then 1 else id
    for i in [0:2] do
      let some line := original[(src-1)*2+i]? | return none
      let next := line.replace ("\"id\":" ++ toString src ++ ",")
        ("\"id\":" ++ toString (100+id) ++ ",")
      let row := if change == "chain" && id == 19 && i == 1 then next.replace "0xaa36a7" "0x1"
        else if change == "pending" && id == 27 && i == 1 then next.replace "\"0x0\"" "\"0x1\""
        else next
      rows := rows ++ [row]
  let data ← IO.mkRef rows
  let exchange : Exchange := fun request limit => do
    let q :: r :: tail ← data.get | throw (IO.userError "short fixture")
    unless q == request && r.utf8ByteSize ≤ limit do throw (IO.userError "fixture mismatch")
    data.set tail
    return r
  let input := fun address => do
    if address != expected.recipient then return none
    return some (expected, Terms.mk p.request.amount p.request.tip p.request.cap)
  let confirm := fun plan => do
    answers.modify (· + 1)
    return unchanged p plan && change != "cancel"
  let draws ← IO.mkRef [K256.natTo32 0, K256.natTo32 K256.n, K256.natTo32 1]
  let result ← captured (pure true) (fixtureDraw draws) confirm exchange input
  if result.isSome && !(← data.get).isEmpty then throw (IO.userError "unused evidence")
  return result

/-- Fixed-key test with the public generator. Only a Boolean leaves this
entry. Check rejection before any secret operation, and before refresh. -/
def checkFixtures (plan : Plan) (expected : Expected) (raw : ByteArray) : IO Bool := do
  let answers ← IO.mkRef 0
  let some (p, signed) ← fixtureCapture plan expected "" answers | return false
  unless signed.raw.data == raw.data && (← answers.get) == 1 do return false
  unless unchanged plan p && (← checkAttempt p signed raw) do return false
  for change in ["cancel", "chain", "pending"] do
    answers.set 0
    let result ← fixtureCapture plan expected change answers
    unless result.isNone && (← answers.get) == 1 do return false
  let calls ← IO.mkRef 0
  let draw : IO ByteArray := do
    calls.modify (· + 1)
    return K256.natTo32 1
  let never := fun (_ : Nat) => do
    calls.modify (· + 100)
    return none
  let accept := fun (_ : Plan) => pure true
  unless (← once (pure false) draw never accept).isNone && (← calls.get) == 0 do return false
  for bad in [pure (K256.natTo32 0), pure (K256.natTo32 K256.n), pure (ByteArray.mk #[1]),
              (throw (IO.userError "injected device error") : IO ByteArray)] do
    unless (← once (pure true) bad never accept).isNone && (← calls.get) == 0 do return false
  let refresh : IO (Option Plan) := do
    calls.modify (· + 100)
    return some plan
  let ready := fun (_ : Nat) => pure (some (plan, refresh))
  unless (← once (pure true) draw ready (fun _ => pure false)).isNone &&
      (← calls.get) == 1 do return false
  let wrong := {plan with account := {plan.account with address := 0}}
  unless (← once (pure true) draw (fun _ => pure (some (wrong, refresh))) accept).isNone &&
      (← calls.get) == 2 do return false
  let some key := K256.SecretKey.ofBytes? (K256.natTo32 1) | return false
  for stale in [
    {plan with block := {plan.block with hash := .empty}},
    {plan with root := .empty},
    {plan with account := {plan.account with balance := plan.account.balance + 1}},
    {plan with account := {plan.account with baseFee := plan.account.baseFee + 1}},
    {plan with request := {plan.request with nonce := plan.request.nonce + 1}},
    {plan with request := {plan.request with amount := plan.request.amount - 1}}] do
    unless (finish key plan stale (some plan.request)).isNone do return false
  return (finish key plan plan none).isNone

#print axioms ack_bound
#print axioms finish_bound
end EthereumWallet.Sepolia.Session
