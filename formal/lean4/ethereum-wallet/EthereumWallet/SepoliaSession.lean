import EthereumWallet.SepoliaNative
import EthereumWallet.RoundTripTests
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

/-- A new review is possible only for a later head and the same debit,
account and balance. It does not confer permission to act. -/
def renewable (p q : Plan) : Bool :=
  decide (p.request = q.request ∧ p.account.balance = q.account.balance ∧
    p.block.height < q.block.height ∧ p.block.hash.data ≠ q.block.hash.data ∧
    (p.block.height + 1 = q.block.height → q.block.parent.data = p.block.hash.data)) &&
    acceptable p.request.sender q

theorem renewable_bound {p q} (h : renewable p q = true) :
    p.request = q.request ∧ p.account.balance = q.account.balance ∧
    p.block.height < q.block.height := by
  unfold renewable at h
  obtain ⟨r, bal, height, _⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  exact ⟨r, bal, height⟩

private inductive Review where
  | declined
  | stale
  | approved (reviewed fresh : Plan)

/-- No action before a stable review. At most three decisions per stage.
A changed head consumes the decision. A refused read ends the session. -/
private def review (confirm : Plan → IO Bool) (refresh : Plan → IO (Option Plan)) :
    Nat → Plan → IO Review
  | 0, _ => pure .stale
  | fuel+1, p => do
    unless ← confirm p do return .declined
    let some q ← refresh p | return .stale
    if unchanged p q then return .approved p q
    unless renewable p q do return .stale
    review confirm refresh fuel q

private structure Ready where
  plan : Plan
  signed : TxSign.Signed
  refresh : IO (Option Plan)

/-- Only a public quote reader survives signing. The key stays local. -/
private def once (create : IO Bool) (draw : IO ByteArray)
    (preparePlan : Nat → IO (Option (Plan × IO (Option Plan))))
    (confirm : Plan → IO Bool) : IO (Option Ready) := do
  try
    unless ← create do return none
    let some key ← sample draw 4 | return none
    let some address := Native.addressOf key | return none
    let some (reviewed, refresh) ← preparePlan address | return none
    unless acceptable address reviewed do return none
    let .approved stable fresh ← review confirm (fun _ => refresh) 3 reviewed | return none
    let some signed := finish key stable fresh (some stable.request) | return none
    return some ⟨stable, signed, refresh⟩
  catch _ =>
    -- Neither exception text nor partial inputs belong in a host log.
    return none

private def prompt (message answer : String) : IO Bool := do
  let input ← IO.getStdin
  let output ← IO.getStderr
  unless (← input.isTty) && (← output.isTty) do return false
  -- Discourage pretyped responses and lines copied from an earlier prompt.
  -- This public challenge is not account entropy or user authentication.
  let nonce ← IO.getRandomBytes 4
  unless nonce.size == 4 do return false
  let answer := answer ++ " " ++ EVMCleanroom.Precompiles.toHex nonce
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

private def challenge (action : String) (p : Plan) (digest : String) : String :=
  action ++ " SEPOLIA " ++ (digest.takeEnd 8).toString ++ " " ++ toString p.block.height

private def quoteNotice (p : Plan) : String :=
  "\nRPC-supplied block " ++ toString p.block.height ++ " " ++ dataHex p.block.hash ++
  "\nA later block requires a new decision. Check the fee each time."

private def confirmation (fixture : Bool) (p : Plan) : IO Bool := do
  let r := p.request
  let digest := dataHex (Tx.signingHash r.transaction)
  let label := if fixture then "OFFLINE REHEARSAL · Published fixture only.\n" else ""
  prompt (label ++ "Sign one Sepolia 11155111 test transfer? This does not broadcast.\n" ++
    "From " ++ addressHex r.sender ++ "\nTo " ++ addressHex r.recipient ++
    "\nValue in wei " ++ toString r.amount ++ "   Nonce " ++ toString r.nonce ++
    "\nGas 21000   Tip cap in wei " ++ toString r.tip ++ "   Fee cap in wei " ++ toString r.cap ++
    "\nEstimated fee in wei " ++ toString (estimatedFee p.account r) ++
    "\nMaximum debit in wei " ++ toString r.maxDebit ++
    "\nBalance in wei " ++ toString p.account.balance ++
    quoteNotice p ++ "\nSigning hash " ++ digest)
    (challenge (if fixture then "TEST SIGN" else "SIGN") p digest)

private def captured (create : IO Bool) (draw : IO ByteArray) (confirm : Plan → IO Bool)
    (exchange : Exchange) (input : Nat → IO (Option (Expected × Terms))) :
    IO (Option Ready) :=
  once create draw (fun address => do
    let some (e, terms) ← input address | return none
    unless e.recipient == address do return none
    let result ← IO.mkRef (none : Option Credit)
    let (_, passed) ← replay exchange (fun _ => pure ()) .accounts e 0
      (fun leg => result.set (some ⟨leg.request, e.hash, leg.index, leg.pins, leg.after⟩)) true
    unless passed do return none
    let some credit ← result.get | return none
    let some p := prepare credit (← quote exchange 0 credit true) terms | return none
    let refresh : IO (Option Plan) := do
      let some network := scalar (← fetch exchange 119 .chain) | return none
      unless network == chainId do return none
      return prepare credit (← quote exchange 100 credit true) terms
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

private def current (exchange : Exchange) (refresh : IO (Option Plan)) (p : Plan) :
    IO (Option Plan) := do
  unless scalar (← fetch exchange 129 .chain) == some chainId do return none
  unless scalar (← fetch exchange 130 (.pendingNonce p.request.sender)) == some p.request.nonce do
    return none
  let j ← fetch exchange 131 .latest
  unless RawBlock.matchesHash Keccak.dangerouslyAcceptUnverified j do return none
  let some hash := fixedData j "hash" 32 | return none
  let some b := readBlock hash j | return none
  let some root := fixedData j "stateRoot" 32 | return none
  let observed := {p with block := b, root, account := {p.account with baseFee := b.baseFee}}
  if unchanged p observed then return some observed
  unless renewable p observed do return none
  -- Recheck the incoming pin and both account proofs before a new prompt.
  let some full ← refresh | return none
  unless unchanged observed full do return none
  return some full

/-- Called only with the result of finish. No retry, even on transport failure.
The host must disable redirects, retries and request logging. -/
private def attempt (exchange : Exchange) (confirm : Plan → ByteArray → IO Bool)
    (ready : Ready) : IO Outcome := do
  let s := ready.signed
  try
    match ← review (fun p => confirm p s.hash) (current exchange ready.refresh) 3 ready.plan with
    | .declined => return .declined
    | .stale => return .stale
    | .approved p _ => unless p.request == ready.plan.request do return .stale
  catch _ => return .stale
  let message := "{\"jsonrpc\":\"2.0\",\"id\":132,\"method\":\"eth_sendRawTransaction\"," ++
    "\"params\":[\"" ++ dataHex s.raw ++ "\"]}"
  try
    if acknowledges s.hash (← exchange message 2048) then return .acknowledged
    return .uncertain
  catch _ => return .uncertain

private def submission (fixture : Bool) (p : Plan) (hash : ByteArray) : IO Bool := do
  let r := p.request
  let question := if fixture then
      "OFFLINE REHEARSAL · Simulate submission on Sepolia 11155111? No broadcast."
    else "Broadcast once on Sepolia 11155111? This cannot be undone."
  prompt (question ++ "\nFrom " ++
    addressHex r.sender ++ "\nTo " ++ addressHex r.recipient ++
    "\nValue in wei " ++ toString r.amount ++ "   Nonce " ++ toString r.nonce ++
    "\nEstimated fee in wei " ++ toString (estimatedFee p.account r) ++
    "\nMaximum debit in wei " ++ toString r.maxDebit ++
    quoteNotice p ++ "\nTransaction hash " ++ dataHex hash)
    (challenge (if fixture then "TEST SIMULATE" else "SUBMIT") p (dataHex hash))

/-- Future native host integration only. No CLI or browser entry.
The operator supplies the expected credit and terms. The exchange must
use one pinned provider. Never expose the envelope to page code. -/
def interactive (exchange : Exchange) (input : Nat → IO (Option (Expected × Terms))) :
    IO (Option (ByteArray × Outcome)) := do
  let some ready ← captured creation kernelDraw (confirmation false) exchange input | return none
  return some (ready.signed.hash, ← attempt exchange (submission false) ready)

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
    ("head", 3, .stale), ("timestamp", 3, .stale), ("timeout", 4, .uncertain), ("mismatch", 4, .uncertain),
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
        if change == "timestamp" then return headReply.replace "0x65000000" "0x65000001"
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
    unless (← attempt exchange consent ⟨p, signed, pure none⟩) == outcome && (← calls.get) == count do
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

private def advanceHeader (p : Plan) (line : String) : String :=
  let later := "0xe804b037b87c7308913e8dc29ebef889fede6652c48b106196386a3ab9a26622"
  let a := line.replace (dataHex p.block.hash) later
  let b := a.replace (dataHex p.block.parent) (dataHex p.block.hash)
  let b := b.replace "0x65000000" "0x6500000c"
  (b.replace "\"number\":\"0x10\"" "\"number\":\"0x11\"").replace "0x59682f00" "0x5f5e1000"

/-- Hold the signature fixed while the estimated fee changes. The new
quote must be checked and explicitly approved before the only dispatch. -/
private def checkRenewal (p q : Plan) (s : TxSign.Signed) : IO Bool := do
  unless renewable p q && estimatedFee q.account q.request == 54600000000000 &&
      challenge "SIGN" p (dataHex s.signingHash) != challenge "SIGN" q (dataHex s.signingHash) do
    return false
  let rows := (include_str "../vectors/sepolia-return.jsonl").splitOn "\n"
  let some block := rows[55]? | return false
  let later := advanceHeader p (block.replace "\"id\":28," "\"id\":131,")
  let cases : List (String × Outcome × Nat × Nat) := [
    ("accept", .acknowledged, 2, 7), ("cancel", .declined, 2, 3),
    ("missing", .stale, 1, 3), ("different", .stale, 1, 3)]
  for (change, outcome, prompts, requests) in cases do
    let calls ← IO.mkRef 0
    let approvals ← IO.mkRef 0
    let proofs ← IO.mkRef 0
    let refresh := do
      proofs.modify (· + 1)
      return if change == "missing" then none else some (if change == "different" then p else q)
    let confirm := fun (plan : Plan) (hash : ByteArray) => do
      approvals.modify (· + 1)
      unless hash.data == s.hash.data do return false
      if (← approvals.get) == 1 then return unchanged p plan
      return (← proofs.get) == 1 && unchanged q plan && change != "cancel"
    let exchange : Exchange := fun request _ => do
      calls.modify (· + 1)
      match ← calls.get with
      | 1 | 4 => return "{\"jsonrpc\":\"2.0\",\"id\":129,\"result\":\"0xaa36a7\"}"
      | 2 | 5 => return "{\"jsonrpc\":\"2.0\",\"id\":130,\"result\":\"0x0\"}"
      | 3 | 6 => return later
      | 7 =>
        unless (← approvals.get) == 2 && request.contains (dataHex s.raw) do return ""
        return "{\"jsonrpc\":\"2.0\",\"id\":132,\"result\":\"" ++ dataHex s.hash ++ "\"}"
      | _ => return ""
    unless (← attempt exchange confirm ⟨p, s, refresh⟩) == outcome &&
        (← calls.get) == requests && (← approvals.get) == prompts && (← proofs.get) == 1 do
      return false
  let count ← IO.mkRef 0
  let roll := fun (plan : Plan) => do
    count.modify (· + 1)
    let b := plan.block
    let hash : ByteArray := ⟨Array.replicate 32 (b.height + 1).toUInt8⟩
    return some {plan with block := {b with height := b.height + 1, parent := b.hash, hash}}
  let .stale ← review (fun _ => pure true) roll 3 p | return false
  unless (← count.get) == 3 do return false
  for rejected in [
    {q with block := {q.block with height := p.block.height}},
    {q with block := {q.block with parent := p.block.parent}},
    {q with request := {q.request with amount := q.request.amount - 1}},
    {q with account := {q.account with balance := q.account.balance + 1}}] do
    if renewable p rejected then return false
  return true

private def fixtureCapture (p : Plan) (expected : Expected) (change : String)
    (answers : IO.Ref Nat) (terminal := false) : IO (Option Ready) := do
  let original := ((include_str "../vectors/sepolia-return.jsonl").splitOn "\n").take 56
  -- Recheck chain at 119 and collect a second quote at IDs 120 through 128.
  let moving := change == "advance" || change == "decline"
  let mut extra := []
  for id in [19:29] do
    let src := if id == 19 then 1 else id
    for i in [0:2] do
      let some line := original[(src-1)*2+i]? | return none
      let next := line.replace ("\"id\":" ++ toString src ++ ",")
        ("\"id\":" ++ toString (100+id) ++ ",")
      let row := if change == "chain" && id == 19 && i == 1 then next.replace "0xaa36a7" "0x1"
        else if change == "timestamp" && id == 21 && i == 1 then next.replace "0x65000000" "0x65000001"
        else if change == "pending" && id == 27 && i == 1 then next.replace "\"0x0\"" "\"0x1\""
        else next
      let moved := if moving && ((i == 0 && id ≥ 22 && id ≤ 26) ||
          (i == 1 && (id == 21 || id == 28))) then advanceHeader p row else row
      extra := extra ++ [moved]
  let rows := original ++ extra ++ (if change == "advance" then extra else [])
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
    if terminal then
      unless unchanged p plan && change == "" do return false
      return ← confirmation true plan
    if (← answers.get) == 1 then return unchanged p plan && change != "cancel"
    return change == "advance" && renewable p plan
  let draws ← IO.mkRef [K256.natTo32 0, K256.natTo32 K256.n, K256.natTo32 1]
  let result ← captured (pure true) (fixtureDraw draws) confirm exchange input
  if result.isSome && !(← data.get).isEmpty then throw (IO.userError "unused evidence")
  return result

/-- Public fixtures only. The returned action is bound to the in-memory
peer below. No host exchange, key, raw bytes or alternate transfer can
be supplied by the page. The single-threaded worker discards the action
on the next form transition. -/
def demoReturn (p : Plan) (consent : Request) (terminal : Bool) : IO (Option (IO Bool)) := do
  unless consent == RoundTripTests.outbound && p.request == consent do return none
  let a := RoundTripTests.inbound
  let e : Expected := ⟨EVMCleanroom.Precompiles.hex RoundTripTests.hashIn,
    a.sender, a.recipient, a.amount⟩
  let answers ← IO.mkRef 0
  let some ready ← fixtureCapture p e "" answers terminal | return none
  unless (← answers.get) == 1 && unchanged p ready.plan &&
      RoundTripTests.checkReturn ready.signed == some (.included true 52500000000000 true) do
    return none
  let rows := (include_str "../vectors/sepolia-return.jsonl").splitOn "\n"
  let some block := rows[55]? | return none
  let localHash := "0x" ++ RoundTripTests.hashOut
  let send := "{\"jsonrpc\":\"2.0\",\"id\":132,\"method\":\"eth_sendRawTransaction\"," ++
    "\"params\":[\"0x" ++ RoundTripTests.rawOut ++ "\"]}"
  let pending ← IO.mkRef [
    (Query.chain.encode 129, "{\"jsonrpc\":\"2.0\",\"id\":129,\"result\":\"0xaa36a7\"}"),
    ((Query.pendingNonce consent.sender).encode 130,
      "{\"jsonrpc\":\"2.0\",\"id\":130,\"result\":\"0x0\"}"),
    (Query.latest.encode 131, block.replace "\"id\":28," "\"id\":131,"),
    (send, "{\"jsonrpc\":\"2.0\",\"id\":132,\"result\":\"" ++ localHash ++ "\"}")]
  let exchange : Exchange := fun request limit => do
    let (q, reply) :: rest ← pending.get | throw (IO.userError "expired simulation")
    pending.set rest
    unless q == request && reply.utf8ByteSize ≤ limit do throw (IO.userError "unexpected request")
    return reply
  let confirm := fun q hash => do
    unless unchanged p q && dataHex hash == localHash do return false
    if terminal then return ← submission true q hash
    return true
  return some (do
    let outcome ← attempt exchange confirm ready
    return outcome == .acknowledged && (← pending.get).isEmpty)

/-- Fixed-key test with the public generator. Only a Boolean leaves this
entry. Check rejection before any secret operation, and before refresh. -/
def checkFixtures (plan : Plan) (expected : Expected) (raw : ByteArray) : IO Bool := do
  let answers ← IO.mkRef 0
  let some ⟨p, signed, _⟩ ← fixtureCapture plan expected "" answers | return false
  unless signed.raw.data == raw.data && (← answers.get) == 1 do return false
  unless unchanged plan p && (← checkAttempt p signed raw) do return false
  answers.set 0
  let some advanced ← fixtureCapture plan expected "advance" answers | return false
  unless (← answers.get) == 2 && advanced.signed.raw.data == raw.data &&
      (← checkRenewal plan advanced.plan signed) do return false
  answers.set 0
  unless (← fixtureCapture plan expected "decline" answers).isNone && (← answers.get) == 2 do
    return false
  for change in ["cancel", "chain", "pending", "timestamp"] do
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

#print axioms renewable_bound
#print axioms ack_bound
#print axioms finish_bound
end EthereumWallet.Sepolia.Session
