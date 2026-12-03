import EVMCleanroom.JointCommitments
import EVMCleanroom.BeaconRootsPrelude
import EVMCleanroom.TransactionCodec
import EVMCleanroom.WitnessJSON

/-! Test-only native entry for the restricted commitment checker. Input is
    bounded; no host-computed verdict enters the Lean transition. -/
namespace EVMCleanroom.OrderedCommitmentTestCLI
open Lean (Json toJson)
open EVMCleanroom.TransactionCodec
open EVMCleanroom.CLI (hexBytes)

private def proofNodes (value : Json) : Except String (Array (Array UInt8)) := do
  let nodes ← value.getArr?
  if nodes.size > WitnessAdmission.maxWitnessNodes then throw "too many proof nodes"
  nodes.mapM fun node => do
    EVMCleanroom.CLI.parseBytecode (← node.getStr?)

private def slot (value : Json) : Except String WitnessAdmission.StorageInput := do
  return {
    key := ← decimalField value "key"
    proof := ← proofNodes (← value.getObjVal? "proof") }

private def account (value : Json) : Except String WitnessAdmission.AccountInput := do
  return {
    address := ← decimalField value "address"
    code := ← hexField value "codeHex"
    accountProof := ← proofNodes (← value.getObjVal? "accountProof")
    storage := ← (← arrayField value "storage" CallTransaction.maxKeysPerAccount).mapM slot }

private def rawEntry (value : Json) : Except String SignedTransaction.RawEntry := do
  return { raw := ← hexField value "rawHex", fuel := ← decimalField value "fuel" }

private def parseRequest (value : Json) :
    Except String (HeaderRLP.Fields × HeaderRLP.Fields × List WitnessAdmission.AccountInput × List SignedTransaction.RawEntry) := do
  if (← (← value.getObjVal? "schemaVersion").getNat?) != 3 then throw "schema"
  return (← parseHeader (← value.getObjVal? "parentHeader"),
    ← parseHeader (← value.getObjVal? "childHeader"),
    ← (← arrayField value "accounts" CallTransaction.maxAccounts).mapM account,
    ← (← arrayField value "transactions" TransactionList.maxTransactions).mapM rawEntry)

private def failJSON (e : OrderedCommitments.Error) : Json :=
  Json.mkObj [("status", .str "commitment-refused"), ("reason", .str (reprStr e))]

private def checked (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance) (value : Json) :
    Except String Json := do
  let (parent, child, accounts, entries) ← parseRequest value
  match OrderedCommitments.run a c parent child accounts entries with
  | .error (.prior (.rejected index why)) =>
    return Json.mkObj [("status", .str "rejected"), ("index", (index.map toJson).getD .null),
      ("reason", .str why)]
  | .error (.prior (.indeterminate index why)) =>
    let fields := match why with
      | .frame error => transactionErrorFields error
      | .invalidWitness => [("reason", Json.str "invalidWitness")]
      | .unsupported message => [("reason", Json.str message)]
    return Json.mkObj ([("status", .str "indeterminate"), ("index", (index.map toJson).getD .null)] ++ fields)
  | .error (.prior (.accepted _)) => throw "unexpected accepted prior refusal"
  | .error (.commitment e) => return failJSON e
  | .ok out => return Json.mkObj [("status", .str "commitment-checked"),
      ("transactionRoot", .str (hexBytes out.roots.transactions)),
      ("receiptsRoot", .str (hexBytes out.roots.receipts)),
      ("logsBloom", .str (hexBytes out.roots.logsBloom)),
      ("receipts", toJson out.execution.receipts.length)]

private def projectionLabel : SparseReplace.Error → String
  | .witness why => "witness:" ++ why
  | .unsupported why => "unsupported:" ++ why
  | .internal why => "internal:" ++ why
  | .resourceLimit => "resourceLimit"

private def withdrawal (value : Json) : Except String JointCommitments.Withdrawal := do
  return {
    index := ← decimalField value "index"
    validatorIndex := ← decimalField value "validatorIndex"
    address := ← hexField value "addressHex"
    amount := ← decimalField value "amount" }

private def jointFailure (e : JointCommitments.BlockHashRefusal) : Except String Json := do
  match e with
  | .withdrawalShape =>
    return Json.mkObj [("status", .str "withdrawal-refused"), ("reason", .str "withdrawalShape")]
  | (.withdrawalRoot _) =>
    return Json.mkObj [("status", .str "indeterminate"), ("reason", .str "withdrawalRootUnavailable")]
  | .withdrawalRootMismatch =>
    return Json.mkObj [("status", .str "withdrawal-refused"), ("reason", .str "withdrawalRootMismatch")]
  | .withdrawalStateUnavailable =>
    return Json.mkObj [("status", .str "indeterminate"), ("reason", .str "withdrawalStateUnavailable")]
  | .parentHashWidth =>
    return Json.mkObj [("status", .str "parent-anchor-refused"), ("reason", .str "parentHashWidth")]
  | .parentHashMismatch =>
    return Json.mkObj [("status", .str "parent-anchor-refused"), ("reason", .str "parentHashMismatch")]
  | (.parentHeader _) =>
    return Json.mkObj [("status", .str "parent-anchor-refused"), ("reason", .str "parentHeader")]
  | .hashWidth =>
    return Json.mkObj [("status", .str "block-hash-refused"), ("reason", .str "hashWidth")]
  | .hashMismatch =>
    return Json.mkObj [("status", .str "block-hash-refused"), ("reason", .str "hashMismatch")]
  | (.header _) =>
    return Json.mkObj [("status", .str "header-encoding-refused")]
  | (.postMerge .parentConstants) =>
    return Json.mkObj [("status", .str "header-constant-refused"), ("reason", .str "parentConstants")]
  | (.postMerge .childConstants) =>
    return Json.mkObj [("status", .str "header-constant-refused"), ("reason", .str "childConstants")]
  | (.postMerge (.joint (.prior (.rejected index why)))) =>
    return Json.mkObj [("status", .str "rejected"), ("index", (index.map toJson).getD .null),
      ("reason", .str why)]
  | (.postMerge (.joint (.prior (.indeterminate index why)))) =>
    let fields := match why with
      | .frame error => transactionErrorFields error
      | .invalidWitness => [("reason", Json.str "invalidWitness")]
      | .unsupported message => [("reason", Json.str message)]
    return Json.mkObj ([("status", .str "indeterminate"), ("index", (index.map toJson).getD .null)] ++ fields)
  | (.postMerge (.joint (.prior (.accepted _)))) => throw "unexpected accepted prior refusal"
  | (.postMerge (.joint (.projection e))) =>
    return Json.mkObj [("status", .str "projectionRefused"), ("reason", .str (projectionLabel e))]
  | (.postMerge (.joint (.ordered e))) => return failJSON e
  | (.postMerge (.joint .stateRootMismatch)) =>
    return Json.mkObj [("status", .str "commitment-refused"), ("reason", .str "stateRootMismatch")]

private def jointChecked (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance) (value : Json)
    (postMerge : Bool := false) (blockHash : Bool := false) (parentBound : Bool := false) (withdrawalsBound : Bool := false) : Except String Json := do
  let (parent, child, accounts, entries) ← parseRequest value
  let declared ← if blockHash then hexField value "blockHash" else pure #[]
  let anchor ← if parentBound then hexField value "expectedParentHash" else pure #[]
  let ws ← if withdrawalsBound then
    (← arrayField value "withdrawals" TransactionList.maxTransactions).mapM withdrawal
    else pure []
  let result : Except JointCommitments.BlockHashRefusal
      (JointCommitments.Checked a c parent child accounts entries) :=
    if withdrawalsBound then
      match JointCommitments.runWithdrawalsBound a c parent child anchor declared accounts entries ws with
      | .ok out => .ok out.parentChecked.childChecked.postMerge.joint
      | .error e => .error e
    else if parentBound then
      match JointCommitments.runParentBound a c parent child anchor declared accounts entries with
      | .ok out => .ok out.childChecked.postMerge.joint
      | .error e => .error e
    else if blockHash then
      match JointCommitments.runBlockHash a c parent child declared accounts entries with
      | .ok out => .ok out.postMerge.joint
      | .error e => .error e
    else if postMerge then
      match JointCommitments.runPostMerge a c parent child accounts entries with
      | .ok out => .ok out.joint
      | .error e => .error (.postMerge e)
    else
      match JointCommitments.run a c parent child accounts entries with
      | .ok out => .ok out
      | .error e => .error (.postMerge (.joint e))
  match result with
  | .error e => jointFailure e
  | .ok out => return Json.mkObj [("status", .str (if withdrawalsBound then "empty-withdrawals-bound-checked" else if parentBound then "parent-bound-block-hash-checked" else if blockHash then "block-hash-checked" else if postMerge then "post-merge-constants-checked" else "joint-commitment-checked")),
      ("stateRoot", .str (hexBytes out.stateRoot)),
      ("transactionRoot", .str (hexBytes out.roots.transactions)),
      ("receiptsRoot", .str (hexBytes out.roots.receipts)),
      ("logsBloom", .str (hexBytes out.roots.logsBloom)),
      ("receipts", toJson out.execution.receipts.length)]

private def settledChecked (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance) (value : Json) :
    Except String Json := do
  let (parent, child, accounts, entries) ← parseRequest value
  let declared ← hexField value "blockHash"
  let anchor ← hexField value "expectedParentHash"
  let ws ← (← arrayField value "withdrawals" TransactionList.maxTransactions).mapM withdrawal
  match JointCommitments.runSettledWithdrawalsBound a c parent child anchor declared accounts entries ws with
  | .error e => jointFailure e
  | .ok out => return Json.mkObj [("status", .str "settled-withdrawals-bound-checked"),
      ("stateRoot", .str (hexBytes out.stateRoot)),
      ("transactionRoot", .str (hexBytes out.roots.transactions)),
      ("receiptsRoot", .str (hexBytes out.roots.receipts)),
      ("logsBloom", .str (hexBytes out.roots.logsBloom)),
      ("withdrawalsRoot", .str (hexBytes out.withdrawal)),
      ("receipts", toJson out.execution.receipts.length)]

private def preludeChecked (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance) (value : Json) :
    Except String Json := do
  let (parent, child, accounts, entries) ← parseRequest value
  let declared ← hexField value "blockHash"
  let anchor ← hexField value "expectedParentHash"
  let ws ← (← arrayField value "withdrawals" TransactionList.maxTransactions).mapM withdrawal
  match BeaconRootsPrelude.runBlock a c parent child anchor declared accounts entries ws with
  | .error e => jointFailure e
  | .ok out => return Json.mkObj [("status", .str "beacon-prelude-withdrawals-bound-checked"),
      ("stateRoot", .str (hexBytes out.stateRoot)),
      ("transactionRoot", .str (hexBytes out.roots.transactions)),
      ("receiptsRoot", .str (hexBytes out.roots.receipts)),
      ("logsBloom", .str (hexBytes out.roots.logsBloom)),
      ("withdrawalsRoot", .str (hexBytes out.withdrawal)),
      ("receipts", toJson out.execution.receipts.length)]

private def rawHeaderFailure (which reason : String) : Json :=
  Json.mkObj [("status", .str (if reason == "header-rlp-resource-limit" then
      "indeterminate" else "header-wire-refused")),
    ("header", .str which), ("reason", .str reason)]

private def rawPreludeChecked (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (value : Json) : Except String Json := do
  if (← (← value.getObjVal? "schemaVersion").getNat?) != 4 then throw "schema"
  let parent ← hexField value "parentHeaderRlp"
  let child ← hexField value "childHeaderRlp"
  let accounts ← (← arrayField value "accounts" CallTransaction.maxAccounts).mapM account
  let entries ← (← arrayField value "transactions" TransactionList.maxTransactions).mapM rawEntry
  let declared ← hexField value "blockHash"
  let anchor ← hexField value "expectedParentHash"
  let ws ← (← arrayField value "withdrawals" TransactionList.maxTransactions).mapM withdrawal
  match BeaconRootsPrelude.runRawBlock a c parent child anchor declared accounts entries ws with
  | .error (.parentWire reason) => return rawHeaderFailure "parent" reason
  | .error (.childWire reason) => return rawHeaderFailure "child" reason
  | .error (.block e) => jointFailure e
  | .ok rawOut =>
    let out := rawOut.checked
    return Json.mkObj [("status", .str "beacon-prelude-withdrawals-bound-checked"),
      ("stateRoot", .str (hexBytes out.stateRoot)),
      ("transactionRoot", .str (hexBytes out.roots.transactions)),
      ("receiptsRoot", .str (hexBytes out.roots.receipts)),
      ("logsBloom", .str (hexBytes out.roots.logsBloom)),
      ("withdrawalsRoot", .str (hexBytes out.withdrawal)),
      ("receipts", toJson out.execution.receipts.length)]

private def rawBodyChecked (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (value : Json) : Except String Json := do
  if (← (← value.getObjVal? "schemaVersion").getNat?) != 5 then throw "schema"
  let parent ← hexField value "parentHeaderRlp"
  let child ← hexField value "childHeaderRlp"
  let accounts ← (← arrayField value "accounts" CallTransaction.maxAccounts).mapM account
  let entries ← (← arrayField value "transactions" TransactionList.maxTransactions).mapM rawEntry
  let declared ← hexField value "blockHash"
  let anchor ← hexField value "expectedParentHash"
  let raw ← hexField value "withdrawalsRlp"
  match BeaconRootsPrelude.runRawBody a c parent child anchor declared raw accounts entries with
  | .error (.withdrawals reason) =>
    return Json.mkObj [("status", .str (if reason == "withdrawal-rlp-resource-limit" then
      "indeterminate" else "withdrawal-wire-refused")), ("reason", .str reason)]
  | .error (.block (.parentWire reason)) => return rawHeaderFailure "parent" reason
  | .error (.block (.childWire reason)) => return rawHeaderFailure "child" reason
  | .error (.block (.block e)) => jointFailure e
  | .ok body =>
    let out := body.block.checked
    return Json.mkObj [("status", .str "beacon-prelude-withdrawals-bound-checked"),
      ("stateRoot", .str (hexBytes out.stateRoot)),
      ("transactionRoot", .str (hexBytes out.roots.transactions)),
      ("receiptsRoot", .str (hexBytes out.roots.receipts)),
      ("logsBloom", .str (hexBytes out.roots.logsBloom)),
      ("withdrawalsRoot", .str (hexBytes out.withdrawal)),
      ("receipts", toJson out.execution.receipts.length)]

private def transactionWireFailure (reason : String) : Json :=
  Json.mkObj [("status", .str (if reason == "transaction-list-resource-limit" ||
      reason == "transaction-list-type-unavailable" || reason == "transaction-list-fuel-count" then
      "indeterminate" else "transaction-wire-refused")), ("reason", .str reason)]

private def rawTransactionsChecked (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (value : Json) : Except String Json := do
  if (← (← value.getObjVal? "schemaVersion").getNat?) != 6 then throw "schema"
  let parent ← hexField value "parentHeaderRlp"
  let child ← hexField value "childHeaderRlp"
  let accounts ← (← arrayField value "accounts" CallTransaction.maxAccounts).mapM account
  let declared ← hexField value "blockHash"
  let anchor ← hexField value "expectedParentHash"
  let withdrawals ← hexField value "withdrawalsRlp"
  let raw ← hexField value "transactionsRlp"
  let fuelValues ← (← value.getObjVal? "transactionFuels").getArr?
  if fuelValues.size > TransactionList.maxTransactions then
    return transactionWireFailure "transaction-list-resource-limit"
  let fuels ← fuelValues.toList.mapM decimalJSON
  match BeaconRootsPrelude.runRawTransactions a c parent child anchor declared withdrawals raw accounts fuels with
  | .error (.transactions reason) => return transactionWireFailure reason
  | .error (.body (.withdrawals reason)) =>
    return Json.mkObj [("status", .str (if reason == "withdrawal-rlp-resource-limit" then
      "indeterminate" else "withdrawal-wire-refused")), ("reason", .str reason)]
  | .error (.body (.block (.parentWire reason))) => return rawHeaderFailure "parent" reason
  | .error (.body (.block (.childWire reason))) => return rawHeaderFailure "child" reason
  | .error (.body (.block (.block e))) => jointFailure e
  | .ok result =>
    let out := result.body.block.checked
    return Json.mkObj [("status", .str "beacon-prelude-withdrawals-bound-checked"),
      ("stateRoot", .str (hexBytes out.stateRoot)),
      ("transactionRoot", .str (hexBytes out.roots.transactions)),
      ("receiptsRoot", .str (hexBytes out.roots.receipts)),
      ("logsBloom", .str (hexBytes out.roots.logsBloom)),
      ("withdrawalsRoot", .str (hexBytes out.withdrawal)),
      ("receipts", toJson out.execution.receipts.length)]

private def fullBlockFailure (e : BeaconRootsPrelude.RawCancunBlockError) : Except String Json := do
  match e with
  | (.wire reason) =>
    return Json.mkObj [("status", .str (if reason == "block-wire-resource-limit" then
      "indeterminate" else "block-wire-refused")), ("reason", .str reason)]
  | (.execution (.transactions reason)) => return transactionWireFailure reason
  | (.execution (.body (.withdrawals reason))) =>
    return Json.mkObj [("status", .str (if reason == "withdrawal-rlp-resource-limit" then
      "indeterminate" else "withdrawal-wire-refused")), ("reason", .str reason)]
  | (.execution (.body (.block (.parentWire reason)))) => return rawHeaderFailure "parent" reason
  | (.execution (.body (.block (.childWire reason)))) => return rawHeaderFailure "child" reason
  | (.execution (.body (.block (.block e)))) => jointFailure e

private def fullBlockChecked (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (value : Json) : Except String Json := do
  if (← (← value.getObjVal? "schemaVersion").getNat?) != 7 then throw "schema"
  let parent ← hexField value "parentHeaderRlp"
  let raw ← hexField value "blockRlp"
  let accounts ← (← arrayField value "accounts" CallTransaction.maxAccounts).mapM account
  let declared ← hexField value "blockHash"
  let anchor ← hexField value "expectedParentHash"
  let fuelValues ← (← value.getObjVal? "transactionFuels").getArr?
  if fuelValues.size > TransactionList.maxTransactions then
    return transactionWireFailure "transaction-list-resource-limit"
  let fuels ← fuelValues.toList.mapM decimalJSON
  match BeaconRootsPrelude.runCancunBlock a c parent anchor declared raw accounts fuels with
  | .error e => fullBlockFailure e
  | .ok result =>
    let out := result.executed.body.block.checked
    return Json.mkObj [("status", .str "beacon-prelude-withdrawals-bound-checked"),
      ("stateRoot", .str (hexBytes out.stateRoot)),
      ("transactionRoot", .str (hexBytes out.roots.transactions)),
      ("receiptsRoot", .str (hexBytes out.roots.receipts)),
      ("logsBloom", .str (hexBytes out.roots.logsBloom)),
      ("withdrawalsRoot", .str (hexBytes out.withdrawal)),
      ("receipts", toJson out.execution.receipts.length)]


private def replayInput (value : Json) : Except String BeaconRootsPrelude.ReplayInput := do
  let fs ← (← value.getObjVal? "transactionFuels").getArr?
  if fs.size > TransactionList.maxTransactions then throw "transaction-list-resource-limit"
  return { declared := ← hexField value "blockHash"
           raw := ← hexField value "blockRlp"
           accounts := ← (← arrayField value "accounts" CallTransaction.maxAccounts).mapM account
           fuels := ← fs.toList.mapM decimalJSON }

private def pairInputFailure (stage : String) (why : String) : Json :=
  Json.mkObj [("status", .str (stage ++ "-input-refused")),
    ("failure", Json.mkObj [("status", .str "indeterminate"), ("reason", .str why)])]

private def pairFirstInput (value : Json) :
    Except String (Array UInt8 × Array UInt8 × BeaconRootsPrelude.ReplayInput) := do
  let first ← value.getObjVal? "first"
  let parent ← hexField first "parentHeaderRlp"
  let anchor ← hexField first "expectedParentHash"
  let input ← replayInput first
  return (parent, anchor, input)

private def twoBlockChecked (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (value : Json) : Except String Json := do
  if (← (← value.getObjVal? "schemaVersion").getNat?) != 8 then throw "schema"
  match pairFirstInput value with
  | .error why => return pairInputFailure "first" why
  | .ok (parent, anchor, first) =>
    -- A later transport error cannot conceal an earlier execution refusal.
    -- Execute only the first block on this path; the normal path executes each once.
    match value.getObjVal? "second" >>= replayInput with
    | .error why =>
      match BeaconRootsPrelude.runCancunBlock a c parent anchor first.declared first.raw
          first.accounts first.fuels with
      | .error e =>
        return Json.mkObj [("status", .str "first-refused"), ("failure", ← fullBlockFailure e)]
      | .ok _ => return pairInputFailure "second" why
    | .ok second =>
      match BeaconRootsPrelude.runTwoBlocks a c parent anchor first.declared first.raw
          second.declared second.raw first.accounts second.accounts first.fuels second.fuels with
      | .error (.first e) =>
        return Json.mkObj [("status", .str "first-refused"), ("failure", ← fullBlockFailure e)]
      | .error (.second e) =>
        return Json.mkObj [("status", .str "second-refused"), ("failure", ← fullBlockFailure e)]
      | .error .continuity =>
        return Json.mkObj [("status", .str "indeterminate"), ("reason", .str "state-continuity")]
      | .ok out =>
        return Json.mkObj [("status", .str "two-block-checked"),
          ("firstStateRoot", .str (hexBytes out.first.executed.body.block.checked.stateRoot)),
          ("secondStateRoot", .str (hexBytes out.second.executed.body.block.checked.stateRoot)),
          ("firstReceipts", toJson out.first.executed.body.block.checked.execution.receipts.length),
          ("secondReceipts", toJson out.second.executed.body.block.checked.execution.receipts.length)]

/-- A row transport failure is not an Ethereum protocol rejection. -/
private def replayInputFailure (index : Nat) (why : String) : Json :=
  Json.mkObj [("status", .str "replay-input-refused"), ("index", toJson index),
    ("failure", Json.mkObj [("status", .str "indeterminate"), ("reason", .str why)])]

private def replayChecked (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (value : Json) : Except String Json := do
  if (← (← value.getObjVal? "schemaVersion").getNat?) != 9 then throw "schema"
  let rows ← (← value.getObjVal? "blocks").getArr?
  if rows.size > BeaconRootsPrelude.maxReplayBlocks then
    return Json.mkObj [("status", .str "indeterminate"), ("reason", .str "replay-resource-limit")]
  let parent ← hexField value "parentHeaderRlp"
  let anchor ← hexField value "expectedParentHash"
  -- Decode only the maximal valid prefix. An earlier execution refusal
  -- must take precedence over a later row transport failure.
  let mut inputsRev : List BeaconRootsPrelude.ReplayInput := []
  let mut inputFailure : Option (Nat × String) := none
  for row in rows do
    match replayInput row with
    | .ok input => inputsRev := input :: inputsRev
    | .error why =>
      inputFailure := some (inputsRev.length, why)
      break
  let inputs := inputsRev.reverse
  if inputs.isEmpty then
    if let some (index, why) := inputFailure then
      return replayInputFailure index why
  match BeaconRootsPrelude.runReplay a c parent anchor inputs with
  | .error .empty =>
    return Json.mkObj [("status", .str "replay-input-refused"), ("reason", .str "empty-replay")]
  | .error .resourceLimit =>
    return Json.mkObj [("status", .str "indeterminate"), ("reason", .str "replay-resource-limit")]
  | .error (.execution index e) =>
    return Json.mkObj [("status", .str "replay-refused"), ("index", toJson index),
      ("failure", ← fullBlockFailure e)]
  | .error (.continuity index) =>
    return Json.mkObj [("status", .str "indeterminate"), ("index", toJson index),
      ("reason", .str "state-continuity")]
  | .ok out =>
    if let some (index, why) := inputFailure then
      return replayInputFailure index why
    let some stateRoot := out.final.stateRoot | throw "missing replay result"
    return Json.mkObj [("status", .str "replay-checked"), ("blocks", toJson inputs.length),
      ("lastBlockHash", .str (hexBytes out.final.digest)), ("stateRoot", .str (hexBytes stateRoot))]

/-- Test-only transport extraction; no envelope-validity verdict. -/
private def rawTransactionsOnly (value : Json) : Except String Json := do
  let raw ← hexField value "transactionsRlp"
  let fuelValues ← (← value.getObjVal? "transactionFuels").getArr?
  if fuelValues.size > TransactionList.maxTransactions then
    return transactionWireFailure "transaction-list-resource-limit"
  let fuels ← fuelValues.toList.mapM decimalJSON
  match BeaconRootsPrelude.admitRawTransactions raw fuels with
  | .error reason => return transactionWireFailure reason
  | .ok result => return Json.mkObj [("status", .str "transaction-list-extracted"),
      ("rawEntries", toJson (result.entries.map (fun e => hexBytes e.raw))),
      ("fuels", toJson (result.entries.map (fun e => toString e.fuel)))]

private def rootOnly (a : Keccak.Acceptance) (value : Json) : Except String Json := do
  let rows ← value.getArr?
  if rows.size > TransactionList.maxTransactions then return failJSON .resourceLimit
  let raw ← rows.mapM fun row => do
    EVMCleanroom.CLI.parseBytecode (← row.getStr?)
  match OrderedCommitments.root a raw.toList with
  | .ok root => return Json.mkObj [("status", .str "root"), ("root", .str (hexBytes root))]
  | .error e => return failJSON e

def cliMain (args : List String) : IO UInt32 := do
  match args with
  | ["--dangerously-enable-unverified-keccak", "--dangerously-enable-unverified-secp256k1", mode, path] =>
    let file ← IO.FS.Handle.mk path .read
    let raw ← file.read (USize.ofNat (TransactionList.maxInputBytes + 1))
    if raw.size > TransactionList.maxInputBytes || !(← file.read 1).isEmpty then return 2
    let some input := String.fromUTF8? raw | return 2
    let a := Keccak.dangerouslyAcceptUnverified
    let c := SecpRecovery.dangerouslyAcceptUnverified
    let result := WitnessJSON.parse input >>= fun value =>
      if mode == "--checked" then checked a c value
      else if mode == "--joint" then jointChecked a c value
      else if mode == "--post-merge-joint" then jointChecked a c value true
      else if mode == "--block-hash-joint" then jointChecked a c value true true
      else if mode == "--parent-bound-joint" then jointChecked a c value true true true
      else if mode == "--withdrawals-bound-joint" then jointChecked a c value true true true true
      else if mode == "--settled-withdrawals-joint" then settledChecked a c value
      else if mode == "--beacon-prelude-joint" then preludeChecked a c value
      else if mode == "--raw-beacon-prelude-joint" then rawPreludeChecked a c value
      else if mode == "--raw-body-beacon-prelude-joint" then rawBodyChecked a c value
      else if mode == "--raw-transactions-beacon-prelude-joint" then rawTransactionsChecked a c value
      else if mode == "--full-cancun-block" then fullBlockChecked a c value
      else if mode == "--two-cancun-blocks" then twoBlockChecked a c value
      else if mode == "--replay-cancun-blocks" then replayChecked a c value
      else if mode == "--raw-transaction-list" then rawTransactionsOnly value
      else if mode == "--root" then rootOnly a value else .error "unknown test mode"
    match result with
    | .ok out => IO.println out.compress; return 0
    | .error why => IO.eprintln why; return 2
  | _ => return 2
end EVMCleanroom.OrderedCommitmentTestCLI

def main (args : List String) : IO UInt32 :=
  EVMCleanroom.OrderedCommitmentTestCLI.cliMain args
