import EVMCleanroom.JointCommitments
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
  | .error .withdrawalShape =>
    return Json.mkObj [("status", .str "withdrawal-refused"), ("reason", .str "withdrawalShape")]
  | .error (.withdrawalRoot _) =>
    return Json.mkObj [("status", .str "indeterminate"), ("reason", .str "withdrawalRootUnavailable")]
  | .error .withdrawalRootMismatch =>
    return Json.mkObj [("status", .str "withdrawal-refused"), ("reason", .str "withdrawalRootMismatch")]
  | .error .withdrawalStateUnavailable =>
    return Json.mkObj [("status", .str "indeterminate"), ("reason", .str "withdrawalStateUnavailable")]
  | .error .parentHashWidth =>
    return Json.mkObj [("status", .str "parent-anchor-refused"), ("reason", .str "parentHashWidth")]
  | .error .parentHashMismatch =>
    return Json.mkObj [("status", .str "parent-anchor-refused"), ("reason", .str "parentHashMismatch")]
  | .error (.parentHeader _) =>
    return Json.mkObj [("status", .str "parent-anchor-refused"), ("reason", .str "parentHeader")]
  | .error .hashWidth =>
    return Json.mkObj [("status", .str "block-hash-refused"), ("reason", .str "hashWidth")]
  | .error .hashMismatch =>
    return Json.mkObj [("status", .str "block-hash-refused"), ("reason", .str "hashMismatch")]
  | .error (.header _) =>
    return Json.mkObj [("status", .str "header-encoding-refused")]
  | .error (.postMerge .parentConstants) =>
    return Json.mkObj [("status", .str "header-constant-refused"), ("reason", .str "parentConstants")]
  | .error (.postMerge .childConstants) =>
    return Json.mkObj [("status", .str "header-constant-refused"), ("reason", .str "childConstants")]
  | .error (.postMerge (.joint (.prior (.rejected index why)))) =>
    return Json.mkObj [("status", .str "rejected"), ("index", (index.map toJson).getD .null),
      ("reason", .str why)]
  | .error (.postMerge (.joint (.prior (.indeterminate index why)))) =>
    let fields := match why with
      | .frame error => transactionErrorFields error
      | .invalidWitness => [("reason", Json.str "invalidWitness")]
      | .unsupported message => [("reason", Json.str message)]
    return Json.mkObj ([("status", .str "indeterminate"), ("index", (index.map toJson).getD .null)] ++ fields)
  | .error (.postMerge (.joint (.prior (.accepted _)))) => throw "unexpected accepted prior refusal"
  | .error (.postMerge (.joint (.projection e))) =>
    return Json.mkObj [("status", .str "projectionRefused"), ("reason", .str (projectionLabel e))]
  | .error (.postMerge (.joint (.ordered e))) => return failJSON e
  | .error (.postMerge (.joint .stateRootMismatch)) =>
    return Json.mkObj [("status", .str "commitment-refused"), ("reason", .str "stateRootMismatch")]
  | .ok out => return Json.mkObj [("status", .str (if withdrawalsBound then "empty-withdrawals-bound-checked" else if parentBound then "parent-bound-block-hash-checked" else if blockHash then "block-hash-checked" else if postMerge then "post-merge-constants-checked" else "joint-commitment-checked")),
      ("stateRoot", .str (hexBytes out.stateRoot)),
      ("transactionRoot", .str (hexBytes out.roots.transactions)),
      ("receiptsRoot", .str (hexBytes out.roots.receipts)),
      ("logsBloom", .str (hexBytes out.roots.logsBloom)),
      ("receipts", toJson out.execution.receipts.length)]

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
      else if mode == "--root" then rootOnly a value else .error "unknown test mode"
    match result with
    | .ok out => IO.println out.compress; return 0
    | .error why => IO.eprintln why; return 2
  | _ => return 2
end EVMCleanroom.OrderedCommitmentTestCLI

def main (args : List String) : IO UInt32 :=
  EVMCleanroom.OrderedCommitmentTestCLI.cliMain args
