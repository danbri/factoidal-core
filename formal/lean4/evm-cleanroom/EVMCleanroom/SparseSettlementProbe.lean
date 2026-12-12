import EVMCleanroom.SparseSettlement
import EVMCleanroom.TransactionCodec
import EVMCleanroom.WitnessJSON

namespace EVMCleanroom.SparseSettlementProbe
open Lean (Json toJson)
open EVMCleanroom.TransactionCodec
open EVMCleanroom.CLI (hexBytes)

private def fieldsOnly (value : Json) (allowed : List String) : Except String Unit := do
  let object ← value.getObj?
  for (name, _) in object.toList do
    if !allowed.contains name then throw ("unexpected field: " ++ name)

private def readBoundedInput (path : String) : IO (Except String String) := do
  try
    let file ← IO.FS.Handle.mk path .read
    let bytes ← file.read (USize.ofNat (TransactionList.maxInputBytes + 1))
    if bytes.size > TransactionList.maxInputBytes || !(← file.read 1).isEmpty then
      pure (.error "transaction-list input exceeds the byte limit")
    else
      match String.fromUTF8? bytes with
      | some text => pure (.ok text)
      | none => pure (.error "transaction-list input must be UTF-8")
  catch error => pure (.error error.toString)

private def parseProof (value : Json) : Except String (Array (Array UInt8)) := do
  let nodes ← value.getArr?
  if nodes.size > WitnessAdmission.maxWitnessNodes then throw "too many proof nodes"
  nodes.mapM fun node => do
    EVMCleanroom.CLI.parseBytecode (← node.getStr?)

private def parseStorageInput (value : Json) : Except String WitnessAdmission.StorageInput := do
  fieldsOnly value ["key", "proof"]
  return {
    key := ← decimalField value "key"
    proof := ← parseProof (← value.getObjVal? "proof") }

private def parseAccountInput (value : Json) : Except String WitnessAdmission.AccountInput := do
  fieldsOnly value ["address", "codeHex", "accountProof", "storage"]
  return {
    address := ← decimalField value "address"
    code := ← hexField value "codeHex"
    accountProof := ← parseProof (← value.getObjVal? "accountProof")
    storage := ← (← arrayField value "storage" CallTransaction.maxKeysPerAccount).mapM parseStorageInput }


private def parseRaw (value : Json) : Except String SignedTransaction.RawEntry := do
  fieldsOnly value ["rawHex", "fuel"]
  return { raw := ← hexField value "rawHex", fuel := ← decimalField value "fuel" }

private def parseInput (value : Json) :
    Except String (HeaderRLP.Fields × HeaderRLP.Fields × List WitnessAdmission.AccountInput × List SignedTransaction.RawEntry) := do
  fieldsOnly value ["schemaVersion", "parentHeader", "childHeader", "accounts", "transactions"]
  if (← (← value.getObjVal? "schemaVersion").getNat?) != 3 then
    throw "expected raw signed list schema version 3"
  return (← parseHeader (← value.getObjVal? "parentHeader"),
    ← parseHeader (← value.getObjVal? "childHeader"),
    ← (← arrayField value "accounts" CallTransaction.maxAccounts).mapM parseAccountInput,
    ← (← arrayField value "transactions" TransactionList.maxTransactions).mapM parseRaw)


private def label : SparseReplace.Error → String
  | .witness why => "witness:" ++ why
  | .unsupported why => "unsupported:" ++ why
  | .internal why => "internal:" ++ why
  | .resourceLimit => "resourceLimit"

private def report (status : String) (fields : List (String × Json)) : Json :=
  Json.mkObj (("status", .str status) :: fields)

def cliMain (args : List String) : IO UInt32 := do
  match args with
  | ["--dangerously-enable-unverified-keccak", "--dangerously-enable-unverified-secp256k1", "--project-signed-list", path] =>
    let a := Keccak.dangerouslyAcceptUnverified
    let c := SecpRecovery.dangerouslyAcceptUnverified
    let input ← readBoundedInput path
    match input >>= WitnessJSON.parse >>= parseInput with
    | .error why =>
      IO.println (report "inputError" [("reason", .str why)]).compress
      return 2
    | .ok (parent, child, accounts, entries) =>
      let result := match SparseSettlement.run a c parent child accounts entries with
        | .projected out => report "projected" [("root", .str (hexBytes out.root))]
        | .projectionRefused why => report "projectionRefused" [("reason", .str (label why))]
        | .rejected index why => report "rejected" [("index", (index.map toJson).getD .null), ("reason", .str why)]
        | .indeterminate index reason =>
          let fields := match reason with
          | .frame error => transactionErrorFields error
          | .invalidWitness => [("reason", .str "invalidWitness")]
          | .unsupported why => [("reason", .str why)]
          report "indeterminate" (("index", (index.map toJson).getD .null) :: fields)
      IO.println result.compress
      return 0
  | _ =>
    IO.println (report "inputError" [("reason", .str "both experimental crypto flags required")]).compress
    return 2

end EVMCleanroom.SparseSettlementProbe

def main (args : List String) : IO UInt32 :=
  EVMCleanroom.SparseSettlementProbe.cliMain args
