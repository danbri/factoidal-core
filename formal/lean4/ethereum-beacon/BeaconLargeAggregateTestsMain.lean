import Beacon.Helpers

open EthereumConsensus.BLS

#print axioms aggregateBeaconPublicKeys_eq_small
#print axioms aggregateBeaconPublicKeys_over_limit
#print axioms aggregateBeaconPublicKeys_bad_first_large

-- Native test transport: fixed-width compressed public keys from a file.
def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let raw ← IO.FS.readBinFile path
    if raw.size % 48 != 0 then return 2
    let keys := (List.range (raw.size / 48)).map fun i => raw.extract (48*i) (48*(i+1))
    match Beacon.aggregateKeys 4 keys with
    | none => IO.println "none"
    | some key => IO.println (toString (key.data.foldl (fun a b => a * 256 + b.toNat) (0 : Nat)))
    return 0
  | [path, "verify"] =>
    let raw ← IO.FS.readBinFile path
    if raw.size < 128 || (raw.size - 128) % 48 != 0 then return 2
    let root := raw.extract 0 32
    let signature := raw.extract 32 128
    let keys := (List.range ((raw.size - 128) / 48)).toArray.map fun i =>
      raw.extract (128 + 48*i) (128 + 48*(i+1))
    let ctx : Beacon.Ctx := { p := Beacon.mainnet, verifyBls := true, blsOff := false }
    IO.println (if Beacon.blsFastAggregateVerify ctx keys root signature then "true" else "false")
    return 0
  | _ => return 2
