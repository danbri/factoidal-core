import EVMCleanroom.SparseSequence
import EVMCleanroom.CLIEncoding

namespace EVMCleanroom.SparseSequenceProbe
open CLI (parseBytecode hexBytes)

def parseWrites (args : List String) (acc : List SparseSequence.Write) :
    Except String (List SparseSequence.Write) :=
  match args with
  | [] => .ok acc.reverse
  | k :: old :: value :: rest => do
    let key ← parseBytecode k
    let old ← parseBytecode old
    let value ← parseBytecode value
    parseWrites rest ({ key, old, value } :: acc)
  | _ => .error "write-arity"

def parse (root count : String) (args : List String) :
    Except String (Array UInt8 × Array (Array UInt8) × List SparseSequence.Write) := do
  let n ← match count.toNat? with
    | some n => .ok n
    | none => .error "node-count"
  if n > args.length then throw "node-count"
  let r ← parseBytecode root
  let bag ← (args.take n).mapM parseBytecode
  let writes ← parseWrites (args.drop n) []
  return (r,bag.toArray,writes)

def label : SparseReplace.Error → String
  | .witness why => "witness:" ++ why
  | .unsupported why => "unsupported:" ++ why
  | .resourceLimit => "resourceLimit"
  | .internal why => "internal:" ++ why

def run (args : List String) : IO UInt32 := do
  match args with
  | "--dangerously-enable-unverified-keccak" :: root :: count :: rest =>
    if rest.length > MPTPathStore.maxStoreNodes + 3 * (SparseSequence.maxWrites + 1) ||
        rest.any (fun s => s.length > 2 * (MPT.maxNodeBytes + 1)) then
      IO.println "resourceLimit"
      return 0
    match parse root count rest with
    | .error why => IO.println ("inputError:" ++ why); return 2
    | .ok (r,bag,writes) =>
      match SparseSequence.run Keccak.dangerouslyAcceptUnverified r bag writes with
      | .error why => IO.println (label why); return 0
      | .ok out =>
        IO.println ("root:" ++ hexBytes out.current.root)
        for x in out.roots do IO.println (hexBytes x)
        return 0
  | _ => IO.println "inputError:explicit-experimental-opt-in-required"; return 2

end EVMCleanroom.SparseSequenceProbe

def main (args : List String) : IO UInt32 := EVMCleanroom.SparseSequenceProbe.run args
