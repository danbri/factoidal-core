import WebHostContract

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw <| IO.userError "usage: check.lean TRACE.json"
  let trace ← IO.FS.readFile path
  let .ok request := L4Factoidal.JSON.parseJson trace
    | throw <| IO.userError "cannot parse the native fixture trace"
  let reply := WebHostContract.answer request
  IO.println reply
  let .ok receipt := L4Factoidal.JSON.parseJson reply
    | throw <| IO.userError "cannot read the host contract receipt"
  pure (if receipt.field? "ok" == some (.bool true) then 0 else 1)
