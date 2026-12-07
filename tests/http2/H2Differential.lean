-- Driver for tests/http2/run-differential.sh: prints the client opening, or runs the client on server reads (one hex line per read).
import L4Factoidal.HTTP.H2.Client
open Std.Http L4Factoidal.HTTP.H2 L4Factoidal.HTTP.H2.Client
def hex (b : ByteArray) : String := String.join (b.toList.map fun x =>
  let s := String.ofList (Nat.toDigits 16 x.toNat); if s.length == 1 then "0" ++ s else s)
def unhex (s : String) : ByteArray := Id.run do
  let d (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
  let cs := s.trimAscii.toString.toList.toArray
  let mut out := ByteArray.empty
  for i in [0:cs.size / 2] do out := out.push (d cs[2*i]! * 16 + d cs[2*i+1]!).toUInt8
  return out
def req : Request.Head :=
  { method := .post, version := .v11, uri := RequestTarget.parse! "/upload?x=1"
    headers := (({} : Headers).insert! "Host" "example.org").insert! "Accept" "*/*" }
def body : ByteArray := ByteArray.mk (Array.replicate 70000 0x42)
def main (args : List String) : IO Unit := do
  match start "https" req body with
  | .error e => IO.println s!"start error {reprStr e}"
  | .ok (c, out) =>
    if args.isEmpty then IO.println (hex out) else
    let mut c := c
    let mut sent := ByteArray.empty
    for line in (← IO.FS.lines args[0]!) do
      match receive c (unhex line) with
      | .needBytes c' o => c := c'; sent := sent ++ o
      | .complete r o => IO.println s!"complete {r.head.status.toCode} {r.body.size} {r.head.headers.toArray.map (fun (n,v) => (n.value, toString v))}"; IO.println (hex (sent ++ o)); return
      | .failed e o => IO.println s!"failed {reprStr e}"; IO.println (hex (sent ++ o)); return
    IO.println "needBytes"; IO.println (hex sent)
