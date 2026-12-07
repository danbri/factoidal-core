import L4Factoidal.HTTP.H2.HPACK

/-!
# HPACK conformance: the examples of RFC 7541 Appendix C

Each vector is the header list, the encoded octets (hex), and the dynamic table
size and entry count after the block, copied from RFC 7541 Appendix C (C.2 to
C.6). The decoder must give the header list and the table state; the encoder,
with the policy the examples use (index every field; Huffman coding off in C.3
and C.5, on in C.4 and C.6), must give the same octets.
-/

namespace L4Factoidal.HTTP.H2.HPACKTests

open HPACK

structure Vector where
  name : String
  hex : String
  fields : List (String × String)
  tableSize : Nat
  entries : Nat
  deriving Inhabited

def unhex (s : String) : ByteArray := Id.run do
  let digit (c : Char) : Nat :=
    if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  let cs := s.toList.toArray
  let mut out := ByteArray.empty
  for i in [0:cs.size / 2] do
    out := out.push (digit cs[2 * i]! * 16 + digit cs[2 * i + 1]!).toUInt8
  return out

def asField (f : String × String) : Field := (f.1.toUTF8, f.2.toUTF8)

def c2 : List Vector := [
  { name := "C.2.1.", hex := "400a637573746f6d2d6b65790d637573746f6d2d686561646572", fields := [("custom-key", "custom-header")],
    tableSize := 55, entries := 1 },
  { name := "C.2.2.", hex := "040c2f73616d706c652f70617468", fields := [(":path", "/sample/path")],
    tableSize := 0, entries := 0 },
  { name := "C.2.3.", hex := "100870617373776f726406736563726574", fields := [("password", "secret")],
    tableSize := 0, entries := 0 },
  { name := "C.2.4.", hex := "82", fields := [(":method", "GET")],
    tableSize := 0, entries := 0 }]

def c3 : List Vector := [
  { name := "C.3.1.", hex := "828684410f7777772e6578616d706c652e636f6d", fields := [(":method", "GET"), (":scheme", "http"), (":path", "/"), (":authority", "www.example.com")],
    tableSize := 57, entries := 1 },
  { name := "C.3.2.", hex := "828684be58086e6f2d6361636865", fields := [(":method", "GET"), (":scheme", "http"), (":path", "/"), (":authority", "www.example.com"), ("cache-control", "no-cache")],
    tableSize := 110, entries := 2 },
  { name := "C.3.3.", hex := "828785bf400a637573746f6d2d6b65790c637573746f6d2d76616c7565", fields := [(":method", "GET"), (":scheme", "https"), (":path", "/index.html"), (":authority", "www.example.com"), ("custom-key", "custom-value")],
    tableSize := 164, entries := 3 }]

def c4 : List Vector := [
  { name := "C.4.1.", hex := "828684418cf1e3c2e5f23a6ba0ab90f4ff", fields := [(":method", "GET"), (":scheme", "http"), (":path", "/"), (":authority", "www.example.com")],
    tableSize := 57, entries := 1 },
  { name := "C.4.2.", hex := "828684be5886a8eb10649cbf", fields := [(":method", "GET"), (":scheme", "http"), (":path", "/"), (":authority", "www.example.com"), ("cache-control", "no-cache")],
    tableSize := 110, entries := 2 },
  { name := "C.4.3.", hex := "828785bf408825a849e95ba97d7f8925a849e95bb8e8b4bf", fields := [(":method", "GET"), (":scheme", "https"), (":path", "/index.html"), (":authority", "www.example.com"), ("custom-key", "custom-value")],
    tableSize := 164, entries := 3 }]

def c5 : List Vector := [
  { name := "C.5.1.", hex := "4803333032580770726976617465611d4d6f6e2c203231204f637420323031332032303a31333a323120474d546e1768747470733a2f2f7777772e6578616d706c652e636f6d", fields := [(":status", "302"), ("cache-control", "private"), ("date", "Mon, 21 Oct 2013 20:13:21 GMT"), ("location", "https://www.example.com")],
    tableSize := 222, entries := 4 },
  { name := "C.5.2.", hex := "4803333037c1c0bf", fields := [(":status", "307"), ("cache-control", "private"), ("date", "Mon, 21 Oct 2013 20:13:21 GMT"), ("location", "https://www.example.com")],
    tableSize := 222, entries := 4 },
  { name := "C.5.3.", hex := "88c1611d4d6f6e2c203231204f637420323031332032303a31333a323220474d54c05a04677a69707738666f6f3d4153444a4b48514b425a584f5157454f50495541585157454f49553b206d61782d6167653d333630303b2076657273696f6e3d31", fields := [(":status", "200"), ("cache-control", "private"), ("date", "Mon, 21 Oct 2013 20:13:22 GMT"), ("location", "https://www.example.com"), ("content-encoding", "gzip"), ("set-cookie", "foo=ASDJKHQKBZXOQWEOPIUAXQWEOIU; max-age=3600; version=1")],
    tableSize := 215, entries := 3 }]

def c6 : List Vector := [
  { name := "C.6.1.", hex := "488264025885aec3771a4b6196d07abe941054d444a8200595040b8166e082a62d1bff6e919d29ad171863c78f0b97c8e9ae82ae43d3", fields := [(":status", "302"), ("cache-control", "private"), ("date", "Mon, 21 Oct 2013 20:13:21 GMT"), ("location", "https://www.example.com")],
    tableSize := 222, entries := 4 },
  { name := "C.6.2.", hex := "4883640effc1c0bf", fields := [(":status", "307"), ("cache-control", "private"), ("date", "Mon, 21 Oct 2013 20:13:21 GMT"), ("location", "https://www.example.com")],
    tableSize := 222, entries := 4 },
  { name := "C.6.3.", hex := "88c16196d07abe941054d444a8200595040b8166e084a62d1bffc05a839bd9ab77ad94e7821dd7f2e6c7b335dfdfcd5b3960d5af27087f3672c1ab270fb5291f9587316065c003ed4ee5b1063d5007", fields := [(":status", "200"), ("cache-control", "private"), ("date", "Mon, 21 Oct 2013 20:13:22 GMT"), ("location", "https://www.example.com"), ("content-encoding", "gzip"), ("set-cookie", "foo=ASDJKHQKBZXOQWEOPIUAXQWEOIU; max-age=3600; version=1")],
    tableSize := 215, entries := 3 }]

/-- Decode a sequence of blocks with one decoder; check fields and table state. -/
def decodeAll (d : Decoder) : List Vector → Bool
  | [] => true
  | v :: rest =>
    match d.decode (unhex v.hex) with
    | .error _ => false
    | .ok (d, fields) =>
      fields.toList.map (fun (n, x) => (n.toList, x.toList)) ==
          v.fields.map (fun f => ((asField f).1.toList, (asField f).2.toList)) &&
        d.table.size == v.tableSize && d.table.entries.size == v.entries &&
        decodeAll d rest

/-- Encode a sequence of header lists with one encoder; check the octets. -/
def encodeAll (e : Encoder) : List Vector → Bool
  | [] => true
  | v :: rest =>
    let (e, bytes) := e.encode (v.fields.map asField).toArray
    bytes.toList == (unhex v.hex).toList && encodeAll e rest

def small : Table := { maxSize := 256, limit := 256 }

-- C.2: each example starts with an empty table.
#guard c2.all fun v => decodeAll {} [v]
#guard encodeAll { huffman := .never } [c2[0]!]
#guard encodeAll { huffman := .never } [c2[3]!]
-- C.3 and C.4: requests on one connection, table size 4096.
#guard decodeAll {} c3
#guard decodeAll {} c4
#guard encodeAll { huffman := .never } c3
#guard encodeAll { huffman := .always } c4
-- C.5 and C.6: responses with a table of 256 octets (evictions in the third block).
#guard decodeAll { table := small } c5
#guard decodeAll { table := small } c6
#guard encodeAll { table := small, huffman := .never } c5
#guard encodeAll { table := small, huffman := .always } c6
-- The table after C.5.3 holds the three newest entries, newest first.
#guard match ({ table := small } : Decoder).decode (unhex c5[0]!.hex) with
  | .ok (d, _) => match d.decode (unhex c5[1]!.hex) with
    | .ok (d, _) => match d.decode (unhex c5[2]!.hex) with
      | .ok (d, _) => d.table.view.map (·.1) == ["set-cookie", "content-encoding", "date"]
      | .error _ => false
    | .error _ => false
  | .error _ => false

-- Decoder refusals: index 0, an index past the table, a size update above the
-- limit, a size update after a field, a truncated string, a too-large list.
#guard (({} : Decoder).decode (ByteArray.mk #[0x80])).toBool == false
#guard (({} : Decoder).decode (ByteArray.mk #[0xbe])).toBool == false
#guard (({} : Decoder).decode (encodeInt 5 0x20 4097)).toBool == false
#guard (({} : Decoder).decode (encodeInt 5 0x20 100)).toBool == true
#guard (({} : Decoder).decode (ByteArray.mk #[0x82, 0x20])).toBool == false
#guard (({} : Decoder).decode (ByteArray.mk #[0x04, 0x05, 0x61])).toBool == false
#guard (({ maxListSize := 40 } : Decoder).decode (ByteArray.mk #[0x82, 0x86])).toBool == false
-- A size update to 0 empties the table.
#guard match ({} : Decoder).decode (unhex c3[0]!.hex) with
  | .ok (d, _) => match d.decode (ByteArray.mk #[0x20]) with
    | .ok (d, _) => d.table.entries.size == 0 && d.table.size == 0
    | .error _ => false
  | .error _ => false
-- Credentials are never indexed (§7.1.3) and not added to the table.
#guard
  let (e, bytes) := ({} : Encoder).encode #[asField ("authorization", "secret")]
  bytes[0]! == 0x1f && bytes[1]! == 8 && e.table.entries.size == 0
-- Encoder and decoder agree on a long list with evictions (table of 256 octets).
#guard
  let fields := (List.range 40).toArray.map fun i =>
    asField (s!"x-name-{i % 7}", s!"value number {i}")
  let (_, bytes) := ({ table := small } : Encoder).encode fields
  match ({ table := small } : Decoder).decode bytes with
  | .ok (_, out) => out.toList.map (fun (n, v) => (n.toList, v.toList)) ==
      fields.toList.map (fun (n, v) => (n.toList, v.toList))
  | .error _ => false

end L4Factoidal.HTTP.H2.HPACKTests
