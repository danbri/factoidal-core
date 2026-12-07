import L4Factoidal.HTTP.H2.Huffman

/-!
# HPACK: header compression for HTTP/2 (RFC 7541)

* §5.1 integer representation with an N-bit prefix;
* §5.2 string literals, plain or Huffman-coded;
* §2.3 the static table (Appendix A) and the dynamic table, with eviction
  (§4) and dynamic table size updates (§6.3);
* §6 the five field representations, for the decoder and the encoder.

Header fields are octet strings (`ByteArray`); the HTTP/2 client converts them
to `Std.Http` names and values. Every pass over a header block is a loop or a
tail call that consumes at least one octet: no stack frame per octet.
-/

namespace L4Factoidal.HTTP.H2.HPACK

/-- A header field as two octet strings. -/
abbrev Field := ByteArray × ByteArray

/-! ## Integers (§5.1) -/

/-- Largest integer the decoder accepts. Larger values are a decoding error:
no length, index or table size in this client needs more. -/
def maxInteger : Nat := 2 ^ 32 - 1

/-- Continuation octets of §5.1: 7 bits each, least significant group first,
the top bit set on every octet but the last. -/
def tailOctets : Nat → Nat → List UInt8
  | 0, _ => []
  | fuel + 1, rest =>
    if rest < 128 then [rest.toUInt8]
    else (rest % 128 + 128).toUInt8 :: tailOctets fuel (rest / 128)

/-- The octets of `value` with an `n`-bit prefix (1 ≤ n ≤ 8); `high` holds the
bits of the first octet above the prefix. Five continuation octets cover every
value up to `maxInteger`, the largest value the decoder accepts. -/
def intOctets (n : Nat) (high : UInt8) (value : Nat) : List UInt8 :=
  let limit := 2 ^ n - 1
  if value < limit then [high ||| value.toUInt8]
  else (high ||| limit.toUInt8) :: tailOctets 5 (value - limit)

def appendInt (out : ByteArray) (n : Nat) (high : UInt8) (value : Nat) : ByteArray :=
  out ++ (intOctets n high value).toByteArray

def encodeInt (n : Nat) (high : UInt8) (value : Nat) : ByteArray :=
  appendInt ByteArray.empty n high value

def decodeTail (buf : ByteArray) : Nat → Nat → Nat → Nat → Except String (Nat × Nat)
  | 0, _, _, _ => .error "HPACK integer is too long"
  | fuel + 1, pos, shift, value =>
    if h : pos < buf.size then
      let byte := buf[pos]
      let value := value + (byte &&& 127).toNat * 2 ^ shift
      if value > maxInteger then .error "HPACK integer exceeds the limit"
      else if byte < 128 then .ok (value, pos + 1)
      else decodeTail buf fuel (pos + 1) (shift + 7) value
    else .error "HPACK integer is truncated"

/-- Decode an integer with an `n`-bit prefix that starts at `pos`; gives the
value and the position after it. At most 5 continuation octets are read. -/
def decodeInt (buf : ByteArray) (pos n : Nat) : Except String (Nat × Nat) :=
  if h : pos < buf.size then
    let limit := 2 ^ n - 1
    let first := (buf[pos] &&& limit.toUInt8).toNat
    if first < limit then .ok (first, pos + 1)
    else decodeTail buf 5 (pos + 1) 0 limit
  else .error "HPACK integer is truncated"

-- RFC 7541 C.1.1 to C.1.3.
#guard (encodeInt 5 0 10).toList == [10]
#guard (encodeInt 5 0 1337).toList == [31, 154, 10]
#guard (encodeInt 8 0 42).toList == [42]
#guard (decodeInt (ByteArray.mk #[31, 154, 10]) 0 5).toOption == some (1337, 3)
-- Round trip for every prefix size over a range of values, and at the limit.
#guard (List.range 8).all fun k => (List.range 3000 ++ [maxInteger]).all fun v =>
  (decodeInt (encodeInt (k + 1) 0 v) 0 (k + 1)).toOption == some (v, (encodeInt (k + 1) 0 v).size)
#guard (decodeInt (encodeInt 5 0 (maxInteger + 1)) 0 5).toOption == none
-- The prefix ignores the high bits of the first octet.
#guard (decodeInt (encodeInt 6 0x40 61) 0 6).toOption == some (61, 1)
#guard (decodeInt (encodeInt 6 0x40 70) 0 6).toOption == some (70, 2)

/-! ## String literals (§5.2) -/

inductive HuffmanMode where
  | never
  | always
  /-- Huffman coding only when it is shorter. -/
  | shortest
  deriving BEq, Repr

def appendString (out : ByteArray) (mode : HuffmanMode) (s : ByteArray) : ByteArray :=
  let huffLen := Huffman.encodedLength s
  let useHuffman := match mode with
    | .never => false
    | .always => true
    | .shortest => huffLen < s.size
  if useHuffman then appendInt out 7 0x80 huffLen ++ Huffman.encode s
  else appendInt out 7 0 s.size ++ s

def decodeString (buf : ByteArray) (pos : Nat) : Except String (ByteArray × Nat) := do
  if pos ≥ buf.size then throw "HPACK string is truncated"
  let huffman := buf[pos]! &&& 0x80 != 0
  let (len, start) ← decodeInt buf pos 7
  if start + len > buf.size then throw "HPACK string is truncated"
  let raw := buf.extract start (start + len)
  let value ← if huffman then Huffman.decode raw else pure raw
  return (value, start + len)

/-! ## Tables (§2.3, Appendix A, §4) -/

/-- RFC 7541 Appendix A. Index 1 is the first entry. -/
def staticTableText : Array (String × String) := #[
  (":authority", ""), (":method", "GET"), (":method", "POST"), (":path", "/"),
  (":path", "/index.html"), (":scheme", "http"), (":scheme", "https"), (":status", "200"),
  (":status", "204"), (":status", "206"), (":status", "304"), (":status", "400"),
  (":status", "404"), (":status", "500"), ("accept-charset", ""),
  ("accept-encoding", "gzip, deflate"), ("accept-language", ""), ("accept-ranges", ""),
  ("accept", ""), ("access-control-allow-origin", ""), ("age", ""), ("allow", ""),
  ("authorization", ""), ("cache-control", ""), ("content-disposition", ""),
  ("content-encoding", ""), ("content-language", ""), ("content-length", ""),
  ("content-location", ""), ("content-range", ""), ("content-type", ""), ("cookie", ""),
  ("date", ""), ("etag", ""), ("expect", ""), ("expires", ""), ("from", ""), ("host", ""),
  ("if-match", ""), ("if-modified-since", ""), ("if-none-match", ""), ("if-range", ""),
  ("if-unmodified-since", ""), ("last-modified", ""), ("link", ""), ("location", ""),
  ("max-forwards", ""), ("proxy-authenticate", ""), ("proxy-authorization", ""),
  ("range", ""), ("referer", ""), ("refresh", ""), ("retry-after", ""), ("server", ""),
  ("set-cookie", ""), ("strict-transport-security", ""), ("transfer-encoding", ""),
  ("user-agent", ""), ("vary", ""), ("via", ""), ("www-authenticate", "")]

def staticTable : Array Field :=
  staticTableText.map fun (n, v) => (n.toUTF8, v.toUTF8)

#guard staticTable.size == 61

/-- §4.1: the size of an entry is the octet length of its name and value plus 32. -/
def entrySize (field : Field) : Nat := field.1.size + field.2.size + 32

/-- The dynamic table. `entries` holds the oldest entry first; dynamic index 1
(table index 62) is the newest entry. -/
structure Table where
  entries : Array Field := #[]
  size : Nat := 0
  /-- Current maximum size (the last size update, or the initial value). -/
  maxSize : Nat := 4096
  /-- The protocol limit: SETTINGS_HEADER_TABLE_SIZE of the decoding side. -/
  limit : Nat := 4096

/-- The eviction loop of §4.4: the number of oldest entries to drop and the
size that remains. If every entry is dropped the size is 0. -/
def evictLoop (entries : Array Field) (target : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, i, _ => (i, 0)
  | fuel + 1, i, size =>
    if size ≤ target then (i, size)
    else if h : i < entries.size then evictLoop entries target fuel (i + 1) (size - entrySize entries[i])
    else (i, 0)

/-- Evict the oldest entries until the size is at most `target` (§4.4). -/
def Table.evictTo (t : Table) (target : Nat) : Table :=
  let (drop, size) := evictLoop t.entries target (t.entries.size + 1) 0 t.size
  { t with entries := t.entries.extract drop t.entries.size, size }

/-- §4.4: an entry larger than the maximum empties the table and is not added. -/
def Table.add (t : Table) (field : Field) : Table :=
  let es := entrySize field
  if es > t.maxSize then { t with entries := #[], size := 0 }
  else
    let t := t.evictTo (t.maxSize - es)
    { t with entries := t.entries.push field, size := t.size + es }

def Table.setMaxSize (t : Table) (maxSize : Nat) : Table :=
  { t.evictTo maxSize with maxSize }

/-- Look up a table index (§2.3.3): 1 to 61 static, then dynamic. -/
def Table.get? (t : Table) (index : Nat) : Option Field :=
  if index == 0 then none
  else if index ≤ staticTable.size then staticTable[index - 1]?
  else
    let k := index - staticTable.size - 1
    if k < t.entries.size then t.entries[t.entries.size - 1 - k]? else none

/-- The table index of a full match, and of a name match, if any. -/
def Table.find (t : Table) (field : Field) : Option Nat × Option Nat := Id.run do
  let mut nameIndex : Option Nat := none
  let mut i := 1
  for entry in staticTable do
    if entry.1 == field.1 then
      if entry.2 == field.2 then return (some i, some i)
      if nameIndex.isNone then nameIndex := some i
    i := i + 1
  let n := t.entries.size
  for k in [0:n] do
    let entry := t.entries[n - 1 - k]!
    if entry.1 == field.1 then
      let index := staticTable.size + 1 + k
      if entry.2 == field.2 then return (some index, nameIndex.orElse fun _ => some index)
      if nameIndex.isNone then nameIndex := some index
  return (none, nameIndex)

/-- The dynamic table as (name, value) text, newest first (for tests). -/
def Table.view (t : Table) : List (String × String) :=
  t.entries.toList.reverse.map fun (n, v) =>
    (String.fromUTF8? n |>.getD "?", String.fromUTF8? v |>.getD "?")

/-! ## Decoder (§3, §6) -/

structure Decoder where
  table : Table := {}
  /-- Limit on the decoded header list size (the sum of `entrySize`), as
  SETTINGS_MAX_HEADER_LIST_SIZE advertises. -/
  maxListSize : Nat := 256 * 1024

def literal (table : Table) (block : ByteArray) (pos n : Nat) :
    Except String (Field × Nat) := do
  let (index, pos) ← decodeInt block pos n
  if index == 0 then
    let (name, pos) ← decodeString block pos
    let (value, pos) ← decodeString block pos
    return ((name, value), pos)
  else
    let some (name, _) := table.get? index | throw s!"HPACK index {index} is not in the table"
    let (value, pos) ← decodeString block pos
    return ((name, value), pos)

/-- One pass over a header block. Each step consumes at least one octet, so
`fuel = block.size + 1` is enough; the recursion is a tail call. -/
def decodeLoop (block : ByteArray) (maxList : Nat) :
    Nat → Nat → Table → Array Field → Nat → Bool → Except String (Table × Array Field)
  | 0, _, _, _, _, _ => .error "HPACK decoder step limit"
  | fuel + 1, pos, table, out, listSize, started =>
    if pos ≥ block.size then .ok (table, out) else
    let byte := block[pos]!
    let emit (field : Field) (table : Table) (next : Nat) : Except String (Table × Array Field) :=
      let listSize := listSize + entrySize field
      if listSize > maxList then .error "header list exceeds the limit"
      else decodeLoop block maxList fuel next table (out.push field) listSize true
    if byte &&& 0x80 != 0 then
      -- §6.1 indexed field.
      match decodeInt block pos 7 with
      | .error e => .error e
      | .ok (index, next) =>
        match table.get? index with
        | none => .error s!"HPACK index {index} is not in the table"
        | some field => emit field table next
    else if byte &&& 0xc0 == 0x40 then
      -- §6.2.1 literal with incremental indexing.
      match literal table block pos 6 with
      | .error e => .error e
      | .ok (field, next) => emit field (table.add field) next
    else if byte &&& 0xe0 == 0x20 then
      -- §6.3 dynamic table size update: only at the start of a block (§4.2).
      if started then .error "HPACK table size update after a field" else
      match decodeInt block pos 5 with
      | .error e => .error e
      | .ok (size, next) =>
        if size > table.limit then .error "HPACK table size update exceeds the limit"
        else decodeLoop block maxList fuel next (table.setMaxSize size) out listSize false
    else
      -- §6.2.2 without indexing (0000) and §6.2.3 never indexed (0001).
      match literal table block pos 4 with
      | .error e => .error e
      | .ok (field, next) => emit field table next

/-- Decode one complete header block (§3.2). A decoding error is a connection
error of type COMPRESSION_ERROR in HTTP/2 (RFC 9113 §4.3). -/
def Decoder.decode (d : Decoder) (block : ByteArray) : Except String (Decoder × Array Field) :=
  match decodeLoop block d.maxListSize (block.size + 1) 0 d.table #[] 0 false with
  | .ok (table, fields) => .ok ({ d with table }, fields)
  | .error e => .error e

/-! ## Encoder (§6) -/

structure Encoder where
  table : Table := {}
  huffman : HuffmanMode := .shortest
  /-- Add literal fields to the dynamic table (§6.2.1). -/
  indexing : Bool := true
  /-- A size update to emit at the start of the next block (§4.2). -/
  pendingSize : Option Nat := none

/-- Request fields that are never put in a table (§7.1.3): credentials.
(`set-cookie` is a response field; the client does not send it.) -/
def sensitive (name : ByteArray) : Bool :=
  name == "authorization".toUTF8 || name == "proxy-authorization".toUTF8 ||
    name == "cookie".toUTF8

/-- Apply the peer's SETTINGS_HEADER_TABLE_SIZE (or any smaller size). -/
def Encoder.setMaxSize (e : Encoder) (size : Nat) : Encoder :=
  { e with table := { e.table.setMaxSize size with limit := size }, pendingSize := some size }

def Encoder.encode (e : Encoder) (fields : Array Field) : Encoder × ByteArray := Id.run do
  let mut out := ByteArray.empty
  if let some size := e.pendingSize then out := appendInt out 5 0x20 size
  let mut table := e.table
  for field in fields do
    let (full, name) := table.find field
    if let some index := full then
      out := appendInt out 7 0x80 index
    else if sensitive field.1 then
      out := appendInt out 4 0x10 (name.getD 0)
      if name.isNone then out := appendString out e.huffman field.1
      out := appendString out e.huffman field.2
    else if e.indexing then
      out := appendInt out 6 0x40 (name.getD 0)
      if name.isNone then out := appendString out e.huffman field.1
      out := appendString out e.huffman field.2
      table := table.add field
    else
      out := appendInt out 4 0x00 (name.getD 0)
      if name.isNone then out := appendString out e.huffman field.1
      out := appendString out e.huffman field.2
  return ({ e with table, pendingSize := none }, out)

end L4Factoidal.HTTP.H2.HPACK
