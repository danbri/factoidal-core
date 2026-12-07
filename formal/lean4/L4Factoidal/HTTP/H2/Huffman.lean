import L4Factoidal.HTTP.H2.HuffmanTable

/-!
# HPACK Huffman coding (RFC 7541 §5.2, Appendix B)

Encode and decode octet strings with the static Huffman code. The decoder walks
a binary tree that is built once from `HuffmanTable`. Both directions are loops
over the input octets: no stack frame per octet.

Decoder rules of RFC 7541 §5.2: a padding longer than 7 bits, a padding that is
not the most significant bits of EOS (all ones), and a decoded EOS symbol are
decoding errors.
-/

namespace L4Factoidal.HTTP.H2.Huffman

open HuffmanTable

/-- Decoding tree as a flat array: slot `2 * node + bit` holds 0 (absent),
a node index in `1 ..< 0x8000`, or `0x8000 + symbol` for a leaf. Node 0 is the root. -/
private def insertCode (tree : Array UInt16) (sym : Nat) : Array UInt16 := Id.run do
  let code := codes[sym]!.toNat
  let len := lengths[sym]!.toNat
  let mut t := tree
  let mut node := 0
  for k in [0:len] do
    let bit := (code >>> (len - 1 - k)) % 2
    let slot := 2 * node + bit
    if k + 1 == len then
      t := t.set! slot (0x8000 + sym).toUInt16
    else
      let child := t[slot]!
      if child != 0 && child < 0x8000 then
        node := child.toNat
      else
        let fresh := t.size / 2
        t := (t.set! slot fresh.toUInt16).push 0 |>.push 0
        node := fresh
  return t

/-- The decoding tree (256 internal nodes for 257 leaves). -/
def tree : Array UInt16 :=
  (List.range 257).foldl insertCode #[0, 0]

-- A complete prefix code over 257 symbols has 256 internal nodes.
#guard tree.size == 2 * 256
-- No slot is empty: the code is complete, so every bit path ends in a leaf.
#guard tree.all (· != 0)

/-- Number of octets that `encode` produces for `input`. -/
def encodedLength (input : ByteArray) : Nat := Id.run do
  let mut bits := 0
  for byte in input do
    bits := bits + lengths[byte.toNat]!.toNat
  return (bits + 7) / 8

/-- Huffman-encode an octet string; the last octet is padded with the high bits of EOS. -/
def encode (input : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (encodedLength input)
  let mut acc : UInt64 := 0
  let mut nbits : Nat := 0
  for byte in input do
    let len := lengths[byte.toNat]!.toNat
    acc := (acc <<< len.toUInt64) ||| codes[byte.toNat]!.toUInt64
    nbits := nbits + len
    -- At most 7 + 30 bits are pending, so at most 4 octets leave here.
    for _ in [0:5] do
      if nbits ≥ 8 then
        out := out.push (acc >>> (nbits - 8).toUInt64).toUInt8
        nbits := nbits - 8
    acc := acc &&& ((1 <<< nbits.toUInt64) - 1)
  if nbits > 0 then
    let pad := 8 - nbits
    out := out.push ((acc <<< pad.toUInt64) ||| ((1 <<< pad.toUInt64) - 1)).toUInt8
  return out

/-- Huffman-decode an octet string (RFC 7541 §5.2). -/
def decode (input : ByteArray) : Except String ByteArray := do
  let mut out := ByteArray.emptyWithCapacity (input.size * 8 / 5 + 1)
  let mut node : Nat := 0
  let mut depth : Nat := 0
  let mut ones := true
  for byte in input do
    for k in [0:8] do
      let bit := ((byte >>> (7 - k).toUInt8) &&& 1).toNat
      let value := tree[2 * node + bit]!
      depth := depth + 1
      ones := ones && bit == 1
      if value == 0 then throw "invalid Huffman code"
      else if value ≥ 0x8000 then
        let sym := value.toNat - 0x8000
        if sym == 256 then throw "Huffman string contains EOS"
        out := out.push sym.toUInt8
        node := 0
        depth := 0
        ones := true
      else
        node := value.toNat
  if depth > 7 then throw "Huffman padding longer than 7 bits"
  if !ones then throw "Huffman padding is not a prefix of EOS"
  return out

/-- Test helper: `decode input` succeeds with `expected`. -/
def decodesTo (input expected : ByteArray) : Bool :=
  match decode input with
  | .ok out => out.toList == expected.toList
  | .error _ => false

-- Round trips: every single octet, and every octet in one string.
#guard (List.range 256).all fun b =>
  decodesTo (encode (ByteArray.mk #[b.toUInt8])) (ByteArray.mk #[b.toUInt8])
#guard
  let all := ByteArray.mk ((List.range 256).map (·.toUInt8)).toArray
  decodesTo (encode all) all
#guard (encode "www.example.com".toUTF8).toList ==
  [0xf1, 0xe3, 0xc2, 0xe5, 0xf2, 0x3a, 0x6b, 0xa0, 0xab, 0x90, 0xf4, 0xff]
#guard encodedLength "www.example.com".toUTF8 == 12
-- RFC 7541 §5.2: 8 bits of padding, a zero padding bit, and EOS are errors.
#guard (decode (ByteArray.mk #[0xff])).toBool == false
#guard (decode (ByteArray.mk #[0x00])).toBool == false     -- '0' (5 bits) then padding 000
#guard (decode (ByteArray.mk #[0xff, 0xff, 0xff, 0xff])).toBool == false  -- EOS
#guard decodesTo (ByteArray.mk #[0x07]) "0".toUTF8          -- '0' = 00000, padding 111

end L4Factoidal.HTTP.H2.Huffman
