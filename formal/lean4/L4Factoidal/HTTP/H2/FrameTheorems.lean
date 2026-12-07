import L4Factoidal.HTTP.H2.Frame

/-!
# HTTP/2 frame theorems (RFC 9113 §4.1)

Tracking: https://github.com/danbri/factoidal-core/issues/1330.
-/

namespace L4Factoidal.HTTP.H2

/-- Kind: lemma. Says: an octet of a list placed in the middle of a buffer. -/
theorem getElem!_middle (out rest : ByteArray) (L : List UInt8) (i : Nat) (hi : i < L.length) :
    (out ++ L.toByteArray ++ rest)[out.size + i]! = L[i] := by
  have hs : out.size + i < (out ++ L.toByteArray ++ rest).size := by
    simp [ByteArray.size_append, List.size_toByteArray]; omega
  rw [getElem!_pos (out ++ L.toByteArray ++ rest) (out.size + i) hs]
  rw [ByteArray.getElem_append_left (by simp [ByteArray.size_append, List.size_toByteArray]; omega),
    ByteArray.getElem_append_right (by omega), List.getElem_toByteArray]
  simp

theorem toNat_mod256' (x : Nat) : (x % 256).toUInt8.toNat = x % 256 := by
  simp [Nat.toUInt8]

/-- Kind: round trip. Says: the frame header that `Frame.appendTo` writes (§4.1) is read
back by `readHeader` (the reader of `readFrames`) with the same length, type, flags and
31-bit stream identifier, wherever it sits in the buffer, for every length below 2^24.
Does not say: that the payload of each frame type reads back to the same `Payload`; the
`#guard` round trips of `Tests.lean` check that for one frame of each type. -/
theorem readHeader_headerOctets (out rest : ByteArray) (len : Nat) (type flags : UInt8)
    (stream : UInt32) (hlen : len < 2 ^ 24) :
    readHeader (out ++ (headerOctets len type flags stream).toByteArray ++ rest) out.size =
      { len, type, flags, stream := (stream.toNat % 2 ^ 31).toUInt32 } := by
  have m := fun i h => getElem!_middle out rest (headerOctets len type flags stream) i h
  unfold readHeader
  have e0 := m 0 (by simp [headerOctets])
  have e1 := m 1 (by simp [headerOctets])
  have e2 := m 2 (by simp [headerOctets])
  have e3 := m 3 (by simp [headerOctets])
  have e4 := m 4 (by simp [headerOctets])
  have e5 := m 5 (by simp [headerOctets])
  have e6 := m 6 (by simp [headerOctets])
  have e7 := m 7 (by simp [headerOctets])
  have e8 := m 8 (by simp [headerOctets])
  simp only [Nat.add_zero] at e0
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]
  simp only [headerOctets, List.getElem_cons_zero, List.getElem_cons_succ, toNat_mod256']
  congr 1
  · omega
  · congr 1
    have : stream.toNat % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by decide)
    omega

#print axioms readHeader_headerOctets

end L4Factoidal.HTTP.H2
