import L4Factoidal.HTTP.H2.HPACK

/-!
# HPACK theorems (RFC 7541)

Theorems about the executable codec of `HPACK.lean`, in Lean core (no Mathlib):

* `decodeInt_appendInt`: integer coding round trip, every prefix size 1 to 8 (§5.1);
* `decodeString_appendString_never`: string literal round trip without Huffman
  coding (§5.2);
* `decode_bounded`: after any accepted block the dynamic table size is within the
  maximum, the maximum within SETTINGS_HEADER_TABLE_SIZE (§4.2, §6.3), and the
  decoded header list within the configured maximum (§4.1 sizes).

Not proved here, checked by `#guard` in `Huffman.lean` and `HPACKTests.lean`:
the Huffman round trip (all 256 octets, and the RFC examples), and
decode (encode fields) = fields (the RFC 7541 Appendix C examples and a 40-field
list with evictions). Tracking: https://github.com/danbri/factoidal-core/issues/1330.
-/

namespace L4Factoidal.HTTP.H2.HPACK


theorem toNat_toUInt8_of_lt {r : Nat} (h : r < 256) : r.toUInt8.toNat = r := by
  simp [Nat.toUInt8]; omega

theorem and127 (b : UInt8) : (b &&& 127).toNat = b.toNat % 128 := by
  rw [UInt8.toNat_and]
  have : (127 : UInt8).toNat = 2 ^ 7 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

/-- Kind: lemma. Says: `decodeTail` reads back the continuation octets of
`tailOctets` placed at `pos`. Does not say: anything about other octets. -/
theorem tailOctets_decode (buf : ByteArray) :
    ∀ (f r pos shift acc : Nat), 0 < f → r < 128 ^ f →
      (∀ i, i < (tailOctets f r).length → buf[pos + i]? = (tailOctets f r)[i]?) →
      acc + r * 2 ^ shift ≤ maxInteger →
      decodeTail buf f pos shift acc = .ok (acc + r * 2 ^ shift, pos + (tailOctets f r).length)
  | 0, _, _, _, _, hf, _, _, _ => by omega
  | f + 1, r, pos, shift, acc, _, hr, hbuf, hmax => by
    have h0 := hbuf 0 (by unfold tailOctets; split <;> simp)
    simp only [Nat.add_zero] at h0
    have hpos : pos < buf.size := by
      rcases Nat.lt_or_ge pos buf.size with h | h
      · exact h
      · rw [getElem?_neg buf pos (by omega)] at h0
        unfold tailOctets at h0; split at h0 <;> simp at h0
    have hb : buf[pos] = (tailOctets (f + 1) r)[0]'(by unfold tailOctets; split <;> simp) := by
      rw [getElem?_pos buf pos hpos, List.getElem?_eq_getElem (by unfold tailOctets; split <;> simp)] at h0
      exact Option.some.inj h0
    unfold decodeTail
    simp only [hpos, dite_true, hb]
    by_cases hsmall : r < 128
    · have hl : (tailOctets (f + 1) r) = [r.toUInt8] := by simp [tailOctets, hsmall]
      simp only [hl, List.getElem_cons_zero, and127, toNat_toUInt8_of_lt (by omega : r < 256),
        Nat.mod_eq_of_lt hsmall, List.length_singleton]
      have : ¬ acc + r * 2 ^ shift > maxInteger := by omega
      simp only [this, if_false]
      have : r.toUInt8 < 128 := by
        rw [UInt8.lt_iff_toNat_lt, toNat_toUInt8_of_lt (by omega)]; exact hsmall
      simp [this]
    · have hl : tailOctets (f + 1) r = (r % 128 + 128).toUInt8 :: tailOctets f (r / 128) := by
        simp [tailOctets, hsmall]
      have hbyte : ((r % 128 + 128).toUInt8).toNat = r % 128 + 128 :=
        toNat_toUInt8_of_lt (by omega)
      have hsplit : acc + r % 128 * 2 ^ shift + r / 128 * 2 ^ (shift + 7) = acc + r * 2 ^ shift := by
        have e := Nat.mod_add_div r 128
        rw [Nat.pow_add]
        conv => rhs; rw [← e]
        rw [Nat.add_mul]
        simp only [Nat.mul_comm, Nat.mul_assoc, Nat.add_assoc]
      have hle : acc + r % 128 * 2 ^ shift ≤ maxInteger := by
        have : r / 128 * 2 ^ (shift + 7) ≥ 0 := Nat.zero_le _
        omega
      simp only [hl, List.getElem_cons_zero, and127, hbyte]
      have hm : (r % 128 + 128) % 128 = r % 128 := by omega
      rw [hm]
      have : ¬ acc + r % 128 * 2 ^ shift > maxInteger := by omega
      simp only [this, if_false]
      have : ¬ (r % 128 + 128).toUInt8 < 128 := by
        rw [UInt8.lt_iff_toNat_lt, hbyte]; simp
      simp only [this, if_false]
      have hr' : r / 128 < 128 ^ f := by
        rw [Nat.pow_succ] at hr; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
      have ih := tailOctets_decode buf f (r / 128) (pos + 1) (shift + 7) (acc + r % 128 * 2 ^ shift)
        (by
          rcases Nat.eq_zero_or_pos f with h | h
          · subst h; simp at hr'; omega
          · exact h) hr' (fun i hi => by
          have := hbuf (i + 1) (by rw [hl]; simp; omega)
          rw [hl] at this; simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
        (by rw [hsplit]; exact hmax)
      rw [ih, hsplit]
      simp [Nat.add_assoc, Nat.add_comm 1]


theorem getElem?_middle (out rest : ByteArray) (L : List UInt8) (i : Nat) (hi : i < L.length) :
    (out ++ L.toByteArray ++ rest)[out.size + i]? = L[i]? := by
  have hs : out.size + i < (out ++ L.toByteArray ++ rest).size := by
    simp [ByteArray.size_append, List.size_toByteArray]; omega
  rw [getElem?_pos (out ++ L.toByteArray ++ rest) (out.size + i) hs, List.getElem?_eq_getElem hi]
  congr 1
  rw [ByteArray.getElem_append_left (by simp [ByteArray.size_append, List.size_toByteArray]; omega),
    ByteArray.getElem_append_right (by omega), List.getElem_toByteArray]
  simp

theorem toNat_mask {n : Nat} (hn : n ≤ 8) : ((2 ^ n - 1).toUInt8).toNat = 2 ^ n - 1 := by
  apply toNat_toUInt8_of_lt
  have : 2 ^ n ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hn
  have : 0 < 2 ^ n := Nat.two_pow_pos n
  omega

theorem toNat_or_mask (high x : UInt8) {n : Nat} (hn : n ≤ 8) (hh : high.toNat % 2 ^ n = 0)
    (hx : x.toNat < 2 ^ n) : ((high ||| x) &&& (2 ^ n - 1).toUInt8).toNat = x.toNat := by
  rw [UInt8.toNat_and, UInt8.toNat_or, toNat_mask hn, Nat.and_two_pow_sub_one_eq_mod,
    Nat.or_mod_two_pow, hh, Nat.zero_or, Nat.mod_eq_of_lt hx]


/-- Kind: round trip. Says: for every prefix size from 1 to 8, every value up to
`maxInteger` and every first-octet pattern `high` whose low `n` bits are clear,
`decodeInt` reads back the value that `appendInt` wrote, and the position after it,
whatever octets come before and after (§5.1). Does not say: what the decoder does
with an integer that another encoder wrote with redundant zero continuation octets. -/
theorem decodeInt_appendInt (out rest : ByteArray) {n : Nat} (hn1 : 1 ≤ n) (hn8 : n ≤ 8)
    (high : UInt8) (hh : high.toNat % 2 ^ n = 0) {v : Nat} (hv : v ≤ maxInteger) :
    decodeInt (appendInt out n high v ++ rest) out.size n =
      .ok (v, out.size + (intOctets n high v).length) := by
  have hpow : 2 ≤ 2 ^ n := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hn1; simpa using this
  have hpow8 : 2 ^ n ≤ 256 := Nat.pow_le_pow_right (by decide) hn8
  have hlen : 0 < (intOctets n high v).length := by unfold intOctets; dsimp only; split <;> simp
  have hmid := getElem?_middle out rest (intOctets n high v)
  have hpos : out.size < (out ++ (intOctets n high v).toByteArray ++ rest).size := by
    simp [ByteArray.size_append, List.size_toByteArray]; omega
  unfold appendInt
  generalize (out ++ (intOctets n high v).toByteArray ++ rest) = B at hmid hpos ⊢
  have hb : B[out.size] = (intOctets n high v)[0] := by
    have h0 := hmid 0 hlen
    simp only [Nat.add_zero] at h0
    rw [getElem?_pos B out.size hpos, List.getElem?_eq_getElem hlen] at h0
    exact Option.some.inj h0
  unfold decodeInt
  simp only [hpos, dite_true, hb]
  by_cases hsmall : v < 2 ^ n - 1
  · have hl : intOctets n high v = [high ||| v.toUInt8] := by simp [intOctets, hsmall]
    simp only [hl, List.getElem_cons_zero]
    rw [toNat_or_mask high v.toUInt8 hn8 hh (by rw [toNat_toUInt8_of_lt (by omega)]; omega),
      toNat_toUInt8_of_lt (by omega)]
    simp [hsmall]
  · have hl : intOctets n high v = (high ||| (2 ^ n - 1).toUInt8) :: tailOctets 5 (v - (2 ^ n - 1)) := by
      simp [intOctets, hsmall]
    rw [hl] at hmid
    simp only [hl, List.getElem_cons_zero]
    rw [toNat_or_mask high _ hn8 hh (by rw [toNat_mask hn8]; omega), toNat_mask hn8]
    simp only [Nat.lt_irrefl, if_false]
    have hmax : maxInteger = 2 ^ 32 - 1 := rfl
    have ht := tailOctets_decode B 5 (v - (2 ^ n - 1)) (out.size + 1) 0 (2 ^ n - 1) (by decide)
      (by have : (128 : Nat) ^ 5 = 2 ^ 35 := by decide
          rw [this]; omega)
      (fun i hi => by
        have := hmid (i + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
      (by simp; omega)
    rw [ht]
    simp
    omega

theorem and128_of_lt {b : UInt8} (h : b.toNat < 128) : (b &&& 0x80) = 0 := by
  have key : ∀ x, x < 128 → x &&& 128 = 0 := by decide
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_and]
  exact key _ h

theorem intOctets7_head_lt (v : Nat) (h : 0 < (intOctets 7 0 v).length) :
    ((intOctets 7 0 v)[0]'h).toNat < 128 := by
  unfold intOctets at h ⊢
  dsimp only at h ⊢
  by_cases hv : v < 2 ^ 7 - 1
  · simp only [hv, if_true, List.getElem_cons_zero]
    rw [UInt8.toNat_or]; simp
    omega
  · simp only [hv, if_false, List.getElem_cons_zero]
    rw [UInt8.toNat_or, toNat_mask (by decide : 7 ≤ 8)]; simp

/-- Kind: round trip. Says: a string literal written without Huffman coding (§5.2)
is read back as the same octets, wherever it sits in a block, for every string up
to `maxInteger` octets. Does not say: anything about Huffman-coded literals. -/
theorem decodeString_appendString_never (out rest s : ByteArray) (hs : s.size ≤ maxInteger) :
    decodeString (appendString out .never s ++ rest) out.size =
      .ok (s, (appendString out .never s).size) := by
  have happ : appendString out .never s = appendInt out 7 0 s.size ++ s := by
    simp [appendString]
  rw [happ, ByteArray.append_assoc]
  have hlen : 0 < (intOctets 7 0 s.size).length := by unfold intOctets; dsimp only; split <;> simp
  have hint := decodeInt_appendInt out (s ++ rest) (by decide : 1 ≤ 7) (by decide : 7 ≤ 8) 0
    (by simp) hs
  have hA : (appendInt out 7 0 s.size).size = out.size + (intOctets 7 0 s.size).length := by
    simp [appendInt, ByteArray.size_append, List.size_toByteArray]
  have hpos : out.size < (appendInt out 7 0 s.size ++ (s ++ rest)).size := by
    simp only [ByteArray.size_append, hA]; omega
  have hfirst : (appendInt out 7 0 s.size ++ (s ++ rest))[out.size]! = (intOctets 7 0 s.size)[0] := by
    rw [getElem!_pos _ out.size hpos]
    have hmid := getElem?_middle out (s ++ rest) (intOctets 7 0 s.size) 0 hlen
    simp only [Nat.add_zero] at hmid
    unfold appendInt at hpos ⊢
    rw [getElem?_pos _ out.size hpos, List.getElem?_eq_getElem hlen] at hmid
    exact Option.some.inj hmid
  have hfit : ¬ out.size + (intOctets 7 0 s.size).length + s.size >
      (appendInt out 7 0 s.size ++ (s ++ rest)).size := by
    simp only [ByteArray.size_append, hA]; omega
  have hex : (appendInt out 7 0 s.size ++ (s ++ rest)).extract
      (out.size + (intOctets 7 0 s.size).length)
      (out.size + (intOctets 7 0 s.size).length + s.size) = s := by
    rw [← hA]
    conv => lhs; arg 2; rw [← Nat.add_zero (appendInt out 7 0 s.size).size]
    rw [ByteArray.extract_append_size_add, ByteArray.extract_append_eq_left rfl]
  have hnot : ¬ out.size ≥ (appendInt out 7 0 s.size ++ (s ++ rest)).size := by omega
  unfold decodeString
  simp only [hnot, if_false, hfirst, and128_of_lt (intOctets7_head_lt _ hlen), hint,
    Bind.bind, Except.bind, hfit, hex]
  simp [pure, Except.pure, ByteArray.size_append, hA, Nat.add_comm, Nat.add_left_comm]




/-- The table invariant: the size is within the current maximum, and the maximum
within the protocol limit (SETTINGS_HEADER_TABLE_SIZE). -/
def Table.Bounded (t : Table) : Prop := t.size ≤ t.maxSize ∧ t.maxSize ≤ t.limit

theorem evictLoop_le (entries : Array Field) (target : Nat) :
    ∀ fuel i size, (evictLoop entries target fuel i size).2 ≤ target
  | 0, _, _ => by simp [evictLoop]
  | fuel + 1, i, size => by
    unfold evictLoop
    split
    · assumption
    · split
      · exact evictLoop_le entries target fuel _ _
      · simp

theorem evictTo_size (t : Table) (target : Nat) : (t.evictTo target).size ≤ target := by
  unfold Table.evictTo; exact evictLoop_le _ _ _ _ _

theorem evictTo_maxSize (t : Table) (target : Nat) :
    (t.evictTo target).maxSize = t.maxSize ∧ (t.evictTo target).limit = t.limit := by
  unfold Table.evictTo; exact ⟨rfl, rfl⟩

theorem add_bounded (t : Table) (f : Field) (h : t.Bounded) :
    (t.add f).Bounded ∧ (t.add f).limit = t.limit := by
  unfold Table.add
  dsimp only
  split
  · exact ⟨⟨Nat.zero_le _, h.2⟩, rfl⟩
  · rename_i hes
    have := evictTo_size t (t.maxSize - entrySize f)
    have hm := (evictTo_maxSize t (t.maxSize - entrySize f)).1
    refine ⟨⟨?_, ?_⟩, rfl⟩
    · simp only; rw [hm]; omega
    · simp only; rw [hm]; exact h.2

theorem setMaxSize_bounded (t : Table) (n : Nat) (hn : n ≤ t.limit) :
    (t.setMaxSize n).Bounded ∧ (t.setMaxSize n).limit = t.limit := by
  unfold Table.setMaxSize
  exact ⟨⟨evictTo_size t n, hn⟩, rfl⟩

def listSize (fields : Array Field) : Nat := (fields.toList.map entrySize).sum

theorem decodeLoop_bounded (block : ByteArray) (maxList : Nat) :
    ∀ fuel pos (table : Table) out ls started tr fr,
      table.Bounded → ls = listSize out → ls ≤ maxList →
      decodeLoop block maxList fuel pos table out ls started = .ok (tr, fr) →
      tr.Bounded ∧ tr.limit = table.limit ∧ listSize fr ≤ maxList
  | 0, _, _, _, _, _, _, _ => by intro _ _ _ h; simp [decodeLoop] at h
  | fuel + 1, pos, table, out, ls, started, tr, fr => by
    intro hI hL hM h
    have step : ∀ (t : Table) (f : Field) next, t.Bounded → t.limit = table.limit →
        (if ls + entrySize f > maxList then (Except.error "header list exceeds the limit" : Except String _)
          else decodeLoop block maxList fuel next t (out.push f) (ls + entrySize f) true) = .ok (tr, fr) →
        tr.Bounded ∧ tr.limit = table.limit ∧ listSize fr ≤ maxList := by
      intro t f next ht hlim hh
      split at hh
      · simp at hh
      · have := decodeLoop_bounded block maxList fuel next t (out.push f) (ls + entrySize f) true tr fr ht
          (by simp [listSize, hL]) (by omega) hh
        exact ⟨this.1, this.2.1.trans hlim, this.2.2⟩
    unfold decodeLoop at h
    simp only at h
    split at h
    · cases h; exact ⟨hI, rfl, hL ▸ hM⟩
    split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · exact step table _ _ hI rfl h
    split at h
    · split at h
      · simp at h
      · rename_i field _ _
        exact step _ _ _ (add_bounded table field hI).1 (add_bounded table field hI).2 h
    split at h
    · split at h
      · simp at h
      split at h
      · simp at h
      split at h
      · simp at h
      · rename_i size _ _ hle
        have hs := setMaxSize_bounded table size (by omega)
        have := decodeLoop_bounded block maxList fuel _ _ out ls false tr fr hs.1 hL hM h
        exact ⟨this.1, this.2.1.trans hs.2, this.2.2⟩
    · split at h
      · simp at h
      · exact step table _ _ hI rfl h

/-- Kind: invariant. Says: after any header block the decoder accepts, the dynamic
table size is at most its maximum, the maximum is at most the protocol limit
(SETTINGS_HEADER_TABLE_SIZE), and the limit is unchanged; the decoded header list
size (§4.1 entry sizes) is at most the decoder's `maxListSize`, so a block that
would decode to a larger list is refused (the defence against a small block that
expands to a large header list). Does not say: how much memory the decoder uses
while it reads one block, or that a refused block leaves the table usable. -/
theorem decode_bounded (d d' : Decoder) (block : ByteArray) (fields : Array Field)
    (hI : d.table.Bounded) (h : d.decode block = .ok (d', fields)) :
    d'.table.Bounded ∧ d'.table.limit = d.table.limit ∧ listSize fields ≤ d.maxListSize := by
  unfold Decoder.decode at h
  cases hd : decodeLoop block d.maxListSize (block.size + 1) 0 d.table #[] 0 false with
  | error e => rw [hd] at h; simp at h
  | ok r =>
    rw [hd] at h
    obtain ⟨table, fs⟩ := r
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact decodeLoop_bounded block d.maxListSize _ 0 d.table #[] 0 false table fs hI
      (by simp [listSize]) (Nat.zero_le _) hd


#print axioms decodeInt_appendInt
#print axioms decodeString_appendString_never
#print axioms decode_bounded

end L4Factoidal.HTTP.H2.HPACK
