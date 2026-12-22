/-
OWL 2 Structural Specification (2012) §4.5, binary data.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
XSD 1.1 Part 2 §3.3.16, productions [27]–[38].
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#base64Binary
RFC 3548 §3, Table 1.

The relation uses Unicode characters and finite octet sequences. It
applies to the lexical form itself. The separate whiteSpace processing
of an XML Schema validator is outside the lexical mapping.
-/
import Init

namespace L4Factoidal.OWL.DS.Binary
namespace Base64

/-- [34], indexed by the six-bit value in RFC 3548 order. -/
def alphabet : List Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList

theorem alphabet_length : alphabet.length = 64 := by decide +kernel

def digit (n : Fin 64) : Char := alphabet[n.val]'(by rw [alphabet_length]; exact n.isLt)

theorem digit_inj {n m : Fin 64} : digit n = digit m ↔ n = m :=
  (List.getElem_inj (by decide +kernel : alphabet.Nodup)).trans Fin.ext_iff.symm

theorem digit_ne_pad (n : Fin 64) : digit n ≠ '=' :=
  (by decide +kernel : ∀ k, digit k ≠ '=') n

theorem digit_ne_space (n : Fin 64) : digit n ≠ ' ' :=
  (by decide +kernel : ∀ k, digit k ≠ ' ') n

/-- [33], [35], [37] and the optional space in [32]. A single #x20
may follow any symbol except the final one. The tail of a spaced
pair must start with another non-space symbol. -/
inductive Spelling : List Char → List Char → Prop where
  | empty : Spelling [] []
  | tight {c cs ds} (symbol : c ≠ ' ') (tail : Spelling cs ds) :
      Spelling (c :: cs) (c :: ds)
  | spaced {c d cs ds} (symbol : c ≠ ' ') (tail : Spelling (d :: cs) ds) :
      Spelling (c :: ' ' :: d :: cs) (c :: ds)

/-- [27]–[32]. Each full quantum equates the big-endian 24-bit
numbers on both sides. The two padded finals equate 12 or 18 bits
after appending four or two zero bits to the octets respectively.
Only an unpadded full quantum can have a successor. -/
inductive Quads : List Char → List (Fin 256) → Prop where
  | empty : Quads [] []
  | padded8 (a b : Fin 64) (x : Fin 256)
      (bits : 64 * a.val + b.val = 16 * x.val) :
      Quads [digit a,digit b,'=','='] [x]
  | padded16 (a b c : Fin 64) (x y : Fin 256)
      (bits : 4096 * a.val + 64 * b.val + c.val = 4 * (256 * x.val + y.val)) :
      Quads [digit a,digit b,digit c,'='] [x,y]
  | full (a b c d : Fin 64) (x y z : Fin 256) {cs bs}
      (bits : 262144 * a.val + 4096 * b.val + 64 * c.val + d.val =
        65536 * x.val + 256 * y.val + z.val)
      (tail : Quads cs bs) :
      Quads (digit a :: digit b :: digit c :: digit d :: cs) (x :: y :: z :: bs)

/-- [36] and [38] are exactly the symbols with the indicated zero bits. -/
theorem b16 : ∀ n : Fin 64, digit n ∈ "AEIMQUYcgkosw048".toList ↔ n.val % 4 = 0 := by
  decide +kernel

theorem b04 : ∀ n : Fin 64, digit n ∈ "AQgw".toList ↔ n.val % 16 = 0 := by
  decide +kernel

theorem Spelling.strip {cs ds : List Char} (h : Spelling cs ds) :
    cs.filter (· != ' ') = ds := by
  induction h with
  | empty => rfl
  | tight ne _ ih => simp [ne,ih]
  | spaced ne _ ih =>
    rw [List.filter_cons,List.filter_cons]
    simp only [bne_self_eq_false,Bool.false_eq_true,if_false,ih]
    simp [ne]

theorem Spelling.canonical {cs : List Char} (h : ' ' ∉ cs) : Spelling cs cs := by
  induction cs with
  | nil => exact .empty
  | cons c cs ih =>
    simp only [List.mem_cons,not_or] at h
    exact .tight (Ne.symm h.1) (ih h.2)

theorem Quads.no_space {cs bs} (h : Quads cs bs) : ' ' ∉ cs := by
  induction h <;> simp_all [Ne.symm (digit_ne_space _)]

theorem Quads.unique {cs ds a b} (ha : Quads cs a) (hb : Quads ds b) (eq : cs = ds) :
    a = b := by
  induction ha generalizing ds b <;> cases hb <;>
    simp [digit_inj,digit_ne_pad,Ne.symm (digit_ne_pad _)] at eq
  · rfl
  · obtain ⟨rfl,rfl⟩ := eq
    simp only [List.cons.injEq,Fin.ext_iff]
    exact ⟨by omega,trivial⟩
  · obtain ⟨rfl,rfl,rfl⟩ := eq
    simp only [List.cons.injEq,Fin.ext_iff]
    exact ⟨by omega,by omega,trivial⟩
  · obtain ⟨rfl,rfl,rfl,rfl,tail⟩ := eq
    simp only [List.cons.injEq,Fin.ext_iff]
    exact ⟨by omega,by omega,by omega,by solve_by_elim⟩

/-- Every octet sequence has a spelling without spaces. Witnesses
split the high and low bits of adjacent octets. -/
theorem Quads.onto : ∀ bs, ∃ cs, Quads cs bs
  | [] => ⟨_,.empty⟩
  | [x] => ⟨_,.padded8 ⟨x.val / 4,by omega⟩ ⟨16 * (x.val % 4),by omega⟩ x
      (by dsimp; omega)⟩
  | [x,y] => ⟨_,.padded16 ⟨x.val / 4,by omega⟩
      ⟨16 * (x.val % 4) + y.val / 16,by omega⟩ ⟨4 * (y.val % 16),by omega⟩ x y
      (by dsimp; omega)⟩
  | x :: y :: z :: bs => by
    obtain ⟨_,tail⟩ := Quads.onto bs
    exact ⟨_,.full ⟨x.val / 4,by omega⟩ ⟨16 * (x.val % 4) + y.val / 16,by omega⟩
      ⟨4 * (y.val % 16) + z.val / 64,by omega⟩ ⟨z.val % 64,by omega⟩ x y z
      (by dsimp; omega) tail⟩

end Base64

/-- XSD 1.1 §3.3.16.2, including the empty lexical form. The octets
are the contents of a value. OWL §4.5 keeps base64Binary and
hexBinary values distinct even when their octets coincide. -/
def Base64 (s : String) (bytes : List (Fin 256)) : Prop :=
  ∃ cs, Base64.Spelling s.toList cs ∧ Base64.Quads cs bytes

theorem base64_unique {s : String} {a b : List (Fin 256)}
    (ha : Base64 s a) (hb : Base64 s b) : a = b := by
  obtain ⟨_,sa,qa⟩ := ha
  obtain ⟨_,sb,qb⟩ := hb
  exact qa.unique qb (sa.strip.symm.trans sb.strip)

theorem Base64.Quads.lexical {cs bs} (h : Base64.Quads cs bs) :
    Base64 (String.ofList cs) bs := by
  refine ⟨cs,?_,h⟩
  rw [String.toList_ofList]
  exact .canonical h.no_space

theorem base64_onto (bs : List (Fin 256)) : ∃ s, Base64 s bs := by
  obtain ⟨_,h⟩ := Base64.Quads.onto bs
  exact ⟨_,h.lexical⟩

/-- The octets of the §4.5 hexBinary example 0203, here expressed
using the other binary datatype. -/
theorem base64_AgM : Base64 "AgM=" [2,3] :=
  (Base64.Quads.padded16 0 32 12 2 3 (by decide)).lexical

#print axioms base64_unique
#print axioms base64_onto
#print axioms base64_AgM
end L4Factoidal.OWL.DS.Binary
