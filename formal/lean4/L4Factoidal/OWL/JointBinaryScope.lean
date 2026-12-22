/-
OWL 2 Structural Specification §4.5, XSD 1.1 Part 2 §§3.3.15–16.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#base64Binary

An executable recogniser for the lexical relations in BinarySemantics.
The input is a raw literal spelling. No implicit whitespace normalisation.
The proofs use octets only to establish existence of a value.
-/
import L4Factoidal.OWL.RdfBased.JointDatatypes
import L4Factoidal.OWL.StructuralConditions

namespace L4Factoidal.OWL.JointBinaryScope
open L4Factoidal.RDF DS DS.Binary DS.Binary.Base64 RdfBased.JointDatatypes

local instance (c : Char) (n : Fin 16) : Decidable (HexDigit c n) := by
  unfold HexDigit
  infer_instance

private def nibble (c : Char) : Bool :=
  (List.finRange 16).any fun n => decide (HexDigit c n)

private theorem nibble_iff (c : Char) : nibble c = true ↔ ∃ n, HexDigit c n := by
  simp only [nibble,List.any_eq_true,List.mem_finRange,decide_eq_true_eq,true_and]

private def hex : List Char → Bool
  | [] => true
  | [_] => false
  | a :: b :: cs => nibble a && nibble b && hex cs

private theorem hex_sound : ∀ cs, hex cs = true → ∃ bs, HexDigits cs bs
  | [],_ => ⟨_,.nil⟩
  | [_],h => by contradiction
  | a :: b :: cs,h => by
    simp only [hex,Bool.and_eq_true,nibble_iff] at h
    obtain ⟨⟨⟨m,hm⟩,⟨n,hn⟩⟩,tail⟩ := h
    obtain ⟨bs,hb⟩ := hex_sound cs tail
    let x : Fin 256 := ⟨16*m.val+n.val, by omega⟩
    exact ⟨x::bs,.cons ⟨m,n,hm,hn,rfl⟩ hb⟩

theorem hex_iff (s : String) : hex s.toList = true ↔ ∃ bs, Hex s bs := by
  refine ⟨hex_sound _,?_⟩
  rintro ⟨bs,h⟩
  unfold Hex at h
  generalize s.toList = cs at *
  induction h with
  | nil => rfl
  | cons head _ ih =>
    obtain ⟨m,n,hm,hn,_⟩ := head
    rw [hex,Bool.and_eq_true,Bool.and_eq_true,nibble_iff,nibble_iff]
    exact ⟨⟨⟨m,hm⟩,⟨n,hn⟩⟩,ih⟩

/-- Require another symbol after a space, even between two '=' signs. -/
private def spacing : List Char → Bool
  | [] => true
  | c :: cs => c != ' ' && (spacing cs || match cs with
    | b :: d :: ds => b == ' ' && spacing (d :: ds)
    | _ => false)

private theorem spacing_sound : ∀ cs, spacing cs = true → ∃ ds, Spelling cs ds
  | [],_ => ⟨_,.empty⟩
  | c :: cs,h => by
    rw [spacing.eq_def,Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true] at h
    rcases h with ⟨ne,tail | gap⟩
    · obtain ⟨_,t⟩ := spacing_sound cs tail
      exact ⟨_,.tight ne t⟩
    · match cs with
      | [] | [_] => contradiction
      | b :: d :: ds =>
        change (b == ' ' && spacing (d :: ds)) = true at gap
        simp only [Bool.and_eq_true,beq_iff_eq] at gap
        obtain ⟨rfl,ok⟩ := gap
        obtain ⟨_,t⟩ := spacing_sound (d :: ds) ok
        exact ⟨_,.spaced ne t⟩

private theorem spacing_ok {cs ds} (h : Spelling cs ds) : spacing cs = true := by
  induction h with
  | empty => rfl
  | tight ne _ ih => rw [spacing.eq_def]; simp [ne,ih]
  | spaced ne _ ih => rw [spacing.eq_def]; simp [ne,ih]

/-- The modulus tests exactly the unused low bits of the last symbol. -/
private def symbol (c : Char) (m : Nat := 1) : Bool :=
  (List.finRange 64).any fun n => digit n == c && n.val % m == 0

private theorem symbol_iff (c : Char) (m : Nat) :
    symbol c m = true ↔ ∃ n, digit n = c ∧ n.val % m = 0 := by
  simp [symbol]

private theorem digit_ok (a : Fin 64) : symbol (digit a) = true :=
  (symbol_iff _ 1).mpr ⟨a,rfl,Nat.mod_one _⟩

private def quads : List Char → Bool
  | [] => true
  | a :: b :: c :: d :: cs =>
    symbol a && ((symbol b && symbol c && symbol d && quads cs) ||
      (cs.isEmpty && d == '=' &&
        ((c == '=' && symbol b 16) || (symbol b && symbol c 4))))
  | _ => false

private theorem quads_sound : ∀ cs, quads cs = true → ∃ bs, Quads cs bs
  | [],_ => ⟨_,.empty⟩
  | [_],h | [_,_],h | [_,_,_],h => by contradiction
  | a :: b :: c :: d :: cs,h => by
    simp only [quads,Bool.and_eq_true,Bool.or_eq_true,List.isEmpty_iff,beq_iff_eq,
      symbol_iff] at h
    obtain ⟨⟨w,rfl,_⟩,full | final⟩ := h
    · obtain ⟨⟨⟨⟨u,rfl,_⟩,⟨v,rfl,_⟩⟩,⟨t,rfl,_⟩⟩,rest⟩ := full
      obtain ⟨bs,tail⟩ := quads_sound cs rest
      let x : Fin 256 := ⟨4*w.val+u.val/16,by omega⟩
      let y : Fin 256 := ⟨16*(u.val%16)+v.val/4,by omega⟩
      let z : Fin 256 := ⟨64*(v.val%4)+t.val,by omega⟩
      exact ⟨_,.full w u v t x y z (by dsimp [x,y,z]; omega) tail⟩
    · obtain ⟨⟨rfl,rfl⟩,one | two⟩ := final
      · obtain ⟨rfl,u,rfl,low⟩ := one
        let x : Fin 256 := ⟨4*w.val+u.val/16,by omega⟩
        exact ⟨_,.padded8 w u x (by dsimp [x]; omega)⟩
      · obtain ⟨⟨u,rfl,_⟩,v,rfl,low⟩ := two
        let x : Fin 256 := ⟨4*w.val+u.val/16,by omega⟩
        let y : Fin 256 := ⟨16*(u.val%16)+v.val/4,by omega⟩
        exact ⟨_,.padded16 w u v x y (by dsimp [x,y]; omega)⟩

private theorem quads_ok {cs bs} (h : Quads cs bs) : quads cs = true := by
  induction h with
  | empty => rfl
  | full _ _ _ _ _ _ _ _ _ ih => rw [quads]; simp [digit_ok, ih]
  | padded8 a b x eq =>
    have low : symbol (digit b) 16 = true := (symbol_iff _ _).mpr ⟨b,rfl,by omega⟩
    rw [quads]; simp [digit_ok,low]
  | padded16 a b c x y eq =>
    have low : symbol (digit c) 4 = true := (symbol_iff _ _).mpr ⟨c,rfl,by omega⟩
    rw [quads]; simp [digit_ok,low]

private def base64 (s : String) : Bool :=
  spacing s.toList && quads (s.toList.filter (· != ' '))

theorem base64_iff (s : String) : base64 s = true ↔ ∃ bs, Base64 s bs := by
  rw [base64,Bool.and_eq_true]
  constructor
  · rintro ⟨ok,shape⟩
    obtain ⟨cs,sp⟩ := spacing_sound _ ok
    rw [sp.strip] at shape
    obtain ⟨_,h⟩ := quads_sound _ shape
    exact ⟨_,cs,sp,h⟩
  · rintro ⟨_,cs,sp,h⟩
    exact ⟨spacing_ok sp,by rw [sp.strip]; exact quads_ok h⟩

def accepts : Binary.Format → String → Bool
  | .hex, s => hex s.toList
  | .base64, s => base64 s

theorem accepts_iff (k : Binary.Format) (s : String) :
    accepts k s = true ↔ ∃ bs, Lex k s bs := by
  cases k
  · exact hex_iff s
  · exact base64_iff s

theorem denotes_iff {A : Type} {D : DatatypeMap A} {n e}
    (laws : Binary.Laws D n e) (k : Binary.Format) (s : String) :
    accepts k s = true ↔ ∃ x, D.lexical k.iri s = some x := by
  rw [accepts_iff]
  constructor
  · rintro ⟨bs,h⟩
    exact ⟨_,(laws.lexical k s _).mpr ⟨bs,h,rfl⟩⟩
  · rintro ⟨x,h⟩
    obtain ⟨bs,b,_⟩ := (laws.lexical k s x).mp h
    exact ⟨bs,b⟩

def check (l : WfLiteral) : Bool :=
  l.val.direction.isNone && [Binary.Format.hex,.base64].any fun k =>
    (literalTerm l).1 == k.iri && accepts k (literalTerm l).2

theorem sound (o : Options) {l : WfLiteral} (ok : check l = true) :
    (Struct.DL.allNames (direct o)).literals l := by
  simp only [check,Bool.and_eq_true,Option.isNone_iff_eq_none,List.any_eq_true,beq_iff_eq] at ok
  obtain ⟨dir,k,_,eq,h⟩ := ok
  unfold Vocabulary.literals DatatypeMap.value
  rw [if_pos dir,eq]
  exact (denotes_iff (binary o) k _).mp h

#print axioms accepts_iff
#print axioms denotes_iff
#print axioms sound
end L4Factoidal.OWL.JointBinaryScope
