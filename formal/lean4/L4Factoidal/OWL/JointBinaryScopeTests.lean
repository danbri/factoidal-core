/-
OWL 2 Structural Specification §4.5, XSD 1.1 Part 2 §§3.3.15–16.
Controls for the binary datatype scope check on raw lexical forms.
-/
import L4Factoidal.OWL.JointBinaryScope

namespace L4Factoidal.OWL.JointBinaryScope.Tests
open L4Factoidal.RDF DS DS.Binary RdfBased.JointDatatypes

private def hexLit (s : String) : WfLiteral := ⟨⟨s,Binary.Format.hex.iri,none,none⟩,rfl⟩
private def b64Lit (s : String) : WfLiteral := ⟨⟨s,Binary.Format.base64.iri,none,none⟩,rfl⟩

-- Empty sequences and leading zero octets are permitted in both spaces.
#guard check (hexLit "")
#guard check (b64Lit "")
#guard check (hexLit "00")
#guard check (b64Lit "AA==")
#guard check (hexLit "000203")
#guard check (b64Lit "AAID")
#guard check (hexLit "0fB7")
#guard !check (hexLit "0")
#guard !check (hexLit "203")
#guard !check (hexLit "0G")
#guard !check (hexLit "02 03")
#guard !check (b64Lit "_w==")
#guard !check (b64Lit "b3d-")
#guard !check (b64Lit "AgM")
#guard !check (b64Lit "AA=A")
#guard !check (b64Lit "AA==AA==")
#guard !check (b64Lit "====")

-- One unused quartet of bits or one unused pair must be zero.
#guard check (b64Lit "/w==")
#guard !check (b64Lit "/x==")
#guard check (b64Lit "AgM=")
#guard !check (b64Lit "AgN=")

-- The lexical relation allows a single internal space even between
-- the two padding symbols. It does not perform a whitespace collapse.
#guard check (b64Lit "/ w = =")
#guard check (b64Lit "Ag M=")
#guard check (b64Lit "b3ds AgM=")
#guard !check (b64Lit "Ag  M=")
#guard !check (b64Lit "Ag\tM=")
#guard !check (b64Lit "Ag\nM=")
#guard !check (b64Lit " AgM=")
#guard !check (b64Lit "AgM= ")
#guard !check (b64Lit " ")

-- FS2RDF-literals-ar uses the standard datatype names in the
-- Functional Syntax presentation. The paired RDF/XML document
-- spells the local names in lower case, giving different IRIs.
#guard check (hexLit "C010")
#guard check (b64Lit "b3ds")
#guard !check ⟨⟨"C010",⟨"http://www.w3.org/2001/XMLSchema#hexbinary",rfl⟩,none,none⟩,rfl⟩
#guard !check ⟨⟨"b3ds",⟨"http://www.w3.org/2001/XMLSchema#base64binary",rfl⟩,none,none⟩,rfl⟩
#guard !check (Literal.string "C010")

theorem fs_literals (o : Options) :
    (Struct.DL.allNames (direct o)).literals (hexLit "C010") ∧
    (Struct.DL.allNames (direct o)).literals (b64Lit "b3ds") :=
  ⟨sound o (by decide +kernel),sound o (by decide +kernel)⟩

theorem fs_octets :
    Hex "C010" [192,16] ∧ Base64 "b3ds" [111,119,108] := by
  refine ⟨.cons ⟨12,0,by unfold HexDigit; decide,by unfold HexDigit; decide,rfl⟩
    (.cons ⟨1,0,by unfold HexDigit; decide,by unfold HexDigit; decide,rfl⟩ .nil),?_⟩
  exact (Base64.Quads.full 27 55 29 44 111 119 108 (by decide) .empty).lexical

/-- A nonzero pad bit really excludes a denotation in the joint map. -/
theorem bad_padding (o : Options) :
    (direct o).lexical Binary.Format.base64.iri "AgN=" = none := by
  cases h : (direct o).lexical Binary.Format.base64.iri "AgN=" with
  | none => rfl
  | some x =>
    have ok := (denotes_iff (binary o) .base64 "AgN=").mpr ⟨x,h⟩
    exact False.elim ((by decide +kernel : accepts .base64 "AgN=" ≠ true) ok)

/-- The §4.5 example and its base64 encoding have identical octets
but denote different values in every map satisfying the binary laws. -/
theorem separate {A : Type} {D : DatatypeMap A} {n e} (laws : Binary.Laws D n e) :
    D.lexical Binary.Format.hex.iri "0203" ≠ D.lexical Binary.Format.base64.iri "AgM=" := by
  rw [(laws.lexical .hex "0203" _).mpr ⟨_,hex_0203,rfl⟩,
      (laws.lexical .base64 "AgM=" _).mpr ⟨_,base64_AgM,rfl⟩]
  intro eq
  exact nomatch laws.injective (Option.some.inj eq)

#print axioms fs_literals
#print axioms fs_octets
#print axioms bad_padding
#print axioms separate
end L4Factoidal.OWL.JointBinaryScope.Tests
