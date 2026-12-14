/-
Exercises over a common OWL 2 data domain. The operational reader
appears only on the proof side of the numeric examples.
-/
import L4Factoidal.OWL.PrimitiveMap
import L4Factoidal.OWL.NumericCardinality
import L4Factoidal.OWL.NumericCode

namespace L4Factoidal.OWL.DS.Primitive.Tests
open L4Factoidal.RDF Numeric Numeric.RealValue

private def dec (s : String) : WfLiteral := ⟨⟨s, xsdDecimal, none, none⟩, rfl⟩
private def num (s : String) : WfLiteral := ⟨⟨s, xsdInteger, none, none⟩, rfl⟩
private def rat (s : String) : WfLiteral := ⟨⟨s, rationalIRI, none, none⟩, rfl⟩
private def yes : WfLiteral := ⟨⟨"1", xsdBoolean, none, none⟩, rfl⟩

variable {Obj Data : Type} {T : Strings.Tags} {v : Vocabulary (witness T)}
  (I : Interpretation v Obj Data)

theorem common_half : I.literal (dec "0.5") = I.literal (rat "1/2") := by
  have h : code (dec "0.5") = some (mkRat 1 2) := by rw [← readCode_eq]; decide +kernel
  have k : code (rat "1/2") = some (mkRat 1 2) := by rw [← readCode_eq]; decide +kernel
  exact ((numeric_agreement T).same_value I h k).mpr rfl

theorem distinct_thirds :
    I.literal (dec "0.3333333333333333") ≠ I.literal (rat "1/3") := by
  have h : code (dec "0.3333333333333333") =
      some (mkRat 3333333333333333 10000000000000000) := by rw [← readCode_eq]; decide +kernel
  have k : code (rat "1/3") = some (mkRat 1 3) := by rw [← readCode_eq]; decide +kernel
  rw [Ne, (numeric_agreement T).same_value I h k]
  decide +kernel

theorem one_in_three_families :
    I.literal (num "1") ≠ I.literal yes ∧
    I.literal (num "1") ≠ I.literal (Literal.string "1") ∧
    I.literal yes ≠ I.literal (Literal.string "1") := by
  have n : (witness T).value (num "1") = some (number (ofRat 1)) :=
    (numeric_agreement T).value (q := 1) (by rw [← readCode_eq]; decide +kernel)
  have b : (witness T).value yes = some (boolean true) := by
    change (witness T).lexical xsdBoolean "1" = _
    rw [(boolean_agreement T).lexical_eq]
    rfl
  have s : (witness T).value (Literal.string "1") = some (text (.text "1")) :=
    (string_laws T).value_string (by decide)
  rw [I.literal_of_value n, I.literal_of_value b, I.literal_of_value s]
  have nm := DatatypeMap.value_mem n
  have bm := DatatypeMap.value_mem b
  have sm := DatatypeMap.value_mem s
  exact ⟨fun eq => (nomatch I.injective nm bm eq),
    fun eq => (nomatch I.injective nm sm eq), fun eq => (nomatch I.injective bm sm eq)⟩

theorem no_real_spelling (s : String) : (witness T).lexical realIRI s = none := by
  have a := numeric_agreement T
  have t : Struct.DL.DatatypeVocabulary.RealFamily realIRI.val := by decide
  rw [(a.agreement _ (a.name t) t).2.1]
  simp [Numeric.fragment, real_no_lexical]

theorem big_and_small :
    lexical ⟨"http://www.w3.org/2001/XMLSchema#byte", rfl⟩ "128" = none ∧
    lexical xsdInteger "128" = some 128 ∧
    lexical xsdInteger "-0" = lexical xsdInteger "+000" := by
  simp only [← readLexical_eq]
  decide +kernel

theorem endpoints (x : Numeric.RealValue) :
    facet minInclusive x x ∧ facet maxInclusive x x ∧
    ¬ facet minExclusive x x ∧ ¬ facet maxExclusive x x := by
  have lt : ¬ x < x := fun h => h.2 (le_refl x)
  simp [lt, le_refl]

#print axioms common_half
#print axioms distinct_thirds
#print axioms one_in_three_families
#print axioms no_real_spelling
#print axioms big_and_small
#print axioms endpoints

end L4Factoidal.OWL.DS.Primitive.Tests
