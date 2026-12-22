/-
BCP 47 ordinary language tags in OWL 2. The same grammar can be
used with either RFC 4647 policy. These examples do not consult the
registry. Private-use-only tags exercise the wider Language-Tag rule.
-/
import L4Factoidal.OWL.DirectLanguageTag
import L4Factoidal.OWL.JointFragmentsTests

namespace L4Factoidal.OWL.DirectLanguageTagTests
open L4Factoidal.RDF Bcp47 DS RdfBased.JointDatatypes JointFragments

local instance (c : Char) : Decidable (alpha c) := by unfold alpha; infer_instance
local instance (c : Char) : Decidable (digit c) := by unfold digit; infer_instance
local instance (c : Char) : Decidable (alnum c) := by unfold alnum; infer_instance
local instance (s : String) : Decidable (spelling s) := by unfold spelling; infer_instance
local instance (s : String) : Decidable (uniqueExtensions s) := by unfold uniqueExtensions; infer_instance

theorem english : langtag .rfc4646 "en" := by
  refine ⟨by decide +kernel,?_⟩
  rw [show parts "en" = ["en".toList] by decide +kernel]
  exact ⟨{},rfl,.inl ⟨by unfold token; decide,by simp [extended]⟩,by simp [Tail.allowed]⟩

theorem french : langtag .rfc4646 "FR" := by
  refine ⟨by decide +kernel,?_⟩
  rw [show parts "FR" = ["fr".toList] by decide +kernel]
  exact ⟨{},rfl,.inl ⟨by unfold token; decide,by simp [extended]⟩,by simp [Tail.allowed]⟩

theorem english_pair :
    Strings.Lex (Strings.bcp47 .rfc5646) rdfPlainLiteral "mail@host@en" (.tagged "mail@host" "en") := by
  have h := Strings.tag_value (s := "mail@host") (by decide) ((langtag_iff "en").mp english)
  rw [show "en".toLower = "en" by decide +kernel] at h
  exact h

theorem private_only :
    wellFormed .rfc5646 (fun _ => False) "x-private" ∧ ¬ langtag .rfc5646 "x-private" := by
  have words : parts "x-private" = [['x'],"private".toList] := by decide +kernel
  refine ⟨⟨by decide +kernel,.inr (.inl ?_)⟩,fun h => ?_⟩
  · rw [words,privateUse]
    exact ⟨by decide,by simp only [List.forall_mem_singleton]; unfold token; decide⟩
  · have bad := h.2
    rw [words] at bad
    exact (by decide : ¬ 2 ≤ ['x'].length) (primary_length bad)

theorem irregular :
    wellFormed .rfc5646 (fun _ => False) "i-Klingon" ∧ ¬ langtag .rfc4646 "i-Klingon" := by
  refine ⟨⟨by decide +kernel,.inr (.inr (by change "i-Klingon".toLower ∈ grandfathered; decide +kernel))⟩,
    fun h => ?_⟩
  have bad := h.2
  rw [show parts "i-Klingon" = [['i'],"klingon".toList] by decide +kernel] at bad
  exact (by decide : ¬ 2 ≤ ['i'].length) (primary_length bad)

/-- Both grammars admit the derivation. The extension uniqueness check
in the 2006 processor rejects it regardless of the registry. -/
theorem repeated (reg : String → Prop) :
    langtag .rfc4646 "en-a-xx-A-zz" ∧ ¬ wellFormed .rfc4646 reg "en-a-xx-A-zz" ∧
    wellFormed .rfc5646 reg "en-a-xx-A-zz" := by
  have h : langtag .rfc4646 "en-a-xx-A-zz" := by
    refine ⟨by decide +kernel,?_⟩
    rw [show parts "en-a-xx-A-zz" = ["en".toList,['a'],"xx".toList,['a'],"zz".toList]
      by decide +kernel]
    refine ⟨{extensions := [[['a'],"xx".toList],[['a'],"zz".toList]]},rfl,
      .inl ⟨by unfold token; decide,by simp [extended]⟩,?_⟩
    simp only [Tail.allowed,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
      Option.not_mem_none,and_true,true_and]
    all_goals simp [extension,token,alnum,alpha,digit] <;> decide
  exact ⟨h,fun old => (by decide +kernel : ¬ uniqueExtensions "en-a-xx-A-zz") old.2,
    langtag_in_languageTagShape ((langtag_iff _).mp h)⟩

example : uniqueExtensions "en-a-xx-x-a-zz" := by decide +kernel
example : ¬ langtag .rfc4646 "a@en" := fun h =>
  langtag_noAt h (by decide +kernel)

/-- One map without any external parameters left to instantiate. -/
abbrev chosen := parameters .rfc4646 .extended

theorem tagged_forms :
    let v := JointScope.vocab chosen
    v.literals JointLiteralScope.Tests.wine ∧
    v.literals JointLiteralScope.Tests.vin ∧
    v.literals JointLiteralScope.Tests.plainFS ∧
    ¬ v.literals XmlCanonicalCheck.Tests.literalFS := by
  have fr := (langtag_lower _ "FR").mpr french
  rw [show "FR".toLower = "fr" by decide +kernel] at fr
  have pair := JointLiteralScope.Tests.labels chosen english fr
  exact ⟨pair.1,pair.2,JointLiteralScope.Tests.plainFS_scope chosen english,
    JointFragments.Tests.refused (parameters_laws _ _)⟩

/-- All four conditional results coexist with the typed XML refusal. -/
theorem realised_examples (b : String) :
    JointFragments.Tests.Result chosen
      (JointXmlReadingTests.input JointXmlReadingTests.fp202 b [JointLiteralScope.Tests.diagram])
        .consistency ∧
    JointFragments.Tests.Result chosen
      (JointXmlReadingTests.input JointLiteralScope.Tests.fp203 b
        [JointLiteralScope.Tests.first203,JointLiteralScope.Tests.second203]) .inconsistency ∧
    JointFragments.Tests.Result chosen
      (JointXmlReadingTests.input JointLiteralScope.Tests.fp204 b
        [JointLiteralScope.Tests.first204,JointLiteralScope.Tests.second204]) .inconsistency ∧
    JointFragments.Tests.Result chosen DirectPatternClashTests.fixture .inconsistency ∧
    ¬ (JointScope.vocab chosen).literals XmlCanonicalCheck.Tests.literalFS :=
  JointFragments.Tests.simultaneous chosen b

#print axioms tagged_forms
#print axioms realised_examples
#print axioms english
#print axioms french
#print axioms english_pair
#print axioms private_only
#print axioms irregular
#print axioms repeated

end L4Factoidal.OWL.DirectLanguageTagTests
