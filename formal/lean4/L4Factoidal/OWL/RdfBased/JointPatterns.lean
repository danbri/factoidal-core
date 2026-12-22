/-
OWL 2 Structural Specification §§4.3, 4.6 and XSD 1.1 Appendix G.
A condition on an external XSD regular expression language and a
witness for the previously formalised fragment. This fragment covers
normal characters, alternatives, and an optional group. Its witness
is explicitly partial and does not establish the full XSD grammar.
-/
import L4Factoidal.OWL.RdfBased.JointDatatypes
import L4Factoidal.OWL.PatternMap

namespace L4Factoidal.OWL.RdfBased.JointDatatypes
open L4Factoidal.RDF DS Struct.DL.DatatypeVocabulary

/-- The external language may also give meanings to regular expressions
outside the fragment. -/
structure Supports (p : AnyUri.Patterns) : Prop where
  legal : ∀ q : Pattern.Form, q.legal → p.legal (String.ofList q.render)
  agreement : ∀ q : Pattern.Form, q.legal → ∀ s, Strings.Text s →
    (p.accepts (String.ofList q.render) s ↔ q.language s.toList)

def fragment : AnyUri.Patterns where
  legal r := ∃ q : Pattern.Form, q.legal ∧ String.ofList q.render = r
  accepts r s := ∃ q : Pattern.Form, q.legal ∧ String.ofList q.render = r ∧ q.language s.toList
  text := by
    rintro _ ⟨q,hq,rfl⟩
    exact Pattern.Form.text hq
  inhabited := ⟨_,.branches [],by simp [Pattern.Form.legal],rfl⟩

theorem fragment_supports : Supports fragment where
  legal q hq := ⟨q,hq,rfl⟩
  agreement q hq s _ := by
    refine ⟨?_,fun h => ⟨q,hq,rfl,h⟩⟩
    rintro ⟨r,hr,eq,h⟩
    have same := congrArg String.toList eq
    simp only [String.toList_ofList] at same
    exact Pattern.Form.injective hr hq same ▸ h

variable (o : Options)

/-- The complete pattern parameter is shared with the URI family.
As with length, a tag contributes no characters to the pattern test. -/
theorem pattern_test {r : String} (hr : o.patterns.legal r) (v : Strings.Value) :
    (core o).facet Pattern.iri (encode (.text r)) (encode v) ↔
      o.patterns.accepts r (PlainFacets.content v) := by
  unfold core
  rw [TextFamilies.test _ _ _ _ _ _ raw (show ¬ Bound Pattern.iri.val by decide)]
  constructor
  · rintro (⟨_,_,len⟩ | ⟨_,a,_,eq,mem⟩ | ⟨bad,_⟩)
    · exact ((by decide : ¬ Length Pattern.iri.val) (LengthFacet.name len)).elim
    · exact Strings.Value.text.inj (raw _ _ eq) ▸ mem
    · exact ((by decide : Pattern.iri ≠ PlainFacets.langRange) bad).elim
  · exact fun mem => .inr (.inl ⟨rfl,r,hr,rfl,mem⟩)

noncomputable def corePatterns (h : Supports o.patterns) : Pattern.Laws (core o) where
  strings := strings o
  allowed := by
    intro q hq
    have text : TextFamilies.Textual xsdString := by decide
    simp only [core,TextFamilies.enrich,if_neg (TextFamilies.apart text)]
    exact ⟨text,.inr (.inl ⟨rfl,_,h.legal q hq,rfl⟩)⟩
  facet := by
    intro q s hq hs
    exact (pattern_test o (h.legal q hq) (.text s)).trans (h.agreement q hq s hs)

noncomputable def patterns (h : Supports o.patterns) : Pattern.Laws (direct o) :=
  (corePatterns o h).lift (inclusion o)

#print axioms fragment_supports
#print axioms pattern_test
#print axioms patterns
end L4Factoidal.OWL.RdfBased.JointDatatypes
