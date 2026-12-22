/-
OWL 2 Direct Semantics §§2.2–2.5, Tables 3, 4, 5, 7 and 10.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

At one individual, a property disjoint from the required property
already supplies every possible value of a restricting facet. The
argument concerns sets of axioms and values. It requires neither a
finite domain nor a choice of distinct denotations for different names.
-/
import L4Factoidal.OWL.PatternSemantics

namespace L4Factoidal.OWL.DS.Pattern
open L4Factoidal.RDF Struct

variable {V : Type} {D : DatatypeMap V} {O : DS.Ontology}
  {p q : WfIri} {a : Individual} {c : ClassExpr}
  {ps : List WfIri} {fs : List (WfIri × WfLiteral)}
  {as₁ as₂ as₃ : List Annotation}

/-- The assertions can use any spelling of a value. Membership is
tested at the same individual with one common anonymous assignment. -/
def Asserted (D : DatatypeMap V) (O : DS.Ontology) (p : WfIri)
    (a : Individual) (x : V) : Prop :=
  ∃ ns l, O (.dataPropertyAssertion ns p a l) ∧ D.value l = some x

/-- One facet suffices. Additional facets or disjoint properties
cannot make the required filler available. The inequality concerns
the property expressions in the disjointness axiom. -/
theorem inconsistent_of_covered (v : Vocabulary D) {t f : WfIri} {l : WfLiteral}
    (apart : O (.disjointDataProperties as₁ ps))
    (hp : p ∈ ps) (hq : q ∈ ps) (ne : p ≠ q)
    (member : O (.classAssertion as₂ c a))
    (sub : O (.subClassOf as₃ c (.dataSomeValuesFrom [q] (.restriction t fs))))
    (facet : (f,l) ∈ fs)
    (covered : ∀ b x, D.value l = some b → D.facetExtension t f b x → Asserted D O p a x) :
    ¬ Satisfiable v O := by
  intro sat
  obtain ⟨Obj,Data,I,h⟩ := (satisfiable_iff_satisfied v O).mp sat
  have required := h _ sub _ (h _ member)
  rw [Interpretation.expr] at required
  obtain ⟨r,eq,y,edge,range⟩ := required
  cases List.cons.inj eq |>.1
  rw [Interpretation.range] at range
  obtain ⟨b,x,hb,hx,rfl,hit⟩ := range.2 _ facet
  obtain ⟨ns,lit,assertion,value⟩ := covered b x hb ⟨hx,hit⟩
  have other := h _ assertion
  rw [Interpretation.holds,I.literal_of_value value] at other
  exact h _ apart p hp q hq ne _ _ ⟨other,edge⟩

/-- Apply the language of a legal XSD pattern directly. This needs
only coverage of accepted words, with no bound on their number. -/
theorem inconsistent (v : Vocabulary D) (laws : Laws D) {d : Form}
    (apart : O (.disjointDataProperties as₁ ps))
    (hp : p ∈ ps) (hq : q ∈ ps) (ne : p ≠ q)
    (member : O (.classAssertion as₂ c a))
    (sub : O (.subClassOf as₃ c (.dataSomeValuesFrom [q] (.restriction xsdString fs))))
    (facet : (iri, Literal.string (String.ofList d.render)) ∈ fs) (legal : d.legal)
    (cover : ∀ s : String, Strings.Text s → d.language s.toList →
      ∃ ns, O (.dataPropertyAssertion ns p a (Literal.string s))) :
    ¬ Satisfiable v O := by
  apply inconsistent_of_covered v apart hp hq ne member sub facet
  rintro b x hb ⟨hx,hit⟩
  cases Option.some.inj (hb.symm.trans (laws.literal legal))
  obtain ⟨u,hu,rfl⟩ := (laws.strings.space (.inl rfl)).mp hx
  obtain ⟨s,hs,rfl⟩ := Strings.Space.string_iff.mp hu
  obtain ⟨ns,assertion⟩ := cover s hs ((laws.facet legal hs).mp hit)
  exact ⟨ns,_,assertion,laws.strings.value_string hs⟩

#print axioms inconsistent_of_covered
#print axioms inconsistent
end L4Factoidal.OWL.DS.Pattern
