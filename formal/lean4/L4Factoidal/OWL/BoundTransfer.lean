/-
OWL 2 Direct Semantics §2.1 and Structural Specification §§4.1–2, 4.4, 4.7.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/#Vocabulary

A map may add other datatypes and change tests for other facet names.
To preserve comparison facet extensions it suffices to preserve the
value spaces and the tests for bounds. Boolean has no facet arguments.
-/
import L4Factoidal.OWL.BoundFacetSpaces
import L4Factoidal.OWL.TimeMap

namespace L4Factoidal.OWL.DS.BoundFacetSpaces
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary

variable {A : Type}

structure Preserves (D E : DatatypeMap A) : Prop where
  name : ∀ u, Ordinary u → E.names u
  space : ∀ u, Ordinary u → E.space u = D.space u
  lexical : ∀ u, Ordinary u → E.lexical u = D.lexical u
  arguments : ∀ u, Ordinary u → E.facetSpace u = D.facetSpace u
  test : ∀ f : WfIri, Bound f.val → E.facet f = D.facet f

variable {D E : DatatypeMap A} {e : DS.Floating.Format → DS.Floating.Value → A}
    {r : Numeric.RealValue → A} {i : Time.Value → A} {b : Bool → A}
    (inc : Preserves D E) (floating : DS.Floating.Agrees D e r)
    (time : Time.Agrees D i) (boolean : BooleanSemantics.Agrees D b)
include inc floating time boolean

/-- All fragment names already belong to D. Its agreement with F
therefore covers every name shared by E and F. -/
theorem Preserves.agreement ⦃F : DatatypeMap A⦄
    (ordinary : ∀ u, F.names u → Ordinary u) (h : D.AgreesWith F) : E.AgreesWith F := by
  intro u _ hu
  have ho := ordinary u hu
  obtain ⟨sp, lex, args, ext⟩ := h u (BoundFacetSpaces.name floating time boolean u ho) hu
  refine ⟨(inc.space u ho).trans sp, (inc.lexical u ho).trans lex,
    (inc.arguments u ho).trans args, ?_⟩
  intro f v hv
  rw [inc.arguments u ho] at hv
  have hf := bound floating time boolean ho hv
  apply Eq.trans _ (ext f v hv)
  funext x
  unfold DatatypeMap.facetExtension
  rw [inc.space u ho, inc.test f hf]

theorem Preserves.transfer :
    DS.Floating.Agrees E e r ∧ Time.Agrees E i ∧ BooleanSemantics.Agrees E b := by
  have agree := inc.agreement floating time boolean
  have format (k : DS.Floating.Format) : Ordinary k.iri := by
    cases k <;> exact .inr (.inl (by decide))
  have real : Numeric.Agrees E r :=
    ⟨floating.real.injective, fun h => inc.name _ (.inl h),
      agree (fun _ h => .inl h) floating.real.agreement⟩
  have floats : DS.Floating.Agrees E e r := by
    refine ⟨real, fun k => inc.name _ (format k), agree ?_ floating.agreement,
      floating.injective, floating.separate⟩
    rintro u ⟨k, hk⟩
    rw [DS.Floating.format_eq_some.mp hk]
    exact format k
  have instants : Time.Agrees E i :=
    ⟨fun h => inc.name _ (.inr (.inr (.inl h))),
      agree (fun _ h => .inr (.inr (.inl h))) time.agreement, time.injective⟩
  have bools : BooleanSemantics.Agrees E b :=
    ⟨boolean.injective, inc.name _ (.inr (.inr (.inr rfl))),
      agree (fun _ h => .inr (.inr (.inr h))) boolean.agreement⟩
  exact ⟨floats, instants, bools⟩

#print axioms Preserves.agreement
#print axioms Preserves.transfer

end L4Factoidal.OWL.DS.BoundFacetSpaces
