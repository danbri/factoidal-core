/-
Consequences of OWL 2 Structural Specification §4.2 and Direct
Semantics Tables 3 and 7. Literal identity controls functionality.
XSD equality controls facet membership.
-/
import L4Factoidal.OWL.FloatingSemantics
import L4Factoidal.OWL.DirectAxioms

namespace L4Factoidal.OWL.DS.Floating.Agrees
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary

variable {V Obj Data : Type} {D : DatatypeMap V}
  {e : Format → Value → V} {r : Numeric.RealValue → V} (laws : Agrees D e r)
  {v : Vocabulary D} (I : Interpretation v Obj Data)
  {f : Format} {a b : WfLiteral}

include laws

/-- Equal according to XSD, yet impossible as two values of the same
functional data property of a single individual. -/
theorem signed_zero_functional (ha : code a = some (f, .finite 0))
    (hb : code b = some (f, .negativeZero)) {p : WfIri}
    (h : I.holds (.functionalDataProperty [] p)) (x : Obj) :
    ¬ (I.dp p x (I.literal a) ∧ I.dp p x (I.literal b)) := by
  rintro ⟨pos, neg⟩
  have eq := (laws.same_value I ha hb).mp (h x _ _ pos neg)
  exact nomatch eq.2

/-- XSD equality of constraining values makes any of the four
bounds interchangeable. This includes the two zero spellings. -/
theorem same_bound {x z : Value}
    (ha : code a = some (f,x)) (hb : code b = some (f,z)) (eq : equal x z)
    {g : WfIri} (hg : Bound g.val) :
    I.facet f.iri g a = I.facet f.iri g b := by
  funext y
  apply propext
  by_cases ty : I.datatype f.iri y
  · obtain ⟨w, hw, rfl⟩ := (laws.datatype_iff I _ _).mp ty
    rw [laws.facet_iff I ha hg w hw, laws.facet_iff I hb hg w hw]
    by_cases nan : w = .nan
    · subst w
      exact iff_of_false (nan_value _ _) (nan_value _ _)
    · exact facet_congr _ eq ((equal_iff _ _).mpr ⟨nan, .inl rfl⟩)
  · have no (l : WfLiteral) : ¬ I.facet f.iri g l y := by
      rintro ⟨_, w, _, hw, eq, _⟩
      exact ty ((I.agrees _ (laws.name f) _).mpr ⟨w, hw, eq⟩)
    exact iff_of_false (no a) (no b)

/-- Although NaN is incomparable, it is identical to itself in OWL. -/
theorem nan_identity (ha : code a = some (f, .nan)) (hb : code b = some (f, .nan)) :
    I.literal a = I.literal b ∧ ¬ equal .nan .nan :=
  ⟨(laws.same_value I ha hb).mpr ⟨rfl, rfl⟩, by decide⟩

theorem nan_excludes_all (ha : code a = some (f, .nan))
    {g : WfIri} (hg : Bound g.val) (y : Data) : ¬ I.facet f.iri g a y := by
  intro hit
  have ty : I.datatype f.iri y := by
    obtain ⟨_, x, _, hx, eq, _⟩ := hit
    exact (I.agrees _ (laws.name f) _).mpr ⟨x, hx, eq⟩
  obtain ⟨x, hx, rfl⟩ := (laws.datatype_iff I _ _).mp ty
  exact nan_bound g x ((laws.facet_iff I ha hg x hx).mp hit)

#print axioms signed_zero_functional
#print axioms same_bound
#print axioms nan_identity
#print axioms nan_excludes_all

end L4Factoidal.OWL.DS.Floating.Agrees
