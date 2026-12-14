/-
OWL 2 Structural Specification §4.3 and XSD 1.1 Part 2 §4.3.4 and
Appendix G. This projection of the string datatype requires the
pattern facet on the forms specified in PatternForm. A larger map may
also support all other legal XSD patterns. Conformance to the complete
XSD grammar does not follow from these laws.
-/
import L4Factoidal.OWL.PatternForm
import L4Factoidal.OWL.DirectSemantics

namespace L4Factoidal.OWL.DS.Pattern
open L4Factoidal.RDF

def iri : WfIri := ⟨"http://www.w3.org/2001/XMLSchema#pattern", rfl⟩

variable {V : Type}

def bound (e : Strings.Value → V) (p : Form) : V := e (.text (String.ofList p.render))

def arguments (e : Strings.Value → V) (t g : WfIri) (w : V) : Prop :=
  t = xsdString ∧ g = iri ∧ ∃ p : Form, p.legal ∧ bound e p = w

def test (e : Strings.Value → V) (g : WfIri) (b x : V) : Prop :=
  g = iri ∧ ∃ (p : Form) (s : String), p.legal ∧ Strings.Text s ∧
    bound e p = b ∧ e (.text s) = x ∧ p.language s.toList

structure Laws (D : DatatypeMap V) where
  strings : Strings.Laws D
  allowed : ∀ {p : Form}, p.legal → D.facetSpace xsdString iri (bound strings.encode p)
  facet : ∀ {p : Form} {s : String}, p.legal → Strings.Text s →
    (D.facet iri (bound strings.encode p) (strings.encode (.text s)) ↔ p.language s.toList)

theorem test_iff (e : Strings.Value → V) (inj : ∀ {x y}, e x = e y → x = y)
    {p : Form} {s : String} (hp : p.legal) (hs : Strings.Text s) :
    test e iri (bound e p) (e (.text s)) ↔ p.language s.toList := by
  constructor
  · rintro ⟨_, q, w, hq, _, same, eq, mem⟩
    have words := congrArg String.toList (Strings.Value.text.inj (inj same))
    simp only [String.toList_ofList] at words
    cases Form.injective hq hp words
    cases Strings.Value.text.inj (inj eq)
    exact mem
  · exact fun h => ⟨rfl, p, s, hp, hs, rfl, rfl, h⟩

namespace Laws
variable {D : DatatypeMap V} (laws : Laws D) {Obj Data : Type}
  {v : Vocabulary D} (I : Interpretation v Obj Data) {p : Form} {s : String}

theorem literal (hp : p.legal) :
    D.value (Literal.string (String.ofList p.render)) = some (bound laws.strings.encode p) :=
  laws.strings.value_string (Form.text hp)

theorem in_space (hs : Strings.Text s) :
    D.space xsdString (laws.strings.encode (.text s)) :=
  (laws.strings.space (.inl rfl)).mpr ⟨_, Strings.Space.string_iff.mpr ⟨_, hs, rfl⟩, rfl⟩

theorem facet_iff (hp : p.legal) (hs : Strings.Text s) :
    I.facet xsdString iri (Literal.string (String.ofList p.render))
      (I.embed (laws.strings.encode (.text s))) ↔ p.language s.toList := by
  constructor
  · rintro ⟨b, x, hb, hx, eq, h⟩
    cases Option.some.inj (hb.symm.trans (laws.literal hp))
    cases I.injective hx (laws.in_space hs) eq
    exact (laws.facet hp hs).mp h
  · exact fun h => ⟨_, _, laws.literal hp, laws.in_space hs, rfl, (laws.facet hp hs).mpr h⟩

theorem extension (hp : p.legal) (y : Data) :
    I.facet xsdString iri (Literal.string (String.ofList p.render)) y ↔
      ∃ s : String, Strings.Text s ∧ p.language s.toList ∧ I.embed (laws.strings.encode (.text s)) = y := by
  constructor
  · rintro ⟨b, x, hb, hx, rfl, h⟩
    cases Option.some.inj (hb.symm.trans (laws.literal hp))
    obtain ⟨u, hu, rfl⟩ := (laws.strings.space (.inl rfl)).mp hx
    obtain ⟨s, hs, rfl⟩ := Strings.Space.string_iff.mp hu
    exact ⟨s, hs, (laws.facet hp hs).mp h, rfl⟩
  · rintro ⟨s, hs, mem, rfl⟩
    exact (laws.facet_iff I hp hs).mpr mem

end Laws
#print axioms test_iff
#print axioms Laws.facet_iff
#print axioms Laws.extension

end L4Factoidal.OWL.DS.Pattern
