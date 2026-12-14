/-
OWL 2 Structural Specification §4.2 and Direct Semantics §§2.1–2.2.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Floating-Point_Numbers
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

A floating datatype map for a supplied rule, then the hypotheses used
for reasoning with the reference rule. Comparisons are local to a format.
The Agrees hypotheses require the encoded values of both formats
and owl:real to occupy pairwise disjoint spaces.
-/
import L4Factoidal.OWL.FloatingMapping
import L4Factoidal.OWL.NumericSemantics

namespace L4Factoidal.OWL.DS.Floating
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary

variable {V Obj Data : Type}

noncomputable def fragment (R : Rule) (e : Format → Value → V) : DatatypeMap V where
  names dt := ∃ f, format dt = some f
  space dt v := ∃ f x, format dt = some f ∧ space f x ∧ e f x = v
  lexical dt s := (format dt).bind fun f => (R.lexical f s).map (e f)
  facetSpace dt g v := Bound g.val ∧ ∃ f x, format dt = some f ∧ space f x ∧ e f x = v
  facet g v w := ∃ f b x, space f b ∧ space f x ∧
    e f b = v ∧ e f x = w ∧ facet g b x
  excludesLiteral := by
    rintro ⟨f, h⟩
    rw [show format rdfsLiteral = none by decide] at h
    contradiction
  space_name := by
    rintro _ _ ⟨f, _, h, _⟩
    exact ⟨f, h⟩
  lexical_mem := by
    intro dt s v h
    obtain ⟨f, hf, hm⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hm
    exact ⟨f, x, hf, R.lexical_mem f hx, rfl⟩
  facet_name := by
    rintro _ _ _ ⟨_, f, _, h, _⟩
    exact ⟨f, h⟩

/-- A projection of agreement. The hypothesis about real numbers excludes
both formats, including the special values, from the entire real family.
Only valid floating values need an injective encoding. -/
structure Agrees (D : DatatypeMap V) (e : Format → Value → V)
    (r : Numeric.RealValue → V) : Prop where
  real : Numeric.Agrees D r
  name : ∀ f : Format, D.names f.iri
  agreement : D.AgreesWith (fragment reference e)
  injective : ∀ {f g x y}, space f x → space g y → e f x = e g y → f = g ∧ x = y
  separate : ∀ {f x}, space f x → ∀ z, e f x ≠ r z

namespace Agrees
variable {D : DatatypeMap V} {e : Format → Value → V} {r : Numeric.RealValue → V}
  (laws : Agrees D e r) {v : Vocabulary D} (I : Interpretation v Obj Data)

include laws

theorem space_iff (f : Format) (a : V) :
    D.space f.iri a ↔ ∃ x, space f x ∧ e f x = a := by
  rw [(laws.agreement _ (laws.name f) ⟨_, format_iri f⟩).1]
  simp [fragment]

theorem mem {f : Format} {x : Value} (h : space f x) : D.space f.iri (e f x) :=
  (laws.space_iff f _).mpr ⟨x, h, rfl⟩

theorem value {l : WfLiteral} {f : Format} {x : Value} (h : code l = some (f,x)) :
    D.value l = some (e f x) := by
  obtain ⟨dir, dt, lex⟩ := code_iff.mp h
  rw [DatatypeMap.value, if_pos dir, dt, (laws.agreement _ (laws.name f) ⟨_, format_iri f⟩).2.1]
  simp [fragment, lex]

theorem literal {l : WfLiteral} {f : Format} {x : Value} (h : code l = some (f,x)) :
    I.literal l = I.embed (e f x) := I.literal_of_value (laws.value h)

theorem same_value {a b : WfLiteral} {f g : Format} {x y : Value}
    (ha : code a = some (f,x)) (hb : code b = some (g,y)) :
    I.literal a = I.literal b ↔ f = g ∧ x = y := by
  rw [laws.literal I ha, laws.literal I hb]
  have h := code_mem ha
  have k := code_mem hb
  exact ⟨fun eq => laws.injective h k (I.injective (laws.mem h) (laws.mem k) eq),
    fun ⟨fg, xy⟩ => by rw [fg, xy]⟩

theorem outside_real {l : WfLiteral} {f : Format} {x : Value} (h : code l = some (f,x)) :
    ¬ I.datatype Numeric.realIRI (I.literal l) := by
  have t : RealFamily Numeric.realIRI.val := by decide
  rw [laws.literal I h, I.agrees _ (laws.real.name t)]
  rintro ⟨z, hz, eq⟩
  obtain ⟨y, _, rfl⟩ := (laws.real.space_iff t z).mp hz
  exact laws.separate (code_mem h) y (I.injective (laws.mem (code_mem h)) hz eq.symm)

theorem datatype_iff (f : Format) (y : Data) :
    I.datatype f.iri y ↔ ∃ x, space f x ∧ I.embed (e f x) = y := by
  rw [I.agrees _ (laws.name f)]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (laws.space_iff f v).mp hv
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, laws.mem hx, rfl⟩

theorem facet_space {f : Format} {b : Value} {g : WfIri}
    (hb : space f b) (hg : Bound g.val) : D.facetSpace f.iri g (e f b) := by
  rw [(laws.agreement _ (laws.name f) ⟨_, format_iri f⟩).2.2.1]
  exact ⟨hg, f, b, format_iri f, hb, rfl⟩

theorem facet_iff {f : Format} {b : Value} {l : WfLiteral} {g : WfIri}
    (val : code l = some (f,b)) (hg : Bound g.val) (x : Value) (hx : space f x) :
    I.facet f.iri g l (I.embed (e f x)) ↔ facet g b x := by
  have hb := code_mem val
  have ag := laws.agreement _ (laws.name f) ⟨_, format_iri f⟩
  have ext := ag.2.2.2 _ _ (laws.facet_space hb hg)
  constructor
  · rintro ⟨a, z, ha, hz, eq, test⟩
    cases Option.some.inj (ha.symm.trans (laws.value val))
    cases I.injective hz (laws.mem hx) eq
    have p : D.facetExtension f.iri g (e f b) (e f x) := ⟨hz, test⟩
    rw [ext] at p
    obtain ⟨u, c, y, hc, hy, cb, yx, h⟩ := p.2
    obtain ⟨rfl, rfl⟩ := laws.injective hc hb cb
    cases (laws.injective hy hx yx).2
    exact h
  · intro h
    have p : D.facetExtension f.iri g (e f b) (e f x) := by
      rw [ext]
      exact ⟨⟨f, x, format_iri f, hx, rfl⟩, f, b, x, hb, hx, rfl, rfl, h⟩
    exact ⟨_, _, laws.value val, laws.mem hx, rfl, p.2⟩

end Agrees

#print axioms Agrees.same_value
#print axioms Agrees.outside_real
#print axioms Agrees.datatype_iff
#print axioms Agrees.facet_iff

end L4Factoidal.OWL.DS.Floating
