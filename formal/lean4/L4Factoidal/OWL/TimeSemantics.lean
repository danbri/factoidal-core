/-
OWL 2 Structural Specification §4.7, second edition.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Time_Instants
Direct Semantics §§2.1 and 2.2, Tables 3 and 4.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

The two datatypes share a single encoding of seven-property values.
Identity includes the actual offset. Comparison uses the timeline.
-/
import L4Factoidal.OWL.TimeLexical
import L4Factoidal.OWL.TimeOrder
import L4Factoidal.OWL.DirectSemantics

namespace L4Factoidal.OWL.DS.Time
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary

variable {V Obj Data : Type}

noncomputable def fragment (e : Value → V) : DatatypeMap V where
  names t := Instant t.val
  space t v := ∃ x, space t x ∧ e x = v
  lexical t s := (lexical t s).map e
  facetSpace t g v := Bound g.val ∧ ∃ b, space t b ∧ e b = v
  facet g v w := ∃ b x, valid b ∧ valid x ∧ e b = v ∧ e x = w ∧ facet g b x
  excludesLiteral := by decide
  space_name := by
    rintro _ _ ⟨_, h, _⟩
    exact space_name h
  lexical_mem := by
    intro _ _ _ h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨x, lexical_mem hx, rfl⟩
  facet_name := by
    rintro _ _ _ ⟨_, _, h, _⟩
    exact space_name h

structure Agrees (D : DatatypeMap V) (e : Value → V) : Prop where
  name : ∀ {t : WfIri}, Instant t.val → D.names t
  agreement : D.AgreesWith (fragment e)
  injective : ∀ {x y}, valid x → valid y → e x = e y → x = y

namespace Agrees
variable {D : DatatypeMap V} {e : Value → V} (laws : Agrees D e)
  {v : Vocabulary D} (I : Interpretation v Obj Data) {t g : WfIri}
  {l m : WfLiteral} {x y b : Value}

include laws

theorem space_iff (ht : Instant t.val) (w : V) :
    D.space t w ↔ ∃ x, space t x ∧ e x = w := by
  rw [(laws.agreement _ (laws.name ht) ht).1]
  rfl

theorem mem (h : space t x) : D.space t (e x) :=
  (laws.space_iff (space_name h) _).mpr ⟨_, h, rfl⟩

theorem value (h : code l = some x) : D.value l = some (e x) := by
  have ht := space_name (code_mem h)
  obtain ⟨dir, lex⟩ := code_iff.mp h
  rw [DatatypeMap.value, if_pos dir, (laws.agreement _ (laws.name ht) ht).2.1]
  simp [fragment, lex]

theorem literal (h : code l = some x) : I.literal l = I.embed (e x) :=
  I.literal_of_value (laws.value h)

theorem same_value (hx : code l = some x) (hy : code m = some y) :
    I.literal l = I.literal m ↔ x = y := by
  rw [laws.literal I hx, laws.literal I hy]
  have a := code_mem hx
  have b := code_mem hy
  exact ⟨fun eq => laws.injective a.1 b.1 (I.injective (laws.mem a) (laws.mem b) eq),
    fun eq => by rw [eq]⟩

theorem datatype_iff (ht : Instant t.val) (hx : valid x) :
    I.datatype t (I.embed (e x)) ↔ accepts t x.zone := by
  rw [I.agrees _ (laws.name ht)]
  constructor
  · rintro ⟨w, hw, eq⟩
    obtain ⟨y, hy, rfl⟩ := (laws.space_iff ht _).mp hw
    have mem := laws.mem ((space_dateTime x).mpr hx)
    cases laws.injective hy.1 hx (I.injective hw mem eq)
    exact hy.2
  · exact fun h => ⟨_, laws.mem (t := t) ⟨hx, h⟩, rfl⟩

theorem facet_space (hb : space t b) (hg : Bound g.val) :
    D.facetSpace t g (e b) := by
  have ht := space_name hb
  rw [(laws.agreement _ (laws.name ht) ht).2.2.1]
  exact ⟨hg, b, hb, rfl⟩

theorem facet_iff (val : code l = some b) (hb : space t b) (hg : Bound g.val)
    (hx : space t x) : I.facet t g l (I.embed (e x)) ↔ facet g b x := by
  have ht := space_name hb
  have ext := (laws.agreement _ (laws.name ht) ht).2.2.2 _ _ (laws.facet_space hb hg)
  constructor
  · rintro ⟨a, z, ha, hz, eq, test⟩
    cases Option.some.inj (ha.symm.trans (laws.value val))
    cases I.injective hz (laws.mem hx) eq
    have p : D.facetExtension t g (e b) (e x) := ⟨hz, test⟩
    rw [ext] at p
    obtain ⟨c, y, hc, hy, cb, yx, h⟩ := p.2
    cases laws.injective hc hb.1 cb
    cases laws.injective hy hx.1 yx
    exact h
  · intro h
    have p : D.facetExtension t g (e b) (e x) := by
      rw [ext]
      exact ⟨⟨x, hx, rfl⟩, b, x, hb.1, hx.1, rfl, rfl, h⟩
    exact ⟨_, _, laws.value val, laws.mem hx, rfl, p.2⟩

end Agrees

#print axioms Agrees.same_value
#print axioms Agrees.datatype_iff
#print axioms Agrees.facet_iff

end L4Factoidal.OWL.DS.Time
