/-
A common OWL 2 §4 interpretation of the real, floating, Boolean and
text families. Only the lexical and value spaces of the two text
datatypes are covered. The choice of language-tag grammar remains a
parameter. No implementation or finiteness restriction is used.
-/
import L4Factoidal.OWL.FloatingSemantics
import L4Factoidal.OWL.PrimitiveEmbedding

namespace L4Factoidal.OWL.DS.Floating
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary

variable {A B : Type} {D : DatatypeMap A} {E : DatatypeMap B} {i : A → B}

private theorem fragment_embedding (R : Rule) (e : Format → Value → A)
    (inj : ∀ {x y}, i x = i y → x = y) :
    (fragment R e).Embedding (fragment R fun f => i ∘ e f) i where
  injective := inj
  name h := h
  space := by
    intro t _ v
    constructor
    · rintro ⟨f, x, ht, hx, rfl⟩
      exact ⟨_, ⟨f, x, ht, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨f, x, ht, hx, rfl⟩, rfl⟩
      exact ⟨f, x, ht, hx, rfl⟩
  lexical := by
    intro t _ s
    cases h : format t <;> simp [fragment, h]
  facetSpace := by
    intro t _ g v
    constructor
    · rintro ⟨hg, f, x, ht, hx, rfl⟩
      exact ⟨_, ⟨hg, f, x, ht, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨hg, f, x, ht, hx, rfl⟩, rfl⟩
      exact ⟨hg, f, x, ht, hx, rfl⟩
  facet := by
    intro g b x
    have eq (v w : A) : i v = i w ↔ v = w := ⟨fun h => inj h, congrArg i⟩
    simp [fragment, eq]

theorem Agrees.lift {e : Format → Value → A} {r : Numeric.RealValue → A}
    (laws : Agrees D e r) (h : D.Embedding E i) :
    Agrees E (fun f => i ∘ e f) (i ∘ r) where
  real := laws.real.lift h
  name f := h.name (laws.name f)
  agreement := by
    apply h.transfer (fragment_embedding reference e h.injective) laws.agreement
    rintro dt ⟨f, hf⟩
    cases format_eq_some.mp hf
    exact ⟨laws.name f, f, hf⟩
  injective a b eq := laws.injective a b (h.injective eq)
  separate a z eq := laws.separate a z (h.injective eq)

abbrev Domain := Primitive.Value ⊕ (Format × Value)

def encode (f : Format) (x : Value) : Domain := .inr (f,x)
def real (x : Numeric.RealValue) : Domain := .inl (Primitive.number x)

private noncomputable abbrev binary (R : Rule) := fragment R Prod.mk

variable (T : Strings.Tags)

private theorem distinct (R : Rule) (t : WfIri) (ht : (Primitive.witness T).names t) :
    ¬ (binary R).names t := by
  rintro ⟨f, hf⟩
  cases format_eq_some.mp hf
  obtain ⟨k, hk⟩ := ht
  have n : Primitive.kind f.iri = none := by cases f <;> decide
  rw [n] at hk
  contradiction

/-- The map construction accepts any rounding rule. -/
noncomputable def combined (R : Rule) : DatatypeMap Domain :=
  (Primitive.witness T).disjointSum (binary R) (distinct T R)

theorem primitive_agreement (R : Rule) : Primitive.Disjoint (combined T R) :=
  (Primitive.disjoint T).lift (DatatypeMap.inl_embedding _ _ (distinct T R))

theorem names (R : Rule) (t : WfIri) :
    (combined T R).names t ↔ (∃ k, Primitive.kind t = some k) ∨ (∃ f, format t = some f) :=
  Iff.rfl

/-- The same map meets all the current datatype hypotheses of the
structural reasoning clients when using XSD's reference rule. -/
noncomputable abbrev witness : DatatypeMap Domain := combined T reference

theorem agrees : Agrees (witness T) encode real where
  real := (Primitive.numeric_agreement T).lift (DatatypeMap.inl_embedding _ _ (distinct T reference))
  name f := .inr ⟨_, format_iri f⟩
  agreement :=
    (DatatypeMap.inr_embedding _ _ (distinct T reference)).transfer
      (fragment_embedding reference Prod.mk Sum.inr.inj)
      (fun _ _ _ => ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩) (fun _ h => ⟨h, h⟩)
  injective _ _ eq := Prod.mk.inj (Sum.inr.inj eq)
  separate _ _ eq := nomatch eq

/-- Varying the rounding rule cannot change which data values exist,
which tests are available, or which strings are well formed. Only
the lexical mapping of some forms can change. -/
theorem same_spaces (R S : Rule) :
    (combined T R).names = (combined T S).names ∧
    (combined T R).space = (combined T S).space ∧
    (combined T R).facetSpace = (combined T S).facetSpace ∧
    (combined T R).facet = (combined T S).facet ∧
    (combined T R).lexicalSpace = (combined T S).lexicalSpace := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  funext t s
  apply propext
  by_cases p : (Primitive.witness T).names t
  · unfold combined
    rw [(DatatypeMap.inl_embedding _ _ (distinct T R)).lexicalSpace p,
        (DatatypeMap.inl_embedding _ _ (distinct T S)).lexicalSpace p]
  cases ht : format t with
  | none =>
    have missing (X : Rule) : ¬ (combined T X).names t := by
      rintro (a | ⟨f, h⟩)
      · exact p a
      · rw [ht] at h
        contradiction
    simp [DatatypeMap.lexicalSpace, (combined T R).lexical_none (missing R),
      (combined T S).lexical_none (missing S)]
  | some f =>
    have localForm (X : Rule) :
        (combined T X).lexicalSpace t s ↔ ∃ i, Form s.toList i := by
      have n : (binary X).names t := ⟨f, ht⟩
      unfold combined
      rw [(DatatypeMap.inr_embedding _ _ (distinct T X)).lexicalSpace n,
        ← X.domain f s]
      unfold DatatypeMap.lexicalSpace
      change (∃ v, ((format t).bind fun u => (X.lexical u s).map (Prod.mk u)) = some v) ↔ _
      rw [ht, Option.bind_some]
      cases X.lexical f s <;> simp
    rw [localForm, localForm]

theorem lexical (R : Rule) (f : Format) (s : String) :
    (combined T R).lexical f.iri s = (R.lexical f s).map (encode f) := by
  have n : (binary R).names f.iri := ⟨f, format_iri f⟩
  unfold combined
  rw [(DatatypeMap.inr_embedding _ _ (distinct T R)).lexical n]
  simp [binary, fragment]
  rfl

/-- XSD prescribes the sign of lexical zero for either precision,
independently of latitude on rounding other decimal inputs. -/
theorem lexical_zero (R : Rule) (f : Format) {s : String} {sign : Bool}
    (h : Form s.toList (.number 0 sign)) :
    (combined T R).lexical f.iri s = some (encode f (signed 0 sign)) := by
  rw [lexical, Rule.lexical, parse_iff.mpr h, Option.map_some, Rule.interpret, R.zero]
  rfl

#print axioms same_spaces
#print axioms lexical_zero

#print axioms Agrees.lift
#print axioms primitive_agreement
#print axioms agrees

end L4Factoidal.OWL.DS.Floating
