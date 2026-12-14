/-
Combining datatype maps for OWL 2 Direct Semantics §2.1.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/#Vocabulary
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Datatype_Maps

The sum models families whose carriers are disjoint. Datatypes that
share values, such as xsd:integer and xsd:decimal, must be combined
within a single component first. A facet IRI can occur on both sides.
-/
import L4Factoidal.OWL.DirectData

namespace L4Factoidal.OWL.DS.DatatypeMap
open L4Factoidal.RDF

variable {A B C : Type}

/-- A faithful inclusion preserves and reflects value identity. It
extends neither a component's value spaces nor its lexical or facet
spaces at any datatype name already present in the component. -/
structure Embedding (D : DatatypeMap A) (E : DatatypeMap B) (e : A → B) : Prop where
  injective : ∀ {x y}, e x = e y → x = y
  name : ∀ {t}, D.names t → E.names t
  space : ∀ {t}, D.names t → ∀ v, E.space t v ↔ ∃ x, D.space t x ∧ e x = v
  lexical : ∀ {t}, D.names t → ∀ s, E.lexical t s = (D.lexical t s).map e
  facetSpace : ∀ {t}, D.names t → ∀ g v,
    E.facetSpace t g v ↔ ∃ b, D.facetSpace t g b ∧ e b = v
  facet : ∀ g b x, E.facet g (e b) (e x) ↔ D.facet g b x

namespace Embedding
variable {D : DatatypeMap A} {E : DatatypeMap B} {F : DatatypeMap C}
    {e : A → B} {f : B → C} (H : Embedding D E e) {t : WfIri}

include H

theorem space_apply (ht : D.names t) (a : A) : E.space t (e a) ↔ D.space t a := by
  rw [H.space ht]
  refine ⟨?_, fun ha => ⟨a, ha, rfl⟩⟩
  rintro ⟨x, hx, eq⟩
  exact H.injective eq ▸ hx

theorem facetSpace_apply (ht : D.names t) (g : WfIri) (b : A) :
    E.facetSpace t g (e b) ↔ D.facetSpace t g b := by
  rw [H.facetSpace ht]
  refine ⟨?_, fun hb => ⟨b, hb, rfl⟩⟩
  rintro ⟨x, hx, eq⟩
  exact H.injective eq ▸ hx

theorem facetExtension (ht : D.names t) (g : WfIri) (b : A) (v : B) :
    E.facetExtension t g (e b) v ↔ ∃ x, D.facetExtension t g b x ∧ e x = v := by
  unfold DatatypeMap.facetExtension
  rw [H.space ht]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, cut⟩
    exact ⟨x, ⟨hx, (H.facet ..).mp cut⟩, rfl⟩
  · rintro ⟨x, ⟨hx, cut⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, (H.facet ..).mpr cut⟩

theorem lexicalSpace (ht : D.names t) (s : String) :
    E.lexicalSpace t s ↔ D.lexicalSpace t s := by
  unfold DatatypeMap.lexicalSpace
  rw [H.lexical ht]
  cases D.lexical t s <;> simp

theorem value {l : WfLiteral} (ht : D.names (literalTerm l).1) :
    E.value l = (D.value l).map e := by
  unfold DatatypeMap.value
  split <;> simp [H.lexical ht]

theorem trans (G : Embedding E F f) : Embedding D F (f ∘ e) where
  injective eq := H.injective (G.injective eq)
  name ht := G.name (H.name ht)
  space ht v := by
    rw [G.space (H.name ht)]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (H.space ht b).mp hb
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, (H.space_apply ht a).mpr ha, rfl⟩
  lexical ht s := by rw [G.lexical (H.name ht), H.lexical ht, Option.map_map]
  facetSpace ht g v := by
    rw [G.facetSpace (H.name ht)]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (H.facetSpace ht g b).mp hb
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, (H.facetSpace_apply ht g a).mpr ha, rfl⟩
  facet g b x := (G.facet ..).trans (H.facet ..)

end Embedding

variable (D : DatatypeMap A) (F : DatatypeMap B) (h : ∀ t, D.names t → ¬ F.names t)

/-- Combine two disjoint families. A lexical mapping can succeed on
at most one side because lexical membership implies name membership. -/
def disjointSum (h : ∀ t, D.names t → ¬ F.names t) : DatatypeMap (A ⊕ B) where
  names t := D.names t ∨ F.names t
  space t := Sum.elim (D.space t) (F.space t)
  lexical t s := match D.lexical t s with
    | some a => some (.inl a)
    | none => (F.lexical t s).map Sum.inr
  facetSpace t g := Sum.elim (D.facetSpace t g) (F.facetSpace t g)
  facet g b x := match b, x with
    | .inl a, .inl y => D.facet g a y
    | .inr a, .inr y => F.facet g a y
    | _, _ => False
  excludesLiteral p := p.elim D.excludesLiteral F.excludesLiteral
  space_name {t v} := by
    cases v
    · exact fun p => .inl (D.space_name p)
    · exact fun p => .inr (F.space_name p)
  lexical_mem {t s v} p := by
    cases a : D.lexical t s <;> cases b : F.lexical t s
    · simp [a, b] at p
    · simp [a, b] at p
      subst v
      exact F.lexical_mem b
    · simp [a] at p
      subst v
      exact D.lexical_mem a
    · exact False.elim (h t (D.space_name (D.lexical_mem a)) (F.space_name (F.lexical_mem b)))
  facet_name {t g v} := by
    cases v
    · exact fun p => .inl (D.facet_name p)
    · exact fun p => .inr (F.facet_name p)

theorem inl_embedding : Embedding D (disjointSum D F h) Sum.inl where
  injective := Sum.inl.inj
  name ht := .inl ht
  space {t} ht v := by
    cases v <;> simp [disjointSum]
    exact fun hv => h t ht (F.space_name hv)
  lexical {t} ht s := by
    simp only [disjointSum, F.lexical_none (h t ht)]
    cases D.lexical t s <;> rfl
  facetSpace {t} ht g v := by
    cases v <;> simp [disjointSum]
    exact fun hv => h t ht (F.facet_name hv)
  facet _ _ _ := Iff.rfl

theorem inr_embedding : Embedding F (disjointSum D F h) Sum.inr where
  injective := Sum.inr.inj
  name ht := .inr ht
  space {t} ht v := by
    cases v <;> simp [disjointSum]
    exact fun hv => h t (D.space_name hv) ht
  lexical {t} ht s := by
    simp only [disjointSum, D.lexical_none (fun n => h t n ht)]
  facetSpace {t} ht g v := by
    cases v <;> simp [disjointSum]
    exact fun hv => h t (D.facet_name hv) ht
  facet _ _ _ := Iff.rfl

#print axioms Embedding.trans
#print axioms Embedding.facetExtension
#print axioms Embedding.lexicalSpace
#print axioms Embedding.value
#print axioms inl_embedding
#print axioms inr_embedding

end L4Factoidal.OWL.DS.DatatypeMap
