/-
OWL 2 Direct Semantics §2.1. A datatype family may be transported
to a larger value domain while preserving its complete meaning,
including the extensions of admitted constraining facets.
-/
import L4Factoidal.OWL.DatatypeSum
import L4Factoidal.OWL.NumericSemantics

namespace L4Factoidal.OWL.DS
variable {A B : Type} {D : DatatypeMap A} {E : DatatypeMap B} {e : A → B}

theorem DatatypeMap.Embedding.transfer {S : DatatypeMap A} {T : DatatypeMap B}
    (h : D.Embedding E e) (k : S.Embedding T e)
    (a : D.AgreesWith S) (names : ∀ t, T.names t → D.names t ∧ S.names t) :
    E.AgreesWith T := by
  intro t _ tt
  obtain ⟨dt, st⟩ := names t tt
  have eq := a t dt st
  have sp : E.space t = T.space t := by
    funext v
    apply propext
    rw [h.space dt, k.space st, eq.1]
  have fs : E.facetSpace t = T.facetSpace t := by
    funext g v
    apply propext
    rw [h.facetSpace dt, k.facetSpace st, eq.2.2.1]
  refine ⟨sp, ?_, fs, ?_⟩
  · funext s
    rw [h.lexical dt, k.lexical st, eq.2.1]
  · intro g b hb
    obtain ⟨z, hz, rfl⟩ := (h.facetSpace dt _ _).mp hb
    funext v
    apply propext
    unfold DatatypeMap.facetExtension
    rw [← sp]
    by_cases y : E.space t v
    · obtain ⟨x, hx, rfl⟩ := (h.space dt _).mp y
      have orig := congrFun (eq.2.2.2 _ _ hz) x
      have hx' : S.space t x := eq.1 ▸ hx
      rw [h.facet, k.facet, and_iff_right y, and_iff_right y]
      simpa only [DatatypeMap.facetExtension, hx, hx', true_and] using Iff.of_eq orig
    · simp [y]

theorem DatatypeMap.image_comp {X : Type} (P : X → Prop) (r : X → A) (i : A → B) (v : B) :
    (∃ x, P x ∧ (i ∘ r) x = v) ↔ ∃ a, (∃ x, P x ∧ r x = a) ∧ i a = v := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩

namespace Numeric

private theorem fragment_embedding (r : RealValue → A) (i : ∀ {x y}, e x = e y → x = y) :
    (fragment r).Embedding (fragment (e ∘ r)) e where
  injective := i
  name h := h
  space := by
    intro t _ v
    exact DatatypeMap.image_comp _ r e v
  lexical := by
    intro t _ s
    simp [fragment, Option.map_map, Function.comp]
    rfl
  facetSpace := by
    intro t _ g v
    exact DatatypeMap.image_comp _ r e v
  facet := by
    intro g b x
    have inj (v w : A) : e v = e w ↔ v = w := ⟨fun h => i h, congrArg e⟩
    simp [fragment, Function.comp, inj]

theorem Agrees.lift {r : RealValue → A} (laws : Agrees D r)
    (h : D.Embedding E e) : Agrees E (e ∘ r) where
  injective eq := laws.injective (h.injective eq)
  name t := h.name (laws.name t)
  agreement := h.transfer (fragment_embedding r h.injective) laws.agreement
    (fun _ t => ⟨laws.name t, t⟩)

end Numeric

#print axioms DatatypeMap.Embedding.transfer
#print axioms Numeric.Agrees.lift
end L4Factoidal.OWL.DS
