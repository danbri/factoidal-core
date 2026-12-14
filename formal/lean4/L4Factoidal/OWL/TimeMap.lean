/-
OWL 2 Structural Specification §§4.1, 4.2, 4.3, 4.4 and 4.7.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Datatype_Maps

Adjoin the time family to the earlier partial map. A disjoint sum
keeps it separate from the other families. The overlap between
dateTime and dateTimeStamp is internal to this component.
-/
import L4Factoidal.OWL.TimeEmbedding
import L4Factoidal.OWL.TimeSemantics

namespace L4Factoidal.OWL.DS.Time
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary

variable {A B : Type} {D : DatatypeMap A} {E : DatatypeMap B} {i : A → B}

private theorem fragment_embedding (e : Value → A) (inj : ∀ {x y}, i x = i y → x = y) :
    (fragment e).Embedding (fragment (i ∘ e)) i where
  injective := inj
  name h := h
  space := by
    intro t _ v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  lexical := by intros; simp [fragment]
  facetSpace := by
    intro t _ g v
    constructor
    · rintro ⟨hg, x, hx, rfl⟩
      exact ⟨_, ⟨hg, x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨hg, x, hx, rfl⟩, rfl⟩
      exact ⟨hg, x, hx, rfl⟩
  facet := by
    intro g b x
    have eq (v w : A) : i v = i w ↔ v = w := ⟨fun h => inj h, congrArg i⟩
    simp [fragment, eq]

theorem Agrees.lift {e : Value → A} (laws : Agrees D e) (h : D.Embedding E i) :
    Agrees E (i ∘ e) where
  name hx := h.name (laws.name hx)
  agreement := h.transfer (fragment_embedding e h.injective) laws.agreement
    (fun _ ht => ⟨laws.name ht, ht⟩)
  injective hx hy eq := laws.injective hx hy (h.injective eq)

abbrev Domain := Floating.Domain ⊕ Value
def encode : Value → Domain := Sum.inr

variable (T : Strings.Tags) (R : Floating.Rule)

noncomputable def combined : DatatypeMap Domain :=
  (Floating.combined T R).disjointSum (fragment id) (Floating.combined_not_instant T R)

theorem names (t : WfIri) :
    (combined T R).names t ↔ (Floating.combined T R).names t ∨ Instant t.val := Iff.rfl

theorem standard (t : WfIri) (ht : (combined T R).names t) : Struct.DL.StandardDatatype t := by
  rcases (names T R t).mp ht with h | h
  · exact Floating.combined_standard T R t h
  · rcases h with dt | ts
    · rw [show t = dateTime from Subtype.ext dt]
      decide
    · rw [show t = dateTimeStamp from Subtype.ext ts]
      decide

theorem primitive_agreement : Primitive.Disjoint (combined T R) :=
  (Floating.primitive_agreement T R).lift
    (DatatypeMap.inl_embedding _ _ (Floating.combined_not_instant T R))

theorem time_agreement : Agrees (combined T R) encode :=
  have own : Agrees (fragment id) id :=
    ⟨fun h => h, fun _ _ _ => ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩, fun _ _ eq => eq⟩
  own.lift (DatatypeMap.inr_embedding _ _ (Floating.combined_not_instant T R))

noncomputable abbrev witness : DatatypeMap Domain := combined T Floating.reference

theorem agrees : Agrees (witness T) encode := time_agreement T Floating.reference

theorem floating_agreement :
    Floating.Agrees (witness T) (fun f => Sum.inl ∘ Floating.encode f) (Sum.inl ∘ Floating.real) :=
  (Floating.agrees T).lift (DatatypeMap.inl_embedding _ _ (Floating.not_instant T))

#print axioms Agrees.lift
#print axioms standard
#print axioms primitive_agreement
#print axioms time_agreement
#print axioms floating_agreement

end L4Factoidal.OWL.DS.Time
