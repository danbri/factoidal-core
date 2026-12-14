/-
Transport of OWL 2 datatype laws along embeddings of datatype maps.
Structural Specification §§4.1–4.4, Direct Semantics §2.1.

The extension may contain new datatypes. Each previously named datatype
keeps exactly the image of its old space and its old lexical mapping.
No assumption is made that the embedding exhausts the new carrier.
-/
import L4Factoidal.OWL.PrimitiveMap
import L4Factoidal.OWL.DatatypeSum
import L4Factoidal.OWL.NumericEmbedding

namespace L4Factoidal.OWL
open L4Factoidal.RDF DS

variable {A B : Type} {D : DatatypeMap A} {E : DatatypeMap B} {e : A → B}

namespace BooleanSemantics

private theorem fragment_embedding (b : Bool → A) (i : ∀ {x y}, e x = e y → x = y) :
    (fragment b).Embedding (fragment (e ∘ b)) e where
  injective := i
  name ht := ht
  space := by
    intro t ht v
    change t = xsdBoolean at ht
    subst t
    simp [fragment, Function.comp]
  lexical := by
    intro t ht s
    change t = xsdBoolean at ht
    subst t
    simp [fragment, Function.comp, Option.map_map]
  facetSpace := by
    intro t _ g v
    simp [fragment]
  facet _ _ _ := Iff.rfl

theorem Agrees.lift {b : Bool → A} (laws : Agrees D b) (h : DatatypeMap.Embedding D E e) :
    Agrees E (e ∘ b) where
  injective eq := laws.injective (h.injective eq)
  name := h.name laws.name
  agreement := h.transfer (fragment_embedding b h.injective) laws.agreement (by
    intro t ht
    change t = xsdBoolean at ht
    subst t
    exact ⟨laws.name, rfl⟩)

end BooleanSemantics

namespace DS

/-- The empty string belongs to both spaces. Thus both names are
necessarily present in every map that satisfies the string laws. -/
theorem Strings.Laws.name (s : Strings.Laws D) {t : WfIri}
    (ht : t = xsdString ∨ t = rdfPlainLiteral) : D.names t := by
  have empty : Strings.Space s.tags t (.text "") := by
    rcases ht with rfl | rfl
    · exact Strings.Space.string_iff.mpr ⟨"", by decide, rfl⟩
    · exact Strings.Space.text (by decide)
  exact D.space_name ((s.space ht).mpr ⟨_, empty, rfl⟩)

def Strings.Laws.lift (s : Strings.Laws D) (h : DatatypeMap.Embedding D E e) :
    Strings.Laws E where
  tags := s.tags
  encode := e ∘ s.encode
  injective hx hy eq := s.injective hx hy (h.injective eq)
  lexical := by
    intro t form v ht
    rw [h.lexical (s.name ht), Option.map_eq_some_iff]
    simp only [s.lexical ht]
    exact (DatatypeMap.image_comp _ _ _ _).symm
  space := by
    intro t v ht
    rw [h.space (s.name ht)]
    simp only [s.space ht]
    exact (DatatypeMap.image_comp _ _ _ _).symm

theorem Primitive.Disjoint.lift (d : Primitive.Disjoint D) (h : DatatypeMap.Embedding D E e) :
    Primitive.Disjoint E where
  name ht := h.name (d.name ht)
  apart := by
    intro t u a b ht hu ne v hv hw
    obtain ⟨x, hx, rfl⟩ := (h.space (d.name ht) v).mp hv
    exact d.apart ht hu ne x hx ((h.space_apply (d.name hu) x).mp hw)
  strings := d.strings.elim fun s => ⟨s.lift h⟩
  numbers := d.numbers.elim fun _ n => ⟨_, n.lift h⟩
  booleans := d.booleans.elim fun _ b => ⟨_, b.lift h⟩

#print axioms BooleanSemantics.Agrees.lift
#print axioms Strings.Laws.lift
#print axioms Primitive.Disjoint.lift

end DS
end L4Factoidal.OWL
