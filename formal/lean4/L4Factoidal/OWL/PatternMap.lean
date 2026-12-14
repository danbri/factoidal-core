/-
The xsd:string pattern extension coexists with the other datatype
laws in OWL 2 Structural Specification §§4.1–4.4 and 4.7.
-/
import L4Factoidal.OWL.TimeMap

namespace L4Factoidal.OWL.DS
open L4Factoidal.RDF

namespace Pattern
variable {A B : Type} {D : DatatypeMap A} {F : DatatypeMap B} {e : A → B}

def Laws.lift (s : Laws D) (h : D.Embedding F e) : Laws F where
  strings := s.strings.lift h
  allowed hp := (h.facetSpace_apply (s.strings.name (.inl rfl)) _ _).mpr (s.allowed hp)
  facet hp hs := (h.facet _ _ _).trans (s.facet hp hs)

end Pattern

variable (T : Strings.Tags) (R : Floating.Rule)

noncomputable def Floating.pattern_laws : Pattern.Laws (Floating.combined T R) := by
  unfold Floating.combined
  exact (Primitive.pattern_laws T).lift (DatatypeMap.inl_embedding _ _ _)

noncomputable def Time.combined_pattern_laws : Pattern.Laws (Time.combined T R) :=
  (Floating.pattern_laws T R).lift (DatatypeMap.inl_embedding _ _ (Floating.combined_not_instant T R))

noncomputable def Time.pattern_laws : Pattern.Laws (Time.witness T) :=
  Time.combined_pattern_laws T Floating.reference

#print axioms Pattern.Laws.lift
#print axioms Time.pattern_laws

end L4Factoidal.OWL.DS
