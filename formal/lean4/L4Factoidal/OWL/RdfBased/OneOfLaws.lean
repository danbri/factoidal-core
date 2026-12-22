/-
OWL 2 RDF-Based Semantics (2012), Tables 5.5, 5.8, 5.9 and 5.13.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Compare the denotations of enumeration members. Neither an order of
class members nor distinct interpretations of different names is assumed.
-/
import L4Factoidal.OWL.RdfBased.BooleanLaws
import L4Factoidal.OWL.RdfBased.SemanticTables

namespace L4Factoidal.OWL.RdfBased.OneOfLaws
open L4Factoidal.RDF RL BooleanLaws

/-- Table 5.5 gives both directions of the membership condition
for every sequence reading of the asserted enumeration. -/
structure Enumeration (i : RDF.Interp) (z : i.idom) (es : List i.idom) : Prop where
  typed : icext i z (i.iIri RDFS.rdfsClass)
  member : ∀ x, icext i x z ↔ x ∈ es

variable {i : RDF.Interp} {p : Parameters i} {a b s q : i.idom} {es fs : List i.idom}

theorem enumeration (h : BooleanTables i) (seq : SeqIs i s es)
    (edge : i.iext (i.iIri owlOneOf) a s) : Enumeration i a es := by
  obtain ⟨typed,ext⟩ := (h.oneOf a s es seq).mp edge
  exact ⟨typed,ext⟩

theorem Enumeration.inclusion_iff (left : Enumeration i a es) (right : Enumeration i b fs) :
    Inclusion i a b ↔ es ⊆ fs :=
  ⟨fun h {_} mem => (right.member _).mp (h.member _ ((left.member _).mpr mem)),
   fun sub => ⟨left.typed,right.typed,fun _ mem =>
     (right.member _).mpr (sub ((left.member _).mp mem))⟩⟩

/-- Syntactic inclusion suffices even if the valuation identifies
different operands. The converse requires comparing denotations. -/
theorem widen {α : Type} {f : α → i.idom} {xs ys : List α}
    (left : Enumeration i a (xs.map f)) (right : Enumeration i b (ys.map f))
    (sub : xs ⊆ ys) : Inclusion i a b := by
  apply (left.inclusion_iff right).mpr
  intro x mem
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
  exact List.mem_map_of_mem (sub hu)

/-- Empty enumerations satisfy the same condition as singletons. -/
def Uniform {α : Type} (xs : List α) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, x = y

theorem Uniform.map {α β : Type} {xs : List α} (h : Uniform xs) (f : α → β) :
    Uniform (xs.map f) := by
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
  exact congrArg f (h _ hu _ hv)

theorem Enumeration.range_functional (h : Enumeration i a es)
    (tables : SemanticTables i p) (one : Uniform es)
    (rng : i.iext (i.iIri rdfsRange) q a) :
    icext i q (i.iIri owlFunctionalProperty) := by
  obtain ⟨prop,_,bounded⟩ := (tables.relations.range q a).mp rng
  apply (tables.properties.functional q).mpr
  exact ⟨prop,fun x y z xy xz =>
    one y ((h.member y).mp (bounded x y xy)) z ((h.member z).mp (bounded x z xz))⟩

theorem Enumeration.domain_inverseFunctional (h : Enumeration i a es)
    (tables : SemanticTables i p) (one : Uniform es)
    (dom : i.iext (i.iIri rdfsDomain) q a) :
    icext i q (i.iIri owlInverseFunctionalProperty) := by
  obtain ⟨prop,_,bounded⟩ := (tables.relations.domain q a).mp dom
  apply (tables.properties.inverseFunctional q).mpr
  exact ⟨prop,fun x y z xz yz =>
    one x ((h.member x).mp (bounded x z xz)) y ((h.member y).mp (bounded y z yz))⟩

#print axioms enumeration
#print axioms Enumeration.inclusion_iff
#print axioms widen
#print axioms Uniform.map
#print axioms Enumeration.range_functional
#print axioms Enumeration.domain_inverseFunctional
end L4Factoidal.OWL.RdfBased.OneOfLaws
