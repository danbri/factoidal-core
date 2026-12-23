/-
OWL 2 RDF-Based Semantics (Second Edition), Tables 5.4, 5.5 and 8.1.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

For classes given by enumerations, union and enumeration of the
concatenated entries agree whenever both lists have a reading.
Existence of those readings is a separate issue. This distinction
matters when the conclusion of an entailment uses fresh list cells.
-/
import L4Factoidal.OWL.RdfBased.Comprehension

namespace L4Factoidal.OWL.RdfBased.EnumeratedUnion
open L4Factoidal.RDF RL

variable {i : RDF.Interp}

/-- A semantic list reading at a head with the given link.
One head may have other readings as well. -/
def Linked (i : RDF.Interp) (link : WfIri) (c : i.idom) (xs : List i.idom) : Prop :=
  ∃ s, SeqIs i s xs ∧ i.iext (i.iIri link) c s

variable {parts : List (i.idom × List i.idom)}
  (tables : BooleanTables i)
  (given : ∀ part ∈ parts, Linked i owlOneOf part.1 part.2)

include tables given

/-- Tables 5.4–5.5, semantic equivalence.
Says: membership in some component equals membership among the
concatenated entries, even with repeated or empty components.
Does not say: a resource represents either list. -/
theorem members (x : i.idom) :
    (∃ c ∈ parts.map Prod.fst, icext i x c) ↔ x ∈ parts.flatMap Prod.snd := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨c,mem,h⟩
    obtain ⟨part,hp,rfl⟩ := List.mem_map.mp mem
    obtain ⟨s,read,edge⟩ := given part hp
    exact ⟨part,hp,(((tables.oneOf _ _ _ read).mp edge).2 x).mp h⟩
  · rintro ⟨part,hp,h⟩
    obtain ⟨s,read,edge⟩ := given part hp
    exact ⟨_,List.mem_map_of_mem hp,(((tables.oneOf _ _ _ read).mp edge).2 x).mpr h⟩

/-- Tables 5.4–5.5, semantic equivalence at actual list heads.
Says: either edge requires exactly the class extension of the other.
Does not say: every list has a head or every extension has a class. -/
theorem at_heads {u e : i.idom}
    (classes : SeqIs i u (parts.map Prod.fst))
    (entries : SeqIs i e (parts.flatMap Prod.snd)) (c : i.idom) :
    i.iext (i.iIri owlUnionOf) c u ↔ i.iext (i.iIri owlOneOf) c e := by
  have typed : ∀ a ∈ parts.map Prod.fst, icext i a (i.iIri RDFS.rdfsClass) := by
    intro a mem
    obtain ⟨part,hp,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,read,edge⟩ := given part hp
    exact ((tables.oneOf _ _ _ read).mp edge).1
  rw [tables.unionOf _ _ _ classes,tables.oneOf _ _ _ entries,and_iff_right typed]
  exact and_congr Iff.rfl (forall_congr' fun x => iff_congr Iff.rfl (members tables given x))

/-- The precise missing premise for the union direction is a reading
of the list of component classes. -/
theorem union_iff {c : i.idom} (known : Linked i owlOneOf c (parts.flatMap Prod.snd)) :
    Linked i owlUnionOf c (parts.map Prod.fst) ↔ ∃ s, SeqIs i s (parts.map Prod.fst) := by
  obtain ⟨e,read,edge⟩ := known
  refine ⟨fun ⟨s,h,_⟩ => ⟨s,h⟩,?_⟩
  exact fun ⟨s,h⟩ => ⟨s,h,(at_heads tables given h read c).mpr edge⟩

/-- The converse needs a reading of the concatenated entries. -/
theorem enumeration_iff {c : i.idom} (known : Linked i owlUnionOf c (parts.map Prod.fst)) :
    Linked i owlOneOf c (parts.flatMap Prod.snd) ↔ ∃ s, SeqIs i s (parts.flatMap Prod.snd) := by
  obtain ⟨u,read,edge⟩ := known
  refine ⟨fun ⟨s,h,_⟩ => ⟨s,h⟩,?_⟩
  exact fun ⟨s,h⟩ => ⟨s,h,(at_heads tables given read h c).mp edge⟩

/-- Table 8.1 is an extra hypothesis from an informative appendix.
Neither direction assumes that any new class must exist. -/
theorem with_sequences (seq : Comprehension.Sequences i) (c : i.idom) :
    Linked i owlUnionOf c (parts.map Prod.fst) ↔ Linked i owlOneOf c (parts.flatMap Prod.snd) :=
  ⟨fun h => (enumeration_iff tables given h).mpr (seq _),
   fun h => (union_iff tables given h).mpr (seq _)⟩

#print axioms members
#print axioms at_heads
#print axioms union_iff
#print axioms enumeration_iff
#print axioms with_sequences
end L4Factoidal.OWL.RdfBased.EnumeratedUnion
