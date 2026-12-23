/-
Apply Tables 5.4–5.5 to the paired list shapes of the OWL 2 catalogue
WebOnt-unionOf-003 and -004. These tests concern arbitrary semantic
resources. The RDF/XML parser and the graph assignments are separate.
-/
import L4Factoidal.OWL.RdfBased.EnumeratedUnion

namespace L4Factoidal.OWL.RdfBased.EnumeratedUnionTests
open L4Factoidal.RDF RL EnumeratedUnion

section
variable {i : RDF.Interp} (h : BooleanTables i) {a b x y z : i.idom}
  (left : Linked i owlOneOf a [x]) (right : Linked i owlOneOf b [y])

include left right in
private theorem parts : ∀ p ∈ [(a,[x]),(b,[y])], Linked i owlOneOf p.1 p.2 := by
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact left
  · exact right

include h left right

theorem to_union (known : Linked i owlOneOf z [x,y]) :
    Linked i owlUnionOf z [a,b] ↔ ∃ s, SeqIs i s [a,b] :=
  union_iff h (parts left right) known

theorem to_enumeration (known : Linked i owlUnionOf z [a,b]) :
    Linked i owlOneOf z [x,y] ↔ ∃ s, SeqIs i s [x,y] :=
  enumeration_iff h (parts left right) known

theorem with_extra_hypothesis (extra : Comprehension.Sequences i) :
    Linked i owlUnionOf z [a,b] ↔ Linked i owlOneOf z [x,y] :=
  with_sequences h (parts left right) extra z
end

/-- Empty component families need no extra comprehension. Both
readings are the empty sequence already given by rdf:nil. -/
theorem empty_family {i : RDF.Interp} (h : BooleanTables i) (c : i.idom) :
    i.iext (i.iIri owlUnionOf) c (i.iIri rdfNil) ↔
    i.iext (i.iIri owlOneOf) c (i.iIri rdfNil) :=
  at_heads (parts := []) h (by simp) rfl rfl c

#print axioms to_union
#print axioms to_enumeration
#print axioms with_extra_hypothesis
#print axioms empty_family
end L4Factoidal.OWL.RdfBased.EnumeratedUnionTests
