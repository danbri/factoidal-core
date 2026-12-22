/-
OWL 2 RDF-Based Semantics, second edition, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#Appendix:_Comprehension_Conditions_.28Informative.29

Tables 8.1–8.3 are informative. Each is a separate extra hypothesis.
Definition 4.2 imposes none of them. The appendix warns of formal
inconsistency for the combined semantics. These implications make
no assertion that the full collection of conditions has a model.
-/
import L4Factoidal.OWL.RdfBased.SemanticTables

namespace L4Factoidal.OWL.RdfBased.Comprehension
open L4Factoidal.RDF RL

/-- Table 8.1. Each finite sequence of individuals has a head.
SeqIs quantifies the remaining cells and terminates at I(rdf:nil).
The empty sequence already has that head. There is no requirement
that the cells be distinct or that a head have a unique reading. -/
def Sequences (i : RDF.Interp) : Prop :=
  ∀ xs : List i.idom, ∃ s, SeqIs i s xs

/-- Table 8.2. The first two rows quantify over every reading of
every head as a sequence of classes, including the empty reading.
The witnesses to the four rows are independent. -/
structure Booleans (i : RDF.Interp) : Prop where
  intersectionOf : ∀ s cs, SeqIs i s cs → (∀ c ∈ cs, icext i c (i.iIri RDFS.rdfsClass)) →
    ∃ z, i.iext (i.iIri owlIntersectionOf) z s
  unionOf : ∀ s cs, SeqIs i s cs → (∀ c ∈ cs, icext i c (i.iIri RDFS.rdfsClass)) →
    ∃ z, i.iext (i.iIri owlUnionOf) z s
  complementOf : ∀ c, icext i c (i.iIri RDFS.rdfsClass) →
    ∃ z, i.iext (i.iIri owlComplementOf) z c
  datatypeComplementOf : ∀ d, icext i d (i.iIri RDFS.rdfsDatatype) →
    ∃ z, i.iext (i.iIri VocabularyTables.owlDatatypeComplementOf) z d

/-- Table 8.3. Every actual sequence head has an enumeration witness.
No assumption that the individuals are pairwise different is needed. -/
def Enumerations (i : RDF.Interp) : Prop :=
  ∀ s xs, SeqIs i s xs → ∃ z, i.iext (i.iIri owlOneOf) z s

variable {i : RDF.Interp} {p : Parameters i}

theorem singleton_edges {s c : i.idom} (read : SeqIs i s [c]) :
    i.iext (i.iIri rdfFirst) s c ∧ i.iext (i.iIri rdfRest) s (i.iIri rdfNil) := by
  simp only [SeqIs] at read
  obtain ⟨_,first,rest,rfl⟩ := read
  exact ⟨first,rest⟩

/-- Every resource is the first element of some singleton sequence. -/
theorem first_onto (seq : Sequences i) (c : i.idom) :
    ∃ s, i.iext (i.iIri rdfFirst) s c := by
  obtain ⟨s,read⟩ := seq [c]
  exact ⟨s,(singleton_edges read).1⟩

theorem first_nonempty (seq : Sequences i) : ∃ s x, i.iext (i.iIri rdfFirst) s x := by
  obtain ⟨s,first⟩ := first_onto seq i.idomWit
  exact ⟨s,i.idomWit,first⟩

/-- Tables 8.1 and 8.2 supply the sequence and union witnesses.
Tables 5.2 and 5.3 give the types of the two resources. -/
theorem singleton_union (h : SemanticTables i p) (seq : Sequences i) (bools : Booleans i)
    {c : i.idom} (hc : icext i c (i.iIri owlClass)) :
    ∃ z s, icext i z (i.iIri owlClass) ∧ i.iext (i.iIri owlUnionOf) z s ∧
      icext i s (i.iIri RDFS.rdfList) ∧ i.iext (i.iIri rdfFirst) s c ∧
      i.iext (i.iIri rdfRest) s (i.iIri rdfNil) := by
  obtain ⟨s,read⟩ := seq [c]
  have cls := h.vocabulary.classes.cls.2
  obtain ⟨z,edge⟩ := bools.unionOf s [c] read (by simpa using (cls c).mp hc)
  obtain ⟨hz,hs⟩ := h.vocabulary.properties.unionOf.2 z s edge
  exact ⟨z,s,(cls z).mpr hz,edge,hs,singleton_edges read⟩

/-- For a singleton, Table 5.4 recognises the class itself as a
union witness. Only the extra sequence hypothesis is needed. -/
theorem singleton_self (h : SemanticTables i p) (seq : Sequences i)
    {c : i.idom} (hc : icext i c (i.iIri owlClass)) :
    ∃ s, i.iext (i.iIri owlUnionOf) c s ∧ icext i s (i.iIri RDFS.rdfList) ∧
      i.iext (i.iIri rdfFirst) s c ∧ i.iext (i.iIri rdfRest) s (i.iIri rdfNil) := by
  obtain ⟨s,read⟩ := seq [c]
  have cls := (h.vocabulary.classes.cls.2 c).mp hc
  have edge := (h.boolean.unionOf c s [c] read).mpr ⟨cls,by simpa using cls,by simp⟩
  exact ⟨s,edge,(h.vocabulary.properties.unionOf.2 c s edge).2,singleton_edges read⟩

/-- With Table 8.3, two readings of the same head must enumerate
the same set of individuals by Table 5.5. -/
theorem same_members (h : BooleanTables i) (enums : Enumerations i)
    {s : i.idom} {xs ys : List i.idom} (left : SeqIs i s xs) (right : SeqIs i s ys) :
    ∀ x, x ∈ xs ↔ x ∈ ys := by
  obtain ⟨_,edge⟩ := enums s xs left
  exact h.enumeration_ext edge left right

#print axioms singleton_edges
#print axioms first_onto
#print axioms first_nonempty
#print axioms singleton_union
#print axioms singleton_self
#print axioms same_members
end L4Factoidal.OWL.RdfBased.Comprehension
