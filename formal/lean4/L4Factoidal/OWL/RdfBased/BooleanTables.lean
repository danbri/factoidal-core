/-
OWL 2 RDF-Based Semantics, second edition, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Tables 5.4 and 5.5 on the RDF interpretation reduct. The parts IC,
IDC and LV are the extensions of rdfs:Class, rdfs:Datatype and
rdfs:Literal respectively (§4.4, Table 4.1). Membership in IR is
implicit in the type of a variable. Each SeqIs hypothesis selects
one reading of a sequence as in §5. The conditions apply to every
reading, including the empty reading at rdf:nil.

Only the three rules inferring datatype membership from a sequence
require at least one entry. With no operands the universal condition
for intersection is true everywhere in IR, and the existential
conditions for union and enumeration are false everywhere.
-/
import L4Factoidal.OWL.RdfBased.VocabularyTables

namespace L4Factoidal.OWL.RdfBased
open L4Factoidal.RDF L4Factoidal.OWL.RL

/-- All six rows of Table 5.4 and both rows of Table 5.5. The typing
of vocabulary properties in Table 5.3 is a separate condition. -/
structure BooleanTables (i : Interp) : Prop where
  intersectionOf : ∀ z s cs, SeqIs i s cs → (i.iext (i.iIri owlIntersectionOf) z s ↔
    icext i z (i.iIri RDFS.rdfsClass) ∧
    (∀ c ∈ cs, icext i c (i.iIri RDFS.rdfsClass)) ∧
    ∀ x, icext i x z ↔ ∀ c ∈ cs, icext i x c)
  datatypeIntersection : ∀ z s ds, SeqIs i s ds → ds ≠ [] →
    (∀ d ∈ ds, icext i d (i.iIri RDFS.rdfsDatatype)) →
    i.iext (i.iIri owlIntersectionOf) z s → icext i z (i.iIri RDFS.rdfsDatatype)
  unionOf : ∀ z s cs, SeqIs i s cs → (i.iext (i.iIri owlUnionOf) z s ↔
    icext i z (i.iIri RDFS.rdfsClass) ∧
    (∀ c ∈ cs, icext i c (i.iIri RDFS.rdfsClass)) ∧
    ∀ x, icext i x z ↔ ∃ c ∈ cs, icext i x c)
  datatypeUnion : ∀ z s ds, SeqIs i s ds → ds ≠ [] →
    (∀ d ∈ ds, icext i d (i.iIri RDFS.rdfsDatatype)) →
    i.iext (i.iIri owlUnionOf) z s → icext i z (i.iIri RDFS.rdfsDatatype)
  complementOf : ∀ z c, i.iext (i.iIri owlComplementOf) z c ↔
    icext i z (i.iIri RDFS.rdfsClass) ∧ icext i c (i.iIri RDFS.rdfsClass) ∧
    ∀ x, icext i x z ↔ ¬ icext i x c
  /-- The asserted datatype complement is relative to LV. Table 5.4
  gives only the implication from the assertion to the extension. -/
  datatypeComplementOf : ∀ z d, i.iext (i.iIri VocabularyTables.owlDatatypeComplementOf) z d →
    ∀ x, icext i x z ↔ icext i x (i.iIri RDFS.rdfsLiteral) ∧ ¬ icext i x d
  oneOf : ∀ z s es, SeqIs i s es → (i.iext (i.iIri owlOneOf) z s ↔
    icext i z (i.iIri RDFS.rdfsClass) ∧ ∀ x, icext i x z ↔ x ∈ es)
  datatypeOneOf : ∀ z s vs, SeqIs i s vs → vs ≠ [] →
    (∀ v ∈ vs, icext i v (i.iIri RDFS.rdfsLiteral)) →
    i.iext (i.iIri owlOneOf) z s → icext i z (i.iIri RDFS.rdfsDatatype)

namespace BooleanTables
variable {i : Interp} (h : BooleanTables i)
include h

theorem condIntersectionOf : CondIntersectionOf i :=
  fun z s cs x edge seq mem => (((h.intersectionOf z s cs seq).mp edge).2.2 x).mp mem

theorem condOneOf : L4Factoidal.OWL.CondOneOf i :=
  fun z s es edge seq x mem => (((h.oneOf z s es seq).mp edge).2 x).mpr mem

/-- In a union, membership of a listed class implies membership of the
union. Recognition of a subclass assertion needs Table 5.8 as well. -/
theorem condUnionOf (recognise : ∀ a b,
    icext i a (i.iIri RDFS.rdfsClass) → icext i b (i.iIri RDFS.rdfsClass) →
    (∀ x, icext i x a → icext i x b) → i.iext (i.iIri rdfsSubClassOf) a b) :
    CondUnionOf i := by
  intro z s cs c edge seq mem
  obtain ⟨typed,operands,ext⟩ := (h.unionOf z s cs seq).mp edge
  exact recognise c z (operands c mem) typed fun x hx => (ext x).mpr ⟨c,mem,hx⟩

theorem condComplementOfSymmetric : CondComplementOfSymmetric i := by
  intro z c edge
  obtain ⟨tz,tc,ext⟩ := (h.complementOf z c).mp edge
  apply (h.complementOf c z).mpr
  refine ⟨tc,tz,fun x => ?_⟩
  rw [ext]
  exact ⟨fun yes no => no yes, Classical.byContradiction⟩

/-- Table 5.9 recognises disjointness assertions from the empty
intersection of the extensions of two classes. -/
theorem condComplementOfDisjoint (recognise : ∀ a b,
    icext i a (i.iIri RDFS.rdfsClass) → icext i b (i.iIri RDFS.rdfsClass) →
    (∀ x, ¬ (icext i x a ∧ icext i x b)) → i.iext (i.iIri owlDisjointWith) a b) :
    CondComplementOfDisjoint i := by
  intro z c edge
  obtain ⟨tz,tc,ext⟩ := (h.complementOf z c).mp edge
  exact ⟨recognise z c tz tc fun x both => (ext x).mp both.1 both.2,
    recognise c z tc tz fun x both => (ext x).mp both.2 both.1⟩

theorem datatypeComplement_excludes {z d x : i.idom}
    (edge : i.iext (i.iIri VocabularyTables.owlDatatypeComplementOf) z d) (mem : icext i x z) :
    ¬ icext i x d :=
  ((h.datatypeComplementOf z d edge x).mp mem).2

theorem intersection_nil (z : i.idom) :
    i.iext (i.iIri owlIntersectionOf) z (i.iIri rdfNil) ↔
      icext i z (i.iIri RDFS.rdfsClass) ∧ ∀ x, icext i x z := by
  simpa using h.intersectionOf z (i.iIri rdfNil) [] (by rw [SeqIs])

theorem union_nil (z : i.idom) :
    i.iext (i.iIri owlUnionOf) z (i.iIri rdfNil) ↔
      icext i z (i.iIri RDFS.rdfsClass) ∧ ∀ x, ¬ icext i x z := by
  simpa using h.unionOf z (i.iIri rdfNil) [] (by rw [SeqIs])

theorem oneOf_nil (z : i.idom) :
    i.iext (i.iIri owlOneOf) z (i.iIri rdfNil) ↔
      icext i z (i.iIri RDFS.rdfsClass) ∧ ∀ x, ¬ icext i x z := by
  simpa using h.oneOf z (i.iIri rdfNil) [] (by rw [SeqIs])

/-- An asserted enumeration fixes the set of denotations even if a
head admits several readings of different lengths. -/
theorem enumeration_ext {z s : i.idom} {xs ys : List i.idom}
    (edge : i.iext (i.iIri owlOneOf) z s) (left : SeqIs i s xs) (right : SeqIs i s ys) :
    ∀ x, x ∈ xs ↔ x ∈ ys :=
  fun x => (((h.oneOf z s xs left).mp edge).2 x).symm.trans
    (((h.oneOf z s ys right).mp edge).2 x)

/-- A value outside an enumeration is outside the class. The hypothesis
compares denotations, so different lexical forms alone do not suffice. -/
theorem oneOf_excludes {z s x : i.idom} {es : List i.idom}
    (edge : i.iext (i.iIri owlOneOf) z s) (seq : SeqIs i s es)
    (apart : ∀ y ∈ es, x ≠ y) : ¬ icext i x z := by
  intro mem
  exact apart x ((((h.oneOf z s es seq).mp edge).2 x).mp mem) rfl

#print axioms condIntersectionOf
#print axioms condOneOf
#print axioms condUnionOf
#print axioms condComplementOfSymmetric
#print axioms condComplementOfDisjoint
#print axioms datatypeComplement_excludes
#print axioms intersection_nil
#print axioms union_nil
#print axioms oneOf_nil
#print axioms enumeration_ext
#print axioms oneOf_excludes
end BooleanTables
end L4Factoidal.OWL.RdfBased
