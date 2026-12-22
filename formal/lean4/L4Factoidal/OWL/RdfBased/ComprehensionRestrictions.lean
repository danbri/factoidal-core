/-
OWL 2 RDF-Based Semantics, second edition, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#Appendix:_Comprehension_Conditions_.28Informative.29

Tables 8.4–8.6 are informative. Their existence assertions are
separate hypotheses throughout. No interpretation in Definition 4.2
is required to satisfy them. The appendix warns of inconsistency
when comprehension conditions are combined with the normative ones.
-/
import L4Factoidal.OWL.RdfBased.Comprehension
import L4Factoidal.RDF.Spec2004

namespace L4Factoidal.OWL.RdfBased.Comprehension
open L4Factoidal.RDF RL RestrictionTables VocabularyTables

/-- Table 8.4, single-property rows. Each row has its own witness.
The three choices of Bound stand for the minimum, maximum and exact
cardinality rows. INNI uses the interpretation's own numeric values.
The self row uses the denotation of the typed Boolean true. -/
structure Restrictions (i : RDF.Interp) (nn : NonnegativeValues i) (truth : i.idom) : Prop where
  someValues : ∀ c q, icext i c (i.iIri RDFS.rdfsClass) → icext i q (i.iIri RDFS.rdfProperty) →
    ∃ z, i.iext (i.iIri owlSomeValuesFrom) z c ∧ i.iext (i.iIri owlOnProperty) z q
  allValues : ∀ c q, icext i c (i.iIri RDFS.rdfsClass) → icext i q (i.iIri RDFS.rdfProperty) →
    ∃ z, i.iext (i.iIri owlAllValuesFrom) z c ∧ i.iext (i.iIri owlOnProperty) z q
  hasValue : ∀ a q, icext i q (i.iIri RDFS.rdfProperty) →
    ∃ z, i.iext (i.iIri owlHasValue) z a ∧ i.iext (i.iIri owlOnProperty) z q
  hasSelf : ∀ q, icext i q (i.iIri RDFS.rdfProperty) →
    ∃ z, i.iext (i.iIri owlHasSelf) z truth ∧ i.iext (i.iIri owlOnProperty) z q
  cardinality : ∀ (b : Bound) (n : Nat) q, icext i q (i.iIri RDFS.rdfProperty) →
    ∃ z, i.iext (i.iIri b.predicate) z (nn.value n) ∧ i.iext (i.iIri owlOnProperty) z q
  onClass : ∀ (b : Bound) (n : Nat) c q, icext i c (i.iIri RDFS.rdfsClass) →
    icext i q (i.iIri RDFS.rdfProperty) →
    ∃ z, i.iext (i.iIri b.qualified) z (nn.value n) ∧ i.iext (i.iIri owlOnClass) z c ∧
      i.iext (i.iIri owlOnProperty) z q
  onData : ∀ (b : Bound) (n : Nat) d q, icext i d (i.iIri RDFS.rdfsDatatype) →
    icext i q (i.iIri owlDatatypeProperty) →
    ∃ z, i.iext (i.iIri b.qualified) z (nn.value n) ∧ i.iext (i.iIri owlOnDataRange) z d ∧
      i.iext (i.iIri owlOnProperty) z q

/-- An application to a 2004 vocabulary must account for the literal
used by the self row. It cannot rely on an assignment outside V. -/
def RestrictionsAt {i : RDF.Interp} (v : Spec2004.Vocabulary) (l : Spec2004.Assignment i)
    (nn : NonnegativeValues i) : Prop :=
  v.typed ⟨"true",xsdBoolean⟩ ∧ Restrictions i nn (l.typed ⟨"true",xsdBoolean⟩)

/-- The two optional owl:onProperties rows of Table 8.4. As in the
second edition, both require a nonempty property sequence. -/
structure MultipleRestrictions (i : RDF.Interp) : Prop where
  someValues : ∀ c s qs, icext i c (i.iIri RDFS.rdfsClass) → SeqIs i s qs → qs ≠ [] →
    (∀ q ∈ qs, icext i q (i.iIri RDFS.rdfProperty)) →
    ∃ z, i.iext (i.iIri owlSomeValuesFrom) z c ∧ i.iext (i.iIri owlOnProperties) z s
  allValues : ∀ c s qs, icext i c (i.iIri RDFS.rdfsClass) → SeqIs i s qs → qs ≠ [] →
    (∀ q ∈ qs, icext i q (i.iIri RDFS.rdfProperty)) →
    ∃ z, i.iext (i.iIri owlAllValuesFrom) z c ∧ i.iext (i.iIri owlOnProperties) z s

/-- Table 8.5. Include the case n = 0. The same sequence witnesses
all n edges. Positions can repeat a property or a value. -/
def DatatypeRestrictions (i : RDF.Interp) (F : Facets i) : Prop :=
  ∀ d, icext i d (i.iIri RDFS.rdfsDatatype) →
    ∀ (n : Nat) (f v : Fin n → i.idom),
    (∀ j, icext i (f j) (i.iIri owlDatatypeProperty)) →
    (∀ j, icext i (v j) (i.iIri RDFS.rdfsLiteral)) →
    (∀ j, F.IFS d (f j) (v j)) →
      ∃ z s, ∃ nodes : Fin n → i.idom, SeqIs i s (List.ofFn nodes) ∧
        i.iext (i.iIri owlOnDatatype) z d ∧ i.iext (i.iIri owlWithRestrictions) z s ∧
        ∀ j, i.iext (f j) (nodes j) (v j)

/-- Table 8.6. An inverse expression exists for every member of IP. -/
def Inverses (i : RDF.Interp) : Prop :=
  ∀ q, icext i q (i.iIri RDFS.rdfProperty) → ∃ z, i.iext (i.iIri owlInverseOf) z q

variable {i : RDF.Interp} {p : Parameters i} {truth : i.idom}
    (h : SemanticTables i p) (extra : Restrictions i p.numbers truth)

include h extra in
theorem some_instance {q x y : i.idom} (prop : icext i q (i.iIri RDFS.rdfProperty))
    (edge : i.iext q x y) :
    ∃ z, icext i z (i.iIri owlRestriction) ∧ icext i x z ∧
      i.iext (i.iIri owlSomeValuesFrom) z (i.iIri owlThing) ∧ i.iext (i.iIri owlOnProperty) z q := by
  obtain ⟨z,someEdge,link⟩ := extra.someValues _ q h.vocabulary.classes.thing.1 prop
  exact ⟨z,(h.vocabulary.properties.onProperty.2 _ _ link).1,
    (h.restrictions.someValues _ _ _ someEdge link x).mpr
      ⟨y,edge,h.vocabulary.classes.thing.2 y⟩,someEdge,link⟩

include h extra in
theorem self_instance {q x : i.idom} (prop : icext i q (i.iIri RDFS.rdfProperty))
    (edge : i.iext q x x) :
    ∃ z, icext i z (i.iIri owlRestriction) ∧ icext i x z ∧
      i.iext (i.iIri owlHasSelf) z truth ∧ i.iext (i.iIri owlOnProperty) z q := by
  obtain ⟨z,self,link⟩ := extra.hasSelf q prop
  exact ⟨z,(h.vocabulary.properties.onProperty.2 _ _ link).1,
    (h.restrictions.hasSelf _ _ _ self link x).mpr edge,self,link⟩

include h extra in
theorem onProperty_nonempty : ∃ z q, i.iext (i.iIri owlOnProperty) z q := by
  obtain ⟨z,_,link⟩ := extra.hasSelf _ h.vocabulary.properties.topObjectProperty.1
  exact ⟨z,_,link⟩

#print axioms some_instance
#print axioms self_instance
#print axioms onProperty_nonempty
end L4Factoidal.OWL.RdfBased.Comprehension
