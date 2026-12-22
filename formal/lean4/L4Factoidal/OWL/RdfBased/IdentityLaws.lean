/-
OWL 2 RDF-Based Semantics (2012), Tables 5.2, 5.6, 5.8, 5.9, 5.12 and 5.13.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Equality is identity of denotations. Extension equality alone has no
converse of this kind. Distinct names need no distinctness assumption.
-/
import L4Factoidal.OWL.RdfBased.ResourceLaw
import L4Factoidal.OWL.RdfBased.PropertyConsequences

namespace L4Factoidal.OWL.RdfBased.ResourceLaw
open L4Factoidal.RDF RL PropertyConsequences

private abbrev neEdge (x y : Symbol) : Atom := ⟨x,.iri owlDifferentFrom,y⟩
private abbrev typed (x : Symbol) (t : WfIri) : Atom := ⟨x,.iri rdfType,.iri t⟩

/-- Tables 5.9 and 5.13 distinguish subjects with provably unequal
functional values, and dually for inverse functionality. -/
def differenceLaws : List Law :=
  [ ⟨[typed a owlFunctionalProperty,⟨b,a,d⟩,⟨c,a,e⟩,neEdge d e], neEdge b c, by
      intro i p h ρ func left right ne
      exact (h.relations.differentFrom _ _).mpr
        (functional_sources h func left right ((h.relations.differentFrom _ _).mp ne))⟩,
    ⟨[typed a owlInverseFunctionalProperty,⟨d,a,b⟩,⟨e,a,c⟩,neEdge d e], neEdge b c, by
      intro i p h ρ func left right ne
      exact (h.relations.differentFrom _ _).mpr
        (inverse_functional_targets h func left right ((h.relations.differentFrom _ _).mp ne))⟩ ]

def extensionLaws : List Law :=
  [ ⟨[⟨a,.iri owlSameAs,b⟩,typed a owlClass],⟨a,.iri owlEquivalentClass,b⟩,by
      intro i p h ρ edge mem
      have eq : ρ 0 = ρ 1 := (h.relations.sameAs _ _).mp edge
      have hc := (h.vocabulary.classes.cls.2 (ρ 0)).mp mem
      apply (h.relations.equivalentClass (ρ 0) (ρ 1)).mpr
      rw [←eq]
      exact ⟨hc,hc,fun _ => Iff.rfl⟩⟩,
    ⟨[typed a owlSymmetricProperty],typed a owlObjectProperty,by
      intro i p h ρ sym
      exact (h.vocabulary.classes.objectProperty.2 _).mpr ((h.properties.symmetric _).mp sym).1⟩,
    ⟨[⟨a,.iri owlEquivalentClass,b⟩,⟨b,.iri owlSomeValuesFrom,.iri owlThing⟩,
      ⟨b,.iri owlOnProperty,c⟩,⟨c,.iri owlInverseOf,d⟩,⟨e,d,f⟩],⟨f,.iri rdfType,a⟩,by
      intro i p h ρ eq someV onP inv edge
      apply (((h.relations.equivalentClass _ _).mp eq).2.2 (ρ 5)).mpr
      exact (h.restrictions.someValues _ _ _ someV onP _).mpr
        ⟨ρ 4,(((h.properties.inverse _ _).mp inv).2.2 _ _).mpr edge,h.vocabulary.classes.thing.2 _⟩⟩,
    ⟨[⟨a,.iri rdfsDomain,c⟩,⟨b,.iri rdfsDomain,c⟩,typed a owlFunctionalProperty,
      typed b owlFunctionalProperty,⟨c,.iri owlEquivalentClass,d⟩,⟨d,.iri owlOnProperty,a⟩,
      ⟨d,.iri owlHasValue,f⟩,⟨c,.iri owlEquivalentClass,e⟩,⟨e,.iri owlOnProperty,b⟩,
      ⟨e,.iri owlHasValue,f⟩],⟨a,.iri owlEquivalentProperty,b⟩,by
      intro i p h ρ da db fa fb ad onA va be onB vb
      exact (h.relations.equivalentProperty _ _).mpr
        ⟨((h.relations.domain _ _).mp da).1, ((h.relations.domain _ _).mp db).1,
        fun x y => (constant_graph h da fa ad onA va x y).trans
          (constant_graph h db fb be onB vb x y).symm⟩⟩ ]

#print axioms differenceLaws
#print axioms extensionLaws

end L4Factoidal.OWL.RdfBased.ResourceLaw
