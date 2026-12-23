/-
OWL 2 Profiles §4.3, Tables 6 and 7 (second edition, 2012).
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#Reasoning_in_OWL_2_RL_and_RDF_Graphs_using_Rules

All variables range over the first-order domain, including variables
in predicate position. LIST in any row refers to one complete reading.
The fixed cardinality constants are the typed literals printed in the
rules. Equality conclusions are triples with predicate owl:sameAs.
-/
import L4Factoidal.OWL.RLFirstOrder

namespace L4Factoidal.OWL.RL.FO

/-- Table 6. The owl:Thing shortcuts have their own premises.
The theory does not require every domain element to have a type triple. -/
structure Classes {D : Type} (m : Model D) : Prop where
  clsThing : m.T (m.iri owlThing) (m.iri rdfType) (m.iri owlClass)
  clsNothing1 : m.T (m.iri owlNothing) (m.iri rdfType) (m.iri owlClass)
  clsNothing2 : ∀ {x}, m.T x (m.iri rdfType) (m.iri owlNothing) → False
  clsInt1 : ∀ {c x cs y}, m.T c (m.iri owlIntersectionOf) x → m.LIST x cs →
    (∀ k ∈ cs, m.T y (m.iri rdfType) k) → m.T y (m.iri rdfType) c
  clsInt2 : ∀ {c x cs y}, m.T c (m.iri owlIntersectionOf) x → m.LIST x cs →
    m.T y (m.iri rdfType) c → ∀ k ∈ cs, m.T y (m.iri rdfType) k
  clsUni : ∀ {c x cs k y}, m.T c (m.iri owlUnionOf) x → m.LIST x cs →
    k ∈ cs → m.T y (m.iri rdfType) k → m.T y (m.iri rdfType) c
  clsCom : ∀ {a b x}, m.T a (m.iri owlComplementOf) b →
    m.T x (m.iri rdfType) a → m.T x (m.iri rdfType) b → False
  clsSvf1 : ∀ {x y p u v}, m.T x (m.iri owlSomeValuesFrom) y →
    m.T x (m.iri owlOnProperty) p → m.T u p v → m.T v (m.iri rdfType) y →
    m.T u (m.iri rdfType) x
  clsSvf2 : ∀ {x p u v}, m.T x (m.iri owlSomeValuesFrom) (m.iri owlThing) →
    m.T x (m.iri owlOnProperty) p → m.T u p v → m.T u (m.iri rdfType) x
  clsAvf : ∀ {x y p u v}, m.T x (m.iri owlAllValuesFrom) y →
    m.T x (m.iri owlOnProperty) p → m.T u (m.iri rdfType) x → m.T u p v →
    m.T v (m.iri rdfType) y
  clsHv1 : ∀ {x y p u}, m.T x (m.iri owlHasValue) y →
    m.T x (m.iri owlOnProperty) p → m.T u (m.iri rdfType) x → m.T u p y
  clsHv2 : ∀ {x y p u}, m.T x (m.iri owlHasValue) y →
    m.T x (m.iri owlOnProperty) p → m.T u p y → m.T u (m.iri rdfType) x
  clsMaxc1 : ∀ {x p u y},
    m.T x (m.iri owlMaxCardinality) (m.typed ⟨"0",xsdNonNegativeInteger⟩) →
    m.T x (m.iri owlOnProperty) p → m.T u (m.iri rdfType) x → m.T u p y → False
  clsMaxc2 : ∀ {x p u a b},
    m.T x (m.iri owlMaxCardinality) (m.typed ⟨"1",xsdNonNegativeInteger⟩) →
    m.T x (m.iri owlOnProperty) p → m.T u (m.iri rdfType) x →
    m.T u p a → m.T u p b → m.T a (m.iri owlSameAs) b
  clsMaxqc1 : ∀ {x p c u y},
    m.T x (m.iri owlMaxQualifiedCardinality) (m.typed ⟨"0",xsdNonNegativeInteger⟩) →
    m.T x (m.iri owlOnProperty) p → m.T x (m.iri owlOnClass) c →
    m.T u (m.iri rdfType) x → m.T u p y → m.T y (m.iri rdfType) c → False
  clsMaxqc2 : ∀ {x p u y},
    m.T x (m.iri owlMaxQualifiedCardinality) (m.typed ⟨"0",xsdNonNegativeInteger⟩) →
    m.T x (m.iri owlOnProperty) p → m.T x (m.iri owlOnClass) (m.iri owlThing) →
    m.T u (m.iri rdfType) x → m.T u p y → False
  clsMaxqc3 : ∀ {x p c u a b},
    m.T x (m.iri owlMaxQualifiedCardinality) (m.typed ⟨"1",xsdNonNegativeInteger⟩) →
    m.T x (m.iri owlOnProperty) p → m.T x (m.iri owlOnClass) c →
    m.T u (m.iri rdfType) x → m.T u p a → m.T a (m.iri rdfType) c →
    m.T u p b → m.T b (m.iri rdfType) c → m.T a (m.iri owlSameAs) b
  clsMaxqc4 : ∀ {x p u a b},
    m.T x (m.iri owlMaxQualifiedCardinality) (m.typed ⟨"1",xsdNonNegativeInteger⟩) →
    m.T x (m.iri owlOnProperty) p → m.T x (m.iri owlOnClass) (m.iri owlThing) →
    m.T u (m.iri rdfType) x → m.T u p a → m.T u p b → m.T a (m.iri owlSameAs) b
  clsOo : ∀ {c x ys}, m.T c (m.iri owlOneOf) x → m.LIST x ys →
    ∀ y ∈ ys, m.T y (m.iri rdfType) c

/-- Table 7. In cax-adc the indices must differ. The classes
at two different positions may have the same denotation. -/
structure ClassAxioms {D : Type} (m : Model D) : Prop where
  caxSco : ∀ {a b x}, m.T a (m.iri rdfsSubClassOf) b →
    m.T x (m.iri rdfType) a → m.T x (m.iri rdfType) b
  caxEqc1 : ∀ {a b x}, m.T a (m.iri owlEquivalentClass) b →
    m.T x (m.iri rdfType) a → m.T x (m.iri rdfType) b
  caxEqc2 : ∀ {a b x}, m.T a (m.iri owlEquivalentClass) b →
    m.T x (m.iri rdfType) b → m.T x (m.iri rdfType) a
  caxDw : ∀ {a b x}, m.T a (m.iri owlDisjointWith) b →
    m.T x (m.iri rdfType) a → m.T x (m.iri rdfType) b → False
  caxAdc : ∀ {x y cs a b z}, m.T x (m.iri rdfType) (m.iri owlAllDisjointClasses) →
    m.T x (m.iri owlMembers) y → m.LIST y cs → Earlier a b cs →
    m.T z (m.iri rdfType) a → m.T z (m.iri rdfType) b → False

variable {D : Type} {m : Model D} {a b c h p q u x y z : D} {cs ds : List D}

namespace Classes
variable (rules : Classes m)
include rules

theorem intersection_iff (op : m.T c (m.iri owlIntersectionOf) h) (seq : m.LIST h cs) :
    m.T y (m.iri rdfType) c ↔ ∀ k ∈ cs, m.T y (m.iri rdfType) k :=
  ⟨rules.clsInt2 op seq, rules.clsInt1 op seq⟩

theorem hasValue_iff (value : m.T x (m.iri owlHasValue) y)
    (role : m.T x (m.iri owlOnProperty) p) :
    m.T u (m.iri rdfType) x ↔ m.T u p y :=
  ⟨rules.clsHv1 value role, rules.clsHv2 value role⟩

/-- A maximum of zero forbids any edge whose object qualifies.
The shortcut for owl:Thing needs no type assertion on that object. -/
theorem qualified_zero
    (bound : m.T x (m.iri owlMaxQualifiedCardinality) (m.typed ⟨"0",xsdNonNegativeInteger⟩))
    (role : m.T x (m.iri owlOnProperty) p) (onClass : m.T x (m.iri owlOnClass) c)
    (instanceOf : m.T u (m.iri rdfType) x)
    (qualifies : c = m.iri owlThing ∨ m.T y (m.iri rdfType) c) : ¬ m.T u p y := by
  rcases qualifies with rfl | ty
  · exact rules.clsMaxqc2 bound role onClass instanceOf
  · exact fun edge => rules.clsMaxqc1 bound role onClass instanceOf edge ty

/-- A negative sameAs fact in the interpretation allows at most one
qualifying successor of this pair. The hypothesis requires semantic
negation. An absent triple in a graph cannot supply that hypothesis. -/
theorem qualified_one_excludes
    (bound : m.T x (m.iri owlMaxQualifiedCardinality) (m.typed ⟨"1",xsdNonNegativeInteger⟩))
    (role : m.T x (m.iri owlOnProperty) p) (onClass : m.T x (m.iri owlOnClass) c)
    (instanceOf : m.T u (m.iri rdfType) x) (left : m.T u p a) (right : m.T u p b)
    (apart : ¬ m.T a (m.iri owlSameAs) b) (first : m.T a (m.iri rdfType) c) :
    c ≠ m.iri owlThing ∧ ¬ m.T b (m.iri rdfType) c := by
  constructor
  · rintro rfl
    exact apart (rules.clsMaxqc4 bound role onClass instanceOf left right)
  · exact fun second => apart (rules.clsMaxqc3 bound role onClass instanceOf left first right second)

/-- An allValuesFrom restriction on the same property supplies both
type premises of the qualified-maximum rule. -/
theorem qualified_one_all
    (bound : m.T x (m.iri owlMaxQualifiedCardinality) (m.typed ⟨"1",xsdNonNegativeInteger⟩))
    (role : m.T x (m.iri owlOnProperty) p) (onClass : m.T x (m.iri owlOnClass) c)
    (instanceOf : m.T u (m.iri rdfType) x) (all : m.T y (m.iri owlAllValuesFrom) c)
    (sameRole : m.T y (m.iri owlOnProperty) p) (member : m.T u (m.iri rdfType) y)
    (left : m.T u p a) (right : m.T u p b) : m.T a (m.iri owlSameAs) b :=
  rules.clsMaxqc3 bound role onClass instanceOf left (rules.clsAvf all sameRole member left)
    right (rules.clsAvf all sameRole member right)

end Classes

namespace ClassAxioms
variable (rules : ClassAxioms m)
include rules

theorem equivalent_iff (eq : m.T a (m.iri owlEquivalentClass) b) :
    m.T x (m.iri rdfType) a ↔ m.T x (m.iri rdfType) b :=
  ⟨rules.caxEqc1 eq, rules.caxEqc2 eq⟩

theorem repeated_empty (tag : m.T x (m.iri rdfType) (m.iri owlAllDisjointClasses))
    (members : m.T x (m.iri owlMembers) h) (seq : m.LIST h cs)
    (twice : Earlier a a cs) : ¬ m.T z (m.iri rdfType) a :=
  fun inst => rules.caxAdc tag members seq twice inst inst

/-- The two lists may have different orders and additional members.
Only the disjointness premise needs evidence of distinct positions. -/
theorem intersection_empty (classes : Classes m)
    (tag : m.T x (m.iri rdfType) (m.iri owlAllDisjointClasses))
    (members : m.T x (m.iri owlMembers) h) (seq : m.LIST h cs)
    (pair : Earlier a b cs) (op : m.T c (m.iri owlIntersectionOf) q)
    (args : m.LIST q ds) (left : a ∈ ds) (right : b ∈ ds) : ¬ m.T z (m.iri rdfType) c := by
  intro inst
  have all := classes.clsInt2 op args inst
  exact rules.caxAdc tag members seq pair (all a left) (all b right)

end ClassAxioms

#print axioms Classes.intersection_iff
#print axioms Classes.hasValue_iff
#print axioms Classes.qualified_zero
#print axioms Classes.qualified_one_excludes
#print axioms Classes.qualified_one_all
#print axioms ClassAxioms.equivalent_iff
#print axioms ClassAxioms.repeated_empty
#print axioms ClassAxioms.intersection_empty
end L4Factoidal.OWL.RL.FO
