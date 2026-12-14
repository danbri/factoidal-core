/-
OWL 2 Structural Specification, Second Edition, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Entity_Declarations_and_Typing

§§5.8.1–2. Ax is the set of structural identities in the axiom
closure. Entity occurrences follow the typed positions of the UML
figures. The syntax has already been disambiguated. Reserved IRIs,
operand counts, datatype definitions, global restrictions and
semantic satisfiability are separate questions.
-/
import L4Factoidal.OWL.EntityVocabulary
import L4Factoidal.OWL.GlobalRoles
import L4Factoidal.OWL.GlobalDatatypes

namespace L4Factoidal.OWL.Struct.DL
open Structural L4Factoidal.RDF

namespace Entity

/-! ## Entity positions in axioms -/

/-- Figures 7–11. The remaining object property and datatype positions
are covered by Uses and Datatype.inAxiom, respectively. -/
def atClass (k : EntityKind) (i : WfIri) : ClassHead → Prop
  | .cls c => k = .cls ∧ i = c
  | .oneOf is => k = .namedIndividual ∧ is (.named i)
  | .hasValue _ a => k = .namedIndividual ∧ a = .named i
  | .dataSomeValuesFrom ps _ | .dataAllValuesFrom ps _ => k = .dataProperty ∧ i ∈ ps
  | .dataHasValue p _ | .dataMinCard _ p _ | .dataMaxCard _ p _ | .dataExactCard _ p _ =>
    k = .dataProperty ∧ i = p
  | .intersection | .union | .complement | .someValuesFrom .. | .allValuesFrom ..
  | .hasSelf .. | .minCard .. | .maxCard .. | .exactCard .. => False

def inClass (k : EntityKind) (i : WfIri) : ClassId → Prop :=
  Datatype.Contains (Arity.node classView) (atClass k i)

/-- Class, data property and named individual occurrences, including
the named class on the left of DisjointUnion. The individual-shaped
subject of an AnnotationAssertion is an IRI or an anonymous individual
in §10.2.1. An IRI there has no named individual type by virtue of
that occurrence. -/
def inBody (k : EntityKind) (i : WfIri) : AxiomId → Prop
  | .declaration _ t j => k = t ∧ i = j
  | .subClassOf _ c d => inClass k i c ∨ inClass k i d
  | .equivalentClasses _ cs | .disjointClasses _ cs => ∃ c, cs c ∧ inClass k i c
  | .disjointUnion _ t cs => (k = .cls ∧ i = t) ∨ ∃ c, cs c ∧ inClass k i c
  | .objectPropertyDomain _ _ c | .objectPropertyRange _ _ c => inClass k i c
  | .subDataPropertyOf _ p q => k = .dataProperty ∧ (i = p ∨ i = q)
  | .equivalentDataProperties _ ps | .disjointDataProperties _ ps => k = .dataProperty ∧ ps i
  | .dataPropertyDomain _ p c => (k = .dataProperty ∧ i = p) ∨ inClass k i c
  | .dataPropertyRange _ p _ | .functionalDataProperty _ p => k = .dataProperty ∧ i = p
  | .hasKey _ c _ ps => inClass k i c ∨ (k = .dataProperty ∧ ps i)
  | .sameIndividual _ is | .differentIndividuals _ is => k = .namedIndividual ∧ is (.named i)
  | .classAssertion _ c a => inClass k i c ∨ (k = .namedIndividual ∧ a = .named i)
  | .objectPropertyAssertion _ _ a b | .negativeObjectPropertyAssertion _ _ a b =>
    k = .namedIndividual ∧ (a = .named i ∨ b = .named i)
  | .dataPropertyAssertion _ p a _ | .negativeDataPropertyAssertion _ p a _ =>
    (k = .dataProperty ∧ i = p) ∨ (k = .namedIndividual ∧ a = .named i)
  | .subObjectPropertyOf .. | .equivalentObjectProperties .. | .disjointObjectProperties ..
  | .inverseObjectProperties .. | .objectPropertyCharacteristic .. | .datatypeDefinition ..
  | .annotationAssertion .. | .subAnnotationPropertyOf .. | .annotationPropertyDomain ..
  | .annotationPropertyRange .. => False

/-- Figures 22 and 23. The domain and range of an annotation property
are bare IRIs. Only the annotation property itself is an entity there. -/
def annotationBody (i : WfIri) : AxiomId → Prop
  | .declaration _ t j => t = .annotationProperty ∧ i = j
  | .annotationAssertion _ p _ _ | .annotationPropertyDomain _ p _
  | .annotationPropertyRange _ p _ => i = p
  | .subAnnotationPropertyOf _ p q => i = p ∨ i = q
  | .subClassOf .. | .equivalentClasses .. | .disjointClasses .. | .disjointUnion ..
  | .subObjectPropertyOf .. | .equivalentObjectProperties .. | .disjointObjectProperties ..
  | .inverseObjectProperties .. | .objectPropertyDomain .. | .objectPropertyRange ..
  | .objectPropertyCharacteristic .. | .subDataPropertyOf .. | .equivalentDataProperties ..
  | .disjointDataProperties .. | .dataPropertyDomain .. | .dataPropertyRange ..
  | .functionalDataProperty .. | .datatypeDefinition .. | .hasKey .. | .sameIndividual ..
  | .differentIndividuals .. | .classAssertion .. | .objectPropertyAssertion ..
  | .negativeObjectPropertyAssertion .. | .dataPropertyAssertion ..
  | .negativeDataPropertyAssertion .. => False

/-- Annotations on annotations are included. Their IRI values and
anonymous individuals do not introduce entities. -/
def annotationUse (a : AxiomId) (i : WfIri) : Prop :=
  annotationBody i a ∨ ∃ ann, Datatype.annotations a ann ∧
    Datatype.Contains (Arity.node annotationView) (fun p => i = p.1) ann

def inAxiom (a : AxiomId) (k : EntityKind) (i : WfIri) : Prop :=
  match k with
  | .objectProperty => Uses (.prop i) a ∨ Uses (.inverse i) a
  | .datatype => Datatype.inAxiom a i
  | .annotationProperty => annotationUse a i
  | .cls | .dataProperty | .namedIndividual => inBody k i a

end Entity

/-- An entity of this kind occurs in some axiom of the closure.
Ontology headers and document IRIs are outside this set. -/
def Occurs (ax : AxiomId → Prop) (k : EntityKind) (i : WfIri) : Prop :=
  ∃ a, ax a ∧ Entity.inAxiom a k i

/-- §5.8.1 counts the implicit declarations of Table 5 along with
explicit declarations in any ontology in the imports closure. -/
def Declared (ax : AxiomId → Prop) (k : EntityKind) (i : WfIri) : Prop :=
  Builtin k i ∨ ∃ anns, ax (.declaration anns k i)

def PropertyKind : EntityKind → Prop
  | .objectProperty | .dataProperty | .annotationProperty => True
  | .cls | .datatype | .namedIndividual => False

/-- §5.8.1. These conditions prohibit exactly the three conflicts
between property types and the class/datatype conflict. In particular,
they permit the class and individual views of an IRI to coexist. -/
def Typing (ax : AxiomId → Prop) : Prop :=
  (∀ k i, k ≠ .namedIndividual → Occurs ax k i → Declared ax k i) ∧
  (∀ k l i, PropertyKind k → PropertyKind l → Declared ax k i → Declared ax l i → k = l) ∧
  ∀ i, Declared ax .cls i → ¬ Declared ax .datatype i

/-- §5.8.2. The optional consistency test requires coverage for named
individuals too. Its own statement has no pairwise exclusion clause. -/
def ConsistentDeclarations (ax : AxiomId → Prop) : Prop :=
  ∀ k i, Occurs ax k i → Declared ax k i

variable {ax : AxiomId → Prop} {k l : EntityKind} {i : WfIri}

theorem Occurs.object_iff : Occurs ax .objectProperty i ↔ AllOPE ax (.prop i) := Iff.rfl

theorem Occurs.datatype_iff : Occurs ax .datatype i ↔ Datatype.occurs ax i := Iff.rfl

theorem Occurs.declaration {anns : Annotations} (h : ax (.declaration anns k i)) :
    Occurs ax k i := by
  refine ⟨_, h, ?_⟩
  cases k <;> simp [Entity.inAxiom, Uses, Entity.inBody, Entity.annotationUse, Entity.annotationBody,
    Datatype.inAxiom, Datatype.inBody]

theorem Declared.of_axiom {anns : Annotations} (h : ax (.declaration anns k i)) :
    Declared ax k i := .inr ⟨_, h⟩

theorem Typing.properties (h : Typing ax) (hk : PropertyKind k) (hl : PropertyKind l)
    (x : Occurs ax k i) (y : Occurs ax l i) : k = l := by
  have required (t : EntityKind) (ht : PropertyKind t) : t ≠ .namedIndividual := by
    rintro rfl
    exact ht
  exact h.2.1 k l i hk hl (h.1 k i (required k hk) x) (h.1 l i (required l hl) y)

theorem Typing.class_not_datatype (h : Typing ax) (x : Occurs ax .cls i) :
    ¬ Occurs ax .datatype i :=
  fun y => h.2.2 i (h.1 _ _ (by decide) x) (h.1 _ _ (by decide) y)

/-- Under mandatory DL typing the only further declarations needed
for §5.8.2 are those of the named individuals. -/
theorem Typing.consistent_iff (h : Typing ax) :
    ConsistentDeclarations ax ↔
      ∀ j, Occurs ax .namedIndividual j → Declared ax .namedIndividual j := by
  constructor
  · exact fun p => p .namedIndividual
  · intro p t j hj
    by_cases e : t = .namedIndividual
    · subst t
      exact p j hj
    · exact h.1 t j e hj

#print axioms Occurs.object_iff
#print axioms Occurs.datatype_iff
#print axioms Occurs.declaration
#print axioms Typing.properties
#print axioms Typing.class_not_datatype
#print axioms Typing.consistent_iff

end L4Factoidal.OWL.Struct.DL
