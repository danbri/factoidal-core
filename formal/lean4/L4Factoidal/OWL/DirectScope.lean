/-
OWL 2 Direct Semantics, second edition, §§1, 2.1, 2.2.2 and 2.5.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
OWL 2 Structural Specification, second edition, §§5.7, 7, 8.4 and 9.4.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

These predicates state the logical vocabulary premises of a semantic
question. They also require the datatype-specific facet conditions and
the arity of the data ranges defined in OWL 2. Other grammar conditions,
declarations, global DL restrictions and profile membership are separate.
The arguments are already disambiguated structural expressions.
-/
import L4Factoidal.OWL.DirectData

namespace L4Factoidal.OWL.DS.Scope
open L4Factoidal.RDF
open L4Factoidal.OWL.Struct

variable {V : Type} {D : DatatypeMap V} (v : Vocabulary D)

/-- An inverse expression uses the vocabulary of the forward property. -/
def prop : ObjPropExpr → Prop
  | .prop p | .inverse p => v.objects p

/-- Structural Specification §7.5. The facet and the constraining value
must belong to the facet space of the particular datatype being restricted.
The constraining literal can itself have a different datatype. -/
def facet (dt f : WfIri) (l : WfLiteral) : Prop :=
  v.datatypes dt ∧ ∃ z, D.value l = some z ∧ D.facetSpace dt f z

/-- A datatype name may be introduced by a definition. A datatype used
as the base of a facet restriction must belong to the datatype map. -/
def range : DataRange → Prop
  | .datatype dt => v.datatypes dt
  | .intersection rs | .union rs => ∀ r ∈ rs, range r
  | .complement r => range r
  | .oneOf ls => ∀ l ∈ ls, v.literals l
  | .restriction dt fs => D.names dt ∧ ∀ p ∈ fs, facet v dt p.1 p.2

/-- Structural Specification §§7, 8.4.1–2. Every OWL 2 data range
is unary. The syntax leaves room for extensions of higher arity. -/
def expr : ClassExpr → Prop
  | .cls c => v.classes c
  | .intersection cs | .union cs => ∀ c ∈ cs, expr c
  | .complement c => expr c
  | .oneOf is => ∀ i ∈ is, v.individuals i
  | .someValuesFrom p c | .allValuesFrom p c => prop v p ∧ expr c
  | .hasValue p i => prop v p ∧ v.individuals i
  | .hasSelf p => prop v p
  | .minCard _ p oc | .maxCard _ p oc | .exactCard _ p oc =>
      prop v p ∧ ∀ c ∈ oc, expr c
  | .dataSomeValuesFrom ps r | .dataAllValuesFrom ps r =>
      ps.length = 1 ∧ (∀ p ∈ ps, v.data p) ∧ range v r
  | .dataHasValue p l => v.data p ∧ v.literals l
  | .dataMinCard _ p dr | .dataMaxCard _ p dr | .dataExactCard _ p dr =>
      v.data p ∧ ∀ r ∈ dr, range v r

/-- Direct Semantics §§1, 2.3. A declaration disambiguates syntax.
Declarations and all forms of annotation impose no logical conditions. -/
def «axiom» : Axiom → Prop
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => True
  | .subClassOf _ c d => expr v c ∧ expr v d
  | .equivalentClasses _ cs | .disjointClasses _ cs => ∀ c ∈ cs, expr v c
  | .disjointUnion _ c cs => v.classes c ∧ ∀ d ∈ cs, expr v d
  | .subObjectPropertyOf _ (.single p) q | .inverseObjectProperties _ p q =>
      prop v p ∧ prop v q
  | .subObjectPropertyOf _ (.chain ps) q => (∀ p ∈ ps, prop v p) ∧ prop v q
  | .equivalentObjectProperties _ ps | .disjointObjectProperties _ ps => ∀ p ∈ ps, prop v p
  | .objectPropertyDomain _ p c | .objectPropertyRange _ p c => prop v p ∧ expr v c
  | .objectPropertyCharacteristic _ _ p => prop v p
  | .subDataPropertyOf _ p q => v.data p ∧ v.data q
  | .equivalentDataProperties _ ps | .disjointDataProperties _ ps => ∀ p ∈ ps, v.data p
  | .dataPropertyDomain _ p c => v.data p ∧ expr v c
  | .dataPropertyRange _ p r => v.data p ∧ range v r
  | .functionalDataProperty _ p => v.data p
  | .datatypeDefinition _ dt r => v.datatypes dt ∧ range v r
  | .hasKey _ c ps ds => expr v c ∧ (∀ p ∈ ps, prop v p) ∧ ∀ d ∈ ds, v.data d
  | .sameIndividual _ is | .differentIndividuals _ is => ∀ i ∈ is, v.individuals i
  | .classAssertion _ c i => expr v c ∧ v.individuals i
  | .objectPropertyAssertion _ p i j | .negativeObjectPropertyAssertion _ p i j =>
      prop v p ∧ v.individuals i ∧ v.individuals j
  | .dataPropertyAssertion _ p i l | .negativeDataPropertyAssertion _ p i l =>
      v.data p ∧ v.individuals i ∧ v.literals l

/-- The datatype-specific premise implies membership in the global
facet vocabulary VFA of Direct Semantics §2.1. -/
theorem facet_vocabulary {dt f : WfIri} {l : WfLiteral} (h : facet v dt f l) :
    v.facets f l := by
  obtain ⟨_, z, value, pair⟩ := h
  exact ⟨z, value, dt, pair⟩

/-- Availability of a facet on a different datatype cannot admit this use. -/
theorem invalid_facet {dt f : WfIri} {l : WfLiteral} {z : V}
    (value : D.value l = some z) (bad : ¬ D.facetSpace dt f z)
    {fs : List (WfIri × WfLiteral)} (used : (f, l) ∈ fs) :
    ¬ range v (.restriction dt fs) := by
  rw [range]
  rintro ⟨_, all⟩
  obtain ⟨_, z', h, pair⟩ := all (f, l) used
  have eq : z = z' := Option.some.inj (value.symm.trans h)
  exact bad (eq.symm ▸ pair)

/-- A negative assertion still requires a denoting literal. -/
theorem invalid_literal {l : WfLiteral} (bad : D.value l = none)
    (anns : List Annotation) (p : WfIri) (i : Individual) :
    ¬ Scope.axiom v (.negativeDataPropertyAssertion anns p i l) := by
  rintro ⟨_, _, z, value⟩
  cases bad.symm.trans value

/-- RDF 1.2 directional language strings cannot occur in an OWL 2
data enumeration over this vocabulary. -/
theorem oneOf_no_direction {ls : List WfLiteral} {l : WfLiteral}
    (ok : range v (.oneOf ls)) (used : l ∈ ls) : l.val.direction = none := by
  rw [range] at ok
  obtain ⟨_, hl⟩ := ok l used
  exact DatatypeMap.value_direction (D := D) (l := l) (by rw [hl]; simp)

theorem wrong_arity {ps : List WfIri} (r : DataRange) (bad : ps.length ≠ 1) :
    ¬ expr v (.dataSomeValuesFrom ps r) ∧ ¬ expr v (.dataAllValuesFrom ps r) := by
  rw [expr, expr]
  exact ⟨fun h => bad h.1, fun h => bad h.1⟩

#print axioms facet_vocabulary
#print axioms invalid_facet
#print axioms invalid_literal
#print axioms oneOf_no_direction
#print axioms wrong_arity

end L4Factoidal.OWL.DS.Scope
