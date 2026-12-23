/-
OWL 2 RDF-Based Semantics §§4–5, in particular Tables 5.6 and 5.8.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A family of countermodels for integer datatype ranges. An ordinary
property can denote the same resource as owl:maxCardinality. Give that
property exactly two objects, 1 and a freely chosen n ≥ 2. Both bounds
apply to identity. Each range on this property must contain both values.
The joint map interprets all 33 datatype names throughout.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumExistence
import L4Factoidal.OWL.RdfBased.JointRange

namespace L4Factoidal.OWL.RdfBased.IntegerRangeModel
open L4Factoidal.RDF Spec2004 RL Model.Expanded JointDatatypes
open MaximumRole (natural natural_mem)
open DS.Numeric (integerType inBounds integer_space_iff)

variable (o : Options) (pair : XmlPair o) (k : Nat)

/-- The larger value is k + 2. A third natural number outside the
extension witnesses that the datatype itself is strictly larger. -/
noncomputable def bounds : MaximumRole.Numbers (family o pair) where
  one := natural o 1
  two := natural o (k + 2)
  ne := fun eq => (by omega : 1 ≠ k + 2) (DirectMap.nat_injective (numeric o) _ _ eq)
  first _ := natural_mem o 1
  second _ := natural_mem o (k + 2)
  extra := ⟨natural o 0,fun _ => natural_mem o 0,
    fun eq => (by decide : 0 ≠ 1) (DirectMap.nat_injective (numeric o) _ _ eq),
    fun eq => (by omega : 0 ≠ k + 2) (DirectMap.nat_injective (numeric o) _ _ eq)⟩

local notation "N" => bounds o pair k

private theorem type_iff {t : WfIri} (ht : integerType t) (n : Nat) :
    typ (.value (natural o n) : U (family o pair)) (.dt t) ↔ inBounds t (n : Int) := by
  have named := (standard o t).mpr (JointRange.real_named o (JointRange.integer_real ht))
  have eq : typ (.value (natural o n) : U (family o pair)) (.dt t) ↔
      (family o pair).space t (natural o n) := by
    constructor
    · rintro ⟨a,eq,mem⟩
      exact (U.value.inj eq).symm ▸ mem
    · exact fun h => ⟨_,rfl,h⟩
  rw [eq]
  constructor
  · intro h
    obtain ⟨v,hv,ev⟩ := ((numeric o).space_iff (JointRange.integer_real ht) _).mp (h named)
    cases (numeric o).injective ev
    exact (integer_space_iff ht _).mp hv
  · exact fun h _ => (numeric o).mem ((integer_space_iff ht _).mpr h)

variable (lit : WfLiteral → U (family o pair))
local notation "J" => MaximumRole.interp N lit

theorem data_property :
    icext J ((J).iIri owlMaxCardinality) ((J).iIri owlDatatypeProperty) :=
  (classOf lit 6 (prop 17)).mpr
    (by change (Model.ext 6).testBit 17 = true; decide +kernel)

theorem ontology (x : U (family o pair)) :
    icext J x ((J).iIri VocabularyTables.owlOntology) :=
  (classOf lit 4 x).mpr (all_members _)

/-- Exact range membership in this model, allowing any number of
simultaneous range assertions on the chosen property. -/
theorem range_iff {t : WfIri} (ht : integerType t) :
    (J).iext ((J).iIri rdfsRange) ((J).iIri owlMaxCardinality) ((J).iIri t) ↔
      inBounds t 1 ∧ inBounds t ((k + 2 : Nat) : Int) := by
  have named := JointRange.real_named o (JointRange.integer_real ht)
  have eq : (J).iIri t = .dt t :=
    (MaximumRole.fixed_data (.inl named)).trans (name_datatype named)
  rw [eq]
  change MaximumRole.extension N (prop 2) (prop 17) (.dt t) ↔ _
  have cl : member 0 (.dt t : U (family o pair)) := (member_ic _).mpr (.inr ⟨t,rfl⟩)
  refine (MaximumRole.rangeOf N (.inl 17) _ cl).trans ?_
  constructor
  · intro h
    exact ⟨(type_iff o pair ht 1).mp (h _ _ (MaximumRole.primary N)),
      (type_iff o pair ht (k + 2)).mp
        (h _ _ ((MaximumRole.maximum N _ _ rfl).mpr ⟨rfl,.inr rfl⟩))⟩
  · rintro ⟨first,second⟩ x y edge
    rcases ((MaximumRole.maximum N _ _ rfl).mp edge).2 with rfl | rfl
    · exact (type_iff o pair ht 1).mpr first
    · exact (type_iff o pair ht (k + 2)).mpr second

variable (iri : WfIri → Prop) (tags : String → Prop) (r : Reading)
local notation "D" => rdf o iri tags r

private theorem positive (z : U (family o pair)) (n : Nat)
    (hit : MaximumRole.extension N (prop 17) z (realise o pair ((D).ref.nat n))) :
    1 ≤ n := by
  rcases ((MaximumRole.maximum N _ _ rfl).mp hit).2 with h | h
  · have same : n = 1 := (D).ref.injective _ _ (injective o pair _ _
      (h.trans (value o pair (natural_mem o 1)).symm))
    omega
  · have same : n = k + 2 := (D).ref.injective _ _ (injective o pair _ _
      (h.trans (value o pair (natural_mem o (k + 2))).symm))
    omega

theorem laws {P : Plain → Prop} (b : Model.Basis D P J (realise o pair)) (multiple : Bool) :
    b.Laws multiple where
  empty := MaximumRole.empty N lit
  vocabulary := MaximumRole.vocabulary N lit multiple
  boolean := MaximumRole.boolean N lit
  restrictions := MaximumRole.restrictions_of_positive o pair iri tags r lit P N rfl
    (positive o pair k iri tags r) b
  atNil := MaximumRole.atNil N lit
  relations := MaximumRole.relations N lit
  properties := MaximumRole.properties N lit

#print axioms bounds
#print axioms data_property
#print axioms ontology
#print axioms range_iff
#print axioms laws
end L4Factoidal.OWL.RdfBased.IntegerRangeModel
