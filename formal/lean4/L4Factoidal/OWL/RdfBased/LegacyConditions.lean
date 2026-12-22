/-
Client of OWL 2 RDF-Based Semantics, Tables 5.1–5.15.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

This comparison targets the predicates used by the older rule proofs.
It does not change the interpretation conditions in SemanticTables.
In particular, the older predicates use a total RDF.Interp.iLit and
client-specific tests of lexical forms even outside a graph vocabulary.
-/
import L4Factoidal.OWL.RdfBased.Spec
import L4Factoidal.OWL.RdfBased.SemanticTables

namespace L4Factoidal.OWL.RdfBased.Legacy
open L4Factoidal.RDF

/-- The datatype obligations of the legacy client. The tables alone
neither fix an external datatype map nor relate the literal function
used by this client to the values of the map. -/
structure Datatypes (i : RDF.Interp) : Prop where
  disjointDatatypes : CondDisjointDatatypes i
  typedLiteralValue : CondTypedLiteralValue i
  litOutsideDt : CondLitOutsideDt i
  oneOfLitExcl : CondOneOfLitExcl i
  litSame : CondLitSame i
  intRestrMembers : CondIntRestrMembers i
  intRestrExcl : CondIntRestrExcl i
  minCardLe1Sup : CondMinCardLe1Sup i

variable {i : RDF.Interp} {p : Parameters i}

/-- A sufficient condition for two of the legacy exclusions, given
the corresponding positive membership laws. The premise concerns
precisely the literals compared by this client. -/
def DistinctValues (i : RDF.Interp) : Prop :=
  ∀ l m : WfLiteral, litDistinct l m = true → i.iLit l ≠ i.iLit m

theorem oneOfLitExcl (h : BooleanTables i) (values : DistinctValues i) :
    CondOneOfLitExcl i := by
  intro z s xs l seq one diff mem
  have inside := (((h.oneOf z s xs seq).mp one).2 (i.iLit l)).mp mem
  obtain ⟨m,eq,ne⟩ := diff _ inside
  exact values l m ne eq

theorem intRestrExcl (members : CondIntRestrMembers i) (values : DistinctValues i) :
    CondIntRestrExcl i := by
  intro z e fv l k cond hl outside mem
  obtain ⟨m,j,hm,inside,eq⟩ := members z e fv cond _ mem
  have ne : k ≠ j := by
    rintro rfl
    rw [outside] at inside
    contradiction
  exact values l m (by simp [litDistinct,hl,hm,ne]) eq

/-- Table 5.6 uses the interpretation of nonnegative integers. To apply
it to the legacy rule, only the representations of zero and one are
needed. The same successor gives a witness for either lower bound. -/
theorem minCardLe1Sup {nn : NonnegativeValues i} (h : RestrictionTables i nn)
    (small : ∀ l k, intLitValue l = some k → 0 ≤ k → k ≤ 1 → i.iLit l = nn.value k.toNat) :
    CondMinCardLe1Sup i := by
  intro z q x y l k value lo hi card onProp edge
  rw [small l k value lo hi] at card
  apply (h.cardinality .minimum z k.toNat q card onProp x).mpr
  exact ⟨fun _ => y,fun a b _ => Fin.ext (by omega),fun _ => edge⟩

/-- Table 5.10 treats positions independently of the denotations
found there. Either membership predicate yields the same guarantee. -/
theorem allDifferent (h : RelationTables i) : CondAllDifferent i := by
  intro link which z s xs seq kind edge j k a b ne left right eq
  have distinct : xs.Nodup := by
    rcases which with rfl|rfl
    · exact (h.allDifferent s xs seq).mp ⟨z,kind,edge⟩
    · exact (h.distinctMembers s xs seq).mp ⟨z,kind,edge⟩
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp left
  exact ne ((List.getElem?_inj bound distinct).mp (left.trans ((congrArg some eq).trans right.symm)))

/-- Conditional projection to the legacy bundle. Its vocabulary lists
include rdf:List as a class and optionally include owl:onProperties.
The former uses RDF Schema and the latter depends on the tuple option.
Table 5.15 applies to the denotation of the target literal without
any extra assumption about its datatype. -/
theorem resources_of_tables {multiple : Bool} (h : SemanticTables i p) (cls : CondVocabClasses i) (sub : CondExtSub i)
    (props : CondVocabProps i multiple) : ResourceConditions i multiple where
  vocabClasses := cls
  extSub := sub
  universal := by
    intro c mem
    simp only [universalClasses,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact h.vocabulary.classes.thing.2
    · exact h.vocabulary.classes.resource.2
  nothing := h.vocabulary.classes.nothing.2
  vocabProps := props
  subClassOf := h.relations.subClassOf
  subPropertyOfIf := fun a b ha hb read => (h.relations.subPropertyOf a b).mpr ⟨ha,hb,read⟩
  domain := h.relations.domain
  range := h.relations.range
  equivalentClassIf := fun a b ha hb eq => (h.relations.equivalentClass a b).mpr ⟨ha,hb,eq⟩
  equivalentClassOnlyIf := fun a b => (h.relations.equivalentClass a b).mp
  differentFromIf := fun a b => (h.relations.differentFrom a b).mpr
  complementOf := h.boolean.complementOf
  oneOf := h.boolean.oneOf
  unionOfOnly := by
    intro z s cs _ seq edge
    obtain ⟨hz,_,eq⟩ := (h.boolean.unionOf z s cs seq).mp edge
    exact ⟨hz,eq⟩
  intersectionOfOnly := by
    intro z s cs _ seq edge
    obtain ⟨hz,_,eq⟩ := (h.boolean.intersectionOf z s cs seq).mp edge
    exact ⟨hz,eq⟩
  allDifferent := allDifferent h.relations
  functionalIf := fun q prop unique => (h.properties.functional q).mpr ⟨prop,unique⟩
  inverseFunctionalIf := fun q prop unique => (h.properties.inverseFunctional q).mpr ⟨prop,unique⟩
  allValuesFromSub := fun x c q y z av onProp mem =>
    (h.restrictions.allValues x c q av onProp y).mp mem z
  someValuesFromSup := fun x c q y z sv onProp edge mem =>
    (h.restrictions.someValues x c q sv onProp y).mpr ⟨z,edge,mem⟩
  hasValueSub := fun x a q y hv onProp => (h.restrictions.hasValue x a q hv onProp y).mp
  functionalOnly := h.properties.condFunctional
  equivalentPropertyIf := fun a b ha hb eq =>
    (h.relations.equivalentProperty a b).mpr ⟨ha,hb,eq⟩
  sameAsOnly := fun a b => (h.relations.sameAs a b).mp
  someValuesFromSub := fun x c q y sv onProp => (h.restrictions.someValues x c q sv onProp y).mp
  datatypeComplementSub := fun z d y edge mem =>
    ((h.boolean.datatypeComplementOf z d edge y).mp mem).2
  propertyDisjointOnly := fun a b x y edge =>
    ((h.relations.propertyDisjointWith a b).mp edge).2.2 x y
  npaTargetValue := fun z a q m source prop value =>
    (h.properties.negativeValue z a q (i.iLit m) ⟨source,prop,value⟩).2

/-- Recover the original client interface when the extra datatype
obligations hold for this same interpretation. -/
theorem of_tables (h : SemanticTables i p) (cls : CondVocabClasses i) (sub : CondExtSub i)
    (props : CondVocabProps i) (extra : Datatypes i) : RdfBasedConditions i where
  toResourceConditions := resources_of_tables h cls sub props
  disjointDatatypes := extra.disjointDatatypes
  typedLiteralValue := extra.typedLiteralValue
  litOutsideDt := extra.litOutsideDt
  oneOfLitExcl := extra.oneOfLitExcl
  litSame := extra.litSame
  intRestrMembers := extra.intRestrMembers
  intRestrExcl := extra.intRestrExcl
  minCardLe1Sup := extra.minCardLe1Sup

#print axioms oneOfLitExcl
#print axioms intRestrExcl
#print axioms minCardLe1Sup
#print axioms resources_of_tables
#print axioms of_tables
end L4Factoidal.OWL.RdfBased.Legacy
