/-
OWL 2 Direct Semantics, Tables 6 and 9 in both editions.
https://www.w3.org/TR/2009/REC-owl2-direct-semantics-20091027/#Keys
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/#Keys

For a one-property key, specify exactly which pairs of sources
must be equal. The 2009 occurrence test uses the axiom closure O.
The 2012 interpretation supplies NAMED. Neither edition requires
a shared data value to be a named individual.
-/
import L4Factoidal.OWL.DirectEditions

namespace L4Factoidal.OWL.DS.SingletonKey
open L4Factoidal.RDF Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    (I : Interpretation v Obj Data)

/-- The two sources and their shared object value must pass the
same name test. The class expression restricts only the sources. -/
def objectCondition (N : Obj → Prop) (c : ClassExpr) (p : ObjPropExpr) : Prop :=
  ∀ x y, I.expr c x → N x → I.expr c y → N y →
    ∀ z, I.op p x z → I.op p y z → N z → x = y

/-- Data values belong to the data domain. Equality here concerns
values, including values shared by different lexical forms. -/
def dataCondition (N : Obj → Prop) (c : ClassExpr) (d : WfIri) : Prop :=
  ∀ x y, I.expr c x → N x → I.expr c y → N y →
    ∀ w, I.dp d x w → I.dp d y w → x = y

variable (anns : List Annotation) (c : ClassExpr) (p : ObjPropExpr) (d : WfIri)
    (O : Ontology)

theorem object_2012 :
    I.holds (.hasKey anns c [p] []) ↔ objectCondition I I.isNamed c p := by
  simp [Interpretation.holds,Interpretation.key,objectCondition]

theorem data_2012 :
    I.holds (.hasKey anns c [] [d]) ↔ dataCondition I I.isNamed c d := by
  simp [Interpretation.holds,Interpretation.key,dataCondition]

theorem object_2009 :
    FirstEdition.holds I O (.hasKey anns c [p] []) ↔
      objectCondition I (FirstEdition.isNamed I O) c p := by
  simp [FirstEdition.holds,objectCondition]

theorem data_2009 :
    FirstEdition.holds I O (.hasKey anns c [] [d]) ↔
      dataCondition I (FirstEdition.isNamed I O) c d := by
  simp [FirstEdition.holds,dataCondition]

/-- Table 6 implies the object key condition for any name test and
class expression. The converse can fail even on owl:Thing. -/
theorem of_inverse_functional (N : Obj → Prop)
    (h : I.characteristic .inverseFunctional p) : objectCondition I N c p :=
  fun x y _ _ _ _ z xz yz _ => h x y z xz yz

/-- For either edition it suffices for all endpoints of the
property to pass that edition's name test. Other resources need
not occur in the property or pass the test. -/
theorem thing_object_iff (N : Obj → Prop)
    (endpoints : ∀ x z, I.op p x z → N x ∧ N z) :
    objectCondition I N (.cls thing) p ↔ I.characteristic .inverseFunctional p := by
  refine ⟨?_,of_inverse_functional I _ p N⟩
  intro key x y z xz yz
  have top (a : Obj) : I.expr (.cls thing) a := by rw [Interpretation.expr]; exact I.thing a
  exact key x y (top x) (endpoints _ _ xz).1 (top y) (endpoints _ _ yz).1
    z xz yz (endpoints _ _ xz).2

/-- The data analogue only needs named sources. The right hand
side is a property of the relation, with no new DL axiom form. -/
theorem thing_data_iff (N : Obj → Prop)
    (sources : ∀ x w, I.dp d x w → N x) :
    dataCondition I N (.cls thing) d ↔
      ∀ x y w, I.dp d x w → I.dp d y w → x = y := by
  refine ⟨?_,fun h x y _ _ _ _ => h x y⟩
  intro key x y w xw yw
  have top (a : Obj) : I.expr (.cls thing) a := by rw [Interpretation.expr]; exact I.thing a
  exact key x y (top x) (sources _ _ xw) (top y) (sources _ _ yw) w xw yw

/-- Compare the existential witness in RDF-Based Semantics.
An object satisfying both the subclass and the value restriction
either lies outside the name test or must coincide with x. This
form works with either edition's name test and arbitrary data values. -/
theorem data_witness (N : Obj → Prop) (key : dataCondition I N c d)
    {sub : ClassExpr} (inc : ∀ y, I.expr sub y → I.expr c y)
    {x y : Obj} {w : Data} (xc : I.expr c x) (nx : N x) (ys : I.expr sub y)
    (xw : I.dp d x w) (yw : I.dp d y w) :
    ¬ N y ∨ (x = y ∧ I.expr sub x) := by
  by_cases named : N y
  · have eq := key x y xc nx (inc y ys) named w xw yw
    exact .inr ⟨eq,eq.symm ▸ ys⟩
  exact .inl named

#print axioms data_witness
#print axioms object_2012
#print axioms data_2012
#print axioms object_2009
#print axioms data_2009
#print axioms of_inverse_functional
#print axioms thing_object_iff
#print axioms thing_data_iff
end L4Factoidal.OWL.DS.SingletonKey
