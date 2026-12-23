/-
OWL 2 RDF-Based Semantics (2012), Tables 5.11–5.15.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The new relation has the same property characteristics as in the
maximum model. The nonempty lists introduce further chain and key
obligations, including a key whose sole entry is now the property
assigning cardinality values.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumTables
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumProperties

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumRole
open L4Factoidal.RDF RL

variable {M : Family} (n : MaximumRole.Numbers M) (lit : WfLiteral → U M)
local notation "I" => ClassList.interp lit
local notation "J" => interp n lit

/-- A chain repeating a universal relation has the same extension
as that relation. Inclusion can be tested by rdfs:subPropertyOf. -/
private theorem repeated {i : RDF.Interp} (r : RelationTables i)
    {p : i.idom} {ps : List i.idom} (rep : Repeats p ps)
    (typed : icext i p (i.iIri RDFS.rdfProperty)) (full : ∀ x y, i.iext p x y) (q : i.idom) :
    i.iext (i.iIri rdfsSubPropertyOf) p q ↔
      icext i q (i.iIri RDFS.rdfProperty) ∧
      (∀ a ∈ ps, icext i a (i.iIri RDFS.rdfProperty)) ∧
      ∀ x y, PropertyPath i ps x y → i.iext q x y := by
  rw [r.subPropertyOf]
  constructor
  · rintro ⟨_,hq,h⟩
    exact ⟨hq,rep.all.mpr typed,fun x y _ => h x y (full x y)⟩
  · rintro ⟨hq,_,h⟩
    have ne : ps ≠ [] := by
      rintro rfl
      exact List.not_mem_nil rep.member
    exact ⟨typed,hq,fun x y _ => h x y (PropertyList.path (i := i) (rep.all.mpr full) ne x y)⟩

private theorem full (x y : U M) : (I).iext (prop 13) x y :=
  (Expanded.vocabulary lit false).properties.topObjectProperty.2 x y

/-- The final entry of the data lists is inverse functional in both
models. For cardinalities its source can depend on the selected number. -/
private theorem dataKey (c : U M) {ps : List (U M)} (mem : prop 17 ∈ ps) :
    KeyCondition I c ps ↔ KeyCondition J c ps := by
  apply iff_of_true
  · apply SingletonProperty.key_of_inverse_functional (i := I) c mem
    intro x y z a b
    exact (ClassList.singleSource lit (.inl rfl) a).trans
      (ClassList.singleSource lit (.inl rfl) b).symm
  · apply SingletonProperty.key_of_inverse_functional (i := J) c mem
    intro x y z a b
    exact MaximumRole.number_inverse n a b

/-- The singleton role still has its sole source at rdf:nil.
Any list containing it gives a key in both interpretations. -/
private theorem singletonKey (c : U M) {ps : List (U M)} (mem : prop 31 ∈ ps) :
    KeyCondition I c ps ↔ KeyCondition J c ps := by
  have unique : ∀ x y z, (I).iext (prop 31) x z → (I).iext (prop 31) y z → x = y :=
    fun _ _ _ a b => (ClassList.singleSource lit (.inr rfl) a).trans
      (ClassList.singleSource lit (.inr rfl) b).symm
  exact iff_of_true
    (SingletonProperty.key_of_inverse_functional (i := I) (p := prop 31) c mem unique)
    (SingletonProperty.key_of_inverse_functional (i := J) (p := prop 31) c mem unique)

/-- The meaning of the leading property can change. Neither
interpretation admits the final two steps of these paths. -/
private theorem blocked (q : U M) (pre : List (U M)) :
    (∀ x y, PropertyPath I (pre ++ [prop 0,prop 31]) x y → (I).iext q x y) ↔
    ∀ x y, PropertyPath J (pre ++ [prop 0,prop 31]) x y → (J).iext q x y := by
  apply iff_of_true
  · intro x y path
    obtain ⟨z,_,last⟩ := (PropertyPath.append I pre _ x y).mp path
    exact (ClassList.noTerminalPath lit z y last).elim
  · intro x y path
    obtain ⟨z,_,last⟩ := (PropertyPath.append J pre _ x y).mp path
    exact (ClassList.noTerminalPath lit z y last).elim

/-- In the cardinality models the last step starts at a class. None
of these class representatives belongs to the range of the preceding
data property. This also covers the model with two different sources. -/
private theorem dataBlocked (q : U M) (pre : List (U M)) :
    (∀ x y, PropertyPath I (pre ++ [prop 35,prop 17]) x y → (I).iext q x y) ↔
    ∀ x y, PropertyPath J (pre ++ [prop 35,prop 17]) x y → (J).iext q x y := by
  apply iff_of_true
  · intro x y path
    obtain ⟨z,_,last⟩ := (PropertyPath.append I pre _ x y).mp path
    exact (ClassList.noDataPath lit z y last).elim
  · intro x y path
    obtain ⟨z,_,last⟩ := (PropertyPath.append J pre _ x y).mp path
    obtain ⟨u,firstStep,lastStep⟩ := (PropertyPath.two J _ _ _ _).mp last
    obtain ⟨a,rfl,_,_⟩ := (MaximumRole.selected n u y).mp lastStep
    have lv := ((data_right_link z _).mp
      ((prop_edge lit 35 z (cls (MaximumRole.owner n a))).mp firstStep)).2
    have outside : ∀ k : Kind, ¬ Mem (ext 2) (cc k) := by unfold Mem; decide +kernel
    exact (outside (MaximumRole.owner n a) lv).elim

theorem properties : PropertyTables J where
  chain q s ps read := by
    have prev := (ClassList.properties lit).chain q s ps (classRead n lit read)
    cases ClassList.chainCases lit s ps (classRead n lit read) with
    | empty => exact (MaximumRole.properties n lit).chain q nil [] rfl
    | universal _ rep =>
      exact prev.trans ((repeated (ClassList.relations lit) rep
        (ClassList.isProperty lit 13) (full lit) q).symm.trans
        (repeated (relations n lit) rep (ClassList.isProperty lit 13) (full lit) q))
    | single _ =>
      exact prev.trans ((SingletonProperty.subproperty_iff (ClassList.relations lit) _ _).symm.trans
        (SingletonProperty.subproperty_iff (relations n lit) _ _))
    | @blocked _ pre _ _ =>
      exact prev.trans (and_congr_right fun _ => and_congr_right fun _ => blocked n lit q pre)
    | @dataBlocked _ pre _ _ =>
      exact prev.trans (and_congr_right fun _ => and_congr_right fun _ => dataBlocked n lit q pre)
    | untyped _ bad =>
      exact iff_of_false (fun hit => bad ((prev.mp hit).2.1)) (fun h => bad h.2.1)
  inverse := (MaximumRole.properties n lit).inverse
  functional := (MaximumRole.properties n lit).functional
  inverseFunctional := (MaximumRole.properties n lit).inverseFunctional
  reflexive := (MaximumRole.properties n lit).reflexive
  irreflexive := (MaximumRole.properties n lit).irreflexive
  symmetric := (MaximumRole.properties n lit).symmetric
  asymmetric := (MaximumRole.properties n lit).asymmetric
  transitive := (MaximumRole.properties n lit).transitive
  hasKey c s ps read := by
    have prev := (ClassList.properties lit).hasKey c s ps (classRead n lit read)
    refine prev.trans (and_congr_right fun _ => and_congr_right fun typed => ?_)
    cases ClassList.chainCases lit s ps (classRead n lit read) with
    | empty =>
      simp [keyCondition_iff]
      exact Iff.rfl
    | universal _ rep =>
      exact (PropertyList.key_iff (i := I) (rep.all.mpr (full lit)) c).trans
        (PropertyList.key_iff (i := J) (rep.all.mpr (full lit)) c).symm
    | single hs =>
      rcases hs with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact dataKey n lit c List.mem_cons_self
      · exact singletonKey n lit c List.mem_cons_self
    | blocked _ _ => exact singletonKey n lit c (by simp)
    | dataBlocked _ _ => exact dataKey n lit c (by simp)
    | untyped _ bad => exact (bad typed).elim
  negativeIndividual := (MaximumRole.properties n lit).negativeIndividual
  negativeIndividualWitness := (MaximumRole.properties n lit).negativeIndividualWitness
  negativeValue := (MaximumRole.properties n lit).negativeValue
  negativeValueWitness := (MaximumRole.properties n lit).negativeValueWitness

#print axioms properties
end L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumRole
