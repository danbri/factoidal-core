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

/-- Only the well-typed readings can give rise to chain or key
assertions. This classification is specific to these collections. -/
private theorem typedRead {s : U M} {ps : List (U M)} (read : SeqIs I s ps)
    (typed : ∀ p ∈ ps, icext I p ((I).iIri RDFS.rdfProperty)) :
    ps = [] ∨ Repeats (prop 13) ps ∨ ps = [prop 17] := by
  cases ClassList.sequences lit read with
  | nilList => exact .inl rfl
  | property _ rep _ => exact .inr (.inl rep)
  | dataKey => exact .inr (.inr rfl)
  | universalCell _ rep _ => exact (ClassList.notProperty lit 4 (typed _ rep.member)).elim
  | emptyCell => exact (ClassList.notProperty lit 5 (typed _ List.mem_cons_self)).elim
  | mixed => exact (ClassList.notProperty lit 4 (typed _ List.mem_cons_self)).elim
  | classTriple => exact (ClassList.notProperty lit 0 (typed _ List.mem_cons_self)).elim
  | classPair => exact (ClassList.notProperty lit 1 (typed _ List.mem_cons_self)).elim
  | distinct _ last _ _ _ => exact (ClassList.notPropertyNil lit (typed _ last)).elim
  | individual _ rep _ => exact (ClassList.notPropertyNil lit (typed _ rep.member)).elim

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

/-- The source changes from rdf:nil to the universal class. The
single source still guarantees inverse functionality on every class. -/
private theorem dataKey (c : U M) : KeyCondition I c [prop 17] ↔ KeyCondition J c [prop 17] := by
  apply iff_of_true
  · apply SingletonProperty.key_of_inverse_functional (i := I) c List.mem_cons_self
    intro x y z a b
    have source (w : U M) (h : (I).iext (prop 17) w z) : w = nil :=
      ((data_link w z).mp ((prop_edge lit 17 w z).mp h)).1
    exact (source x a).trans (source y b).symm
  · apply SingletonProperty.key_of_inverse_functional (i := J) c List.mem_cons_self
    intro x y z a b
    exact ((MaximumRole.selected n x z).mp a).1.trans ((MaximumRole.selected n y z).mp b).1.symm

theorem properties : PropertyTables J where
  chain q s ps read := by
    have prev := (ClassList.properties lit).chain q s ps (classRead n lit read)
    by_cases typed : ∀ p ∈ ps, icext I p ((I).iIri RDFS.rdfProperty)
    · rcases typedRead lit (classRead n lit read) typed with rfl | rep | rfl
      · change s = nil at read
        subst s
        exact (MaximumRole.properties n lit).chain q nil [] rfl
      · exact prev.trans ((repeated (ClassList.relations lit) rep
          (ClassList.isProperty lit 13) (full lit) q).symm.trans
          (repeated (relations n lit) rep (ClassList.isProperty lit 13) (full lit) q))
      · exact prev.trans ((SingletonProperty.subproperty_iff (ClassList.relations lit) _ _).symm.trans
          (SingletonProperty.subproperty_iff (relations n lit) _ _))
    · exact iff_of_false (fun hit => typed ((prev.mp hit).2.1)) (fun h => typed h.2.1)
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
    rcases typedRead lit (classRead n lit read) typed with rfl | rep | rfl
    · simp [keyCondition_iff]
      exact Iff.rfl
    · exact (PropertyList.key_iff (i := I) (rep.all.mpr (full lit)) c).trans
        (PropertyList.key_iff (i := J) (rep.all.mpr (full lit)) c).symm
    · exact dataKey n lit c
  negativeIndividual := (MaximumRole.properties n lit).negativeIndividual
  negativeIndividualWitness := (MaximumRole.properties n lit).negativeIndividualWitness
  negativeValue := (MaximumRole.properties n lit).negativeValue
  negativeValueWitness := (MaximumRole.properties n lit).negativeValueWitness

#print axioms properties
end L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumRole
