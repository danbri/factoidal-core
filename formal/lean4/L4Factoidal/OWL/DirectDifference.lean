/-
OWL 2 Direct Semantics (2012), Tables 5, 6 and 10, §§2.4–2.5.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Different names may denote the same object. The following consequences
hold under arbitrary interpretations, with no unique name assumption.
-/
import L4Factoidal.OWL.DirectModels

namespace L4Factoidal.OWL.DS
open L4Factoidal.RDF Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}

namespace Interpretation
variable (I : Interpretation v Obj Data) {p : ObjPropExpr} {s t x y : Obj}

/-- Equal subjects would force equal fillers for a functional property. -/
theorem different_subjects (functional : I.characteristic .functional p)
    (left : I.op p s x) (right : I.op p t y) (ne : x ≠ y) : s ≠ t := by
  rintro rfl
  exact ne (functional _ _ _ left right)

/-- Equal fillers would force equal subjects for an inverse functional property. -/
theorem different_fillers (inverse : I.characteristic .inverseFunctional p)
    (left : I.op p s x) (right : I.op p t y) (ne : s ≠ t) : x ≠ y := by
  rintro rfl
  exact ne (inverse _ _ _ left right)

/-- The disjointness condition is indexed by structural identities.
A repeated operand imposes no separation from itself. -/
theorem different_members {cs : List ClassExpr} {a b : ClassExpr}
    (dis : I.disjoint cs) (ha : a ∈ cs) (hb : b ∈ cs)
    (distinct : Structural.classId a ≠ Structural.classId b)
    (left : I.expr a x) (right : I.expr b y) : x ≠ y := by
  rintro rfl
  exact dis a ha b hb distinct _ ⟨left,right⟩

end Interpretation

/-- Different denotations in every model of the axiom closure. -/
def Different (v : Vocabulary D) (O : Ontology) (a b : WfIri) : Prop :=
  ∀ (U W : Type) (J : Interpretation v U W), J.Model O → J.named a ≠ J.named b

theorem Different.symm {O : Ontology} {a b : WfIri} (h : Different v O a b) :
    Different v O b a := fun U W J model => Ne.symm (h U W J model)

/-- For a named conclusion all pairs can be considered separately.
Reassigning anonymous individuals cannot change any named value. -/
theorem entails_different_iff (v : Vocabulary D) (O : Ontology)
    (anns : List Annotation) (names : List WfIri) :
    Entails v O (fun q => q = .differentIndividuals anns (names.map .named)) ↔
      ∀ a ∈ names, ∀ b ∈ names, a ≠ b → Different v O a b := by
  constructor
  · intro h a ha b hb ne U W J model
    obtain ⟨σ,sat⟩ := h U W J model
    exact sat _ rfl (.named a) (List.mem_map_of_mem ha) (.named b)
      (List.mem_map_of_mem hb) (fun eq => ne (Individual.named.inj eq))
  · intro h U W J model
    apply J.satisfies_model
    rintro _ rfl i hi j hj ne
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
    exact h a ha b hb (fun eq => ne (congrArg Individual.named eq)) U W J model

#print axioms Interpretation.different_subjects
#print axioms Interpretation.different_fillers
#print axioms Interpretation.different_members
#print axioms entails_different_iff

end L4Factoidal.OWL.DS
