/-
OWL 2 Profiles, second edition (2012), §§1, 2.2.5–6, 3.2.5, 4.2.1,
4.2.5 and 6. https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/

A family of axiom sets distinguishing all eight subsets of the three
profiles. The property is declared. Each optional axiom is
permitted by two grammars and forbidden by the third. The DL and
annotation requirements remain part of the membership judgement.
-/
import L4Factoidal.OWL.ProfileCharacteristics
import L4Factoidal.OWL.ProfileChains
import L4Factoidal.OWL.DirectUniversalProperty

namespace L4Factoidal.OWL.Profiles.Overlap
open L4Factoidal.RDF Struct Struct.Imports

/-- One property, with optional symmetry, transitivity and reflexivity.
Transitivity uses the length-two chain, avoiding the missing separator
in the RL ObjectPropertyAxiom production.
The parameter is a set of profiles. There is no ordering on profiles. -/
def axioms (p : WfIri) (S : Profile → Prop) : DS.Ontology := fun a =>
  a = .declaration [] .objectProperty p ∨
  (¬ S .el ∧ a = .objectPropertyCharacteristic [] .symmetric (.prop p)) ∨
  (¬ S .ql ∧ a = .subObjectPropertyOf [] (.chain [.prop p, .prop p]) (.prop p)) ∨
  (¬ S .rl ∧ a = .objectPropertyCharacteristic [] .reflexive (.prop p))

variable {p : WfIri} {S : Profile → Prop}

/-- The witnesses are independent of the missing RL separator.
Says: every characteristic axiom used here has its usual local status
on both readings in each edition.
Does not say: the entire DL or profile grammar is edition independent. -/
theorem characteristic (e : Conformance.OWL2Reference) (m : Characteristics.Reading)
    (r : Profile) {anns c q} (used : axioms p S (.objectPropertyCharacteristic anns c q)) :
    r.grammar (fun a => a = .objectPropertyCharacteristic anns c q) ↔
      Characteristics.Expansion e m r [c] ∧ Characteristics.Operand r q := by
  rw [Characteristics.grammar_iff e]
  cases m with
  | alternatives => exact Iff.rfl
  | printed =>
    rw [Characteristics.printed_single]
    rcases used with eq | ⟨_,eq⟩ | ⟨_,eq⟩ | ⟨_,eq⟩ <;> cases eq <;> simp

private theorem el : EL.AxiomSet (axioms p S) ↔ S .el := by
  constructor
  · intro ok
    refine Classical.byContradiction fun ne => ?_
    have bad := ok _ (.inr (.inl ⟨ne,rfl⟩))
    cases bad with
    | objectPropertyCharacteristic ch _ => simp at ch
  · rintro mem a (rfl | ⟨no,_⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩)
    · exact .declaration True.intro
    · exact (no mem).elim
    · refine (Chains.chain ..).1.mpr ⟨⟨by simp,?_⟩,⟨_,rfl⟩⟩
      intro q h
      simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at h
      exact ⟨_,h⟩
    · exact .objectPropertyCharacteristic (.inl rfl) ⟨_,rfl⟩

private theorem ql : QL.AxiomSet (axioms p S) ↔ S .ql := by
  constructor
  · intro ok
    refine Classical.byContradiction fun ne => ?_
    have bad := ok _ (.inr (.inr (.inl ⟨ne,rfl⟩)))
    exact (Chains.chain ..).2.1 bad
  · rintro mem a (rfl | ⟨_,rfl⟩ | ⟨no,_⟩ | ⟨_,rfl⟩)
    · exact .declaration True.intro
    · exact .objectPropertyCharacteristic (.inr (.inl rfl))
    · exact (no mem).elim
    · exact .objectPropertyCharacteristic (.inl rfl)

private theorem rl : RL.AxiomSet (axioms p S) ↔ p.val ∉ rlUnsupportedProperties ∧ S .rl := by
  constructor
  · intro ok
    constructor
    · have decl := ok _ (.inl rfl)
      cases decl with
      | declaration allowed => exact allowed
    · refine Classical.byContradiction fun ne => ?_
      have bad := ok _ (.inr (.inr (.inr ⟨ne,rfl⟩)))
      cases bad with
      | objectPropertyCharacteristic diff _ => exact diff rfl
  · rintro ⟨allowed,mem⟩ a (rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨no,_⟩)
    · exact .declaration allowed
    · exact .objectPropertyCharacteristic (by decide) allowed
    · exact (Chains.chain ..).2.2.mpr ⟨⟨by simp,by simp [RL.OPE,allowed]⟩,allowed⟩
    · exact (no mem).elim

/-- Grammar and the additional EL range condition.
Says: the chosen characteristics determine the profile fragments
exactly, subject to RL's separate vocabulary exclusion.
Does not say: testing productions alone establishes DL membership. -/
theorem fragment (p : WfIri) (S : Profile → Prop) (r : Profile) :
    r.fragment (axioms p S) ↔ S r ∧ (r = .rl → p.val ∉ rlUnsupportedProperties) := by
  have ranges : EL.RangeRestriction (axioms p S) := by
    rintro _ _ _ _ _ _ ⟨_,_,_,_,range,_⟩
    simp [axioms] at range
  cases r <;> simp [Profile.fragment,Profile.grammar,Profile.global,el,ql,rl,ranges,and_comm]

private theorem unannotated {d : DL.Source} (none : ∀ a, ¬ d.annotations a)
    (sub : ∀ a, d.axioms a → axioms p S a) (r : Profile) : r.annotations d := by
  have all (subject value) : AnnotationRules.onSource subject value d := by
    apply (AnnotationRules.source_iff _ _ _).mpr
    refine ⟨fun a ha => (none a ha).elim,?_⟩
    intro a ha
    rcases sub a ha with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
    all_goals
      refine ⟨?_,True.intro⟩
      rintro _ ⟨ann,mem,_⟩
      cases mem
  cases r with
  | el | ql => exact ⟨all _ _,all _ _⟩
  | rl => exact all _ _

/-- Exact profile membership for a resolved family.
Says: if the closure has the specified axioms and the sources have no
ontology annotations, only DL validity and the RL vocabulary proviso
remain in addition to the designated subset. Imports are allowed.
Does not say: every document or RDF mapping yields this family. -/
theorem conditions {Id V : Type} {F : DL.Family Id} {root : Id}
    (cover : F.axiomSet root = axioms p S)
    (none : ∀ o, Closure F.edge root o → ∀ a, ¬ (F.doc o).annotations a)
    (D : DS.DatatypeMap V) (r : Profile) :
    r.Conditions F D root ↔
      F.Conditions D root ∧ S r ∧ (r = .rl → p.val ∉ rlUnsupportedProperties) := by
  have fr : r.fragment (F.axiomSet root) ↔
      S r ∧ (r = .rl → p.val ∉ rlUnsupportedProperties) := cover ▸ fragment p S r
  constructor
  · intro h
    exact ⟨h.dl,fr.mp ⟨h.profile.grammar,h.profile.extra⟩⟩
  · rintro ⟨dl,yes⟩
    have f := fr.mpr yes
    refine ⟨dl,f.1,?_,f.2⟩
    intro o path
    apply unannotated (p := p) (S := S) (none o path)
    rw [← cover]
    exact fun _ ha => ⟨o,path,ha⟩

/-- Common interpretation.
Says: one modification of an interpretation is a model of all eight
axiom sets simultaneously. The choice of profiles makes no difference
to this particular model.
Does not say: the eight theories have the same class of models. -/
theorem common_model {V Obj Data : Type} {D : DS.DatatypeMap V}
    {v : DS.Vocabulary D} (I : DS.Interpretation v Obj Data) (hb : p ≠ DS.bottomObject)
    (S : Profile → Prop) : (I.withUniversalProperty p hb).Model (axioms p S) := by
  apply DS.Interpretation.satisfies_model
  apply I.universal_property_satisfies_chain hb
  rintro a (rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩) <;> simp

#print axioms characteristic
#print axioms common_model
#print axioms fragment
#print axioms conditions
end L4Factoidal.OWL.Profiles.Overlap
