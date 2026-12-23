/-
OWL 2 Profiles (Second Edition), §§2.2, 3.2, 4.2 and 6.
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/

Local productions concern written operands. The EL range condition
applies to a set of axioms across the axiom closure. Neither judgment
settles OWL 2 DL regularity, simplicity, annotation constraints or
entailment in a semantic regime.
-/
import L4Factoidal.OWL.ProfileELRange
import L4Factoidal.OWL.ProfileQL

namespace L4Factoidal.OWL.Profiles.Chains
open L4Factoidal.RDF Struct Struct.Structural

/-- EL requires named properties throughout. RL permits inverses
subject to the vocabulary restriction. QL only has the single-property
subproperty production, even when the written chain has length one. -/
theorem chain (anns : List Annotation) (ps : List ObjPropExpr) (p : ObjPropExpr) :
    let ax := Axiom.subObjectPropertyOf anns (.chain ps) p
    (EL.AxiomOk ax ↔ (2 ≤ ps.length ∧ ∀ q ∈ ps, NamedProp q) ∧ NamedProp p) ∧
    ¬ QL.AxiomOk ax ∧
    (RL.AxiomOk ax ↔ (2 ≤ ps.length ∧ ∀ q ∈ ps, RL.OPE q) ∧ RL.OPE p) := by
  dsimp only
  refine ⟨EL.chain_iff,?_,⟨?_,fun h => .subObjectPropertyOf h.1 h.2⟩⟩
  · intro h
    cases h
  · intro h
    cases h with
    | subObjectPropertyOf sub sup => exact ⟨sub,sup⟩

theorem transitive (anns : List Annotation) (p : ObjPropExpr) :
    let ax := Axiom.objectPropertyCharacteristic anns .transitive p
    (EL.AxiomOk ax ↔ NamedProp p) ∧ ¬ QL.AxiomOk ax ∧ (RL.AxiomOk ax ↔ RL.OPE p) := by
  dsimp only
  refine ⟨EL.characteristic_iff.trans (and_iff_right (.inr rfl)),?_,
    ⟨?_,fun ok => .objectPropertyCharacteristic (by decide) ok⟩⟩
  · intro h
    cases h with
    | objectPropertyCharacteristic kind => simp [QL.Characteristic] at kind
  · intro h
    cases h with
    | objectPropertyCharacteristic _ ok => exact ok

/-- Repeated written positions count towards the arity. The two forms
have the same local status even for an inverse or excluded property. -/
theorem repeated (anns : List Annotation) (p : ObjPropExpr) :
    let ax := Axiom.subObjectPropertyOf anns (.chain [p,p]) p
    let tr := Axiom.objectPropertyCharacteristic anns .transitive p
    (EL.AxiomOk ax ↔ EL.AxiomOk tr) ∧ (QL.AxiomOk ax ↔ QL.AxiomOk tr) ∧
      (RL.AxiomOk ax ↔ RL.AxiomOk tr) := by
  obtain ⟨el,ql,rl⟩ := chain anns [p,p] p
  obtain ⟨et,qt,rt⟩ := transitive anns p
  simp [el,ql,rl,et,qt,rt]

/-! ## EL imposed ranges (§2.2.6) -/

variable (Ax : Axiom → Prop) (anns : List Annotation)

/-- Only single-property inclusions are steps of the path used for
range inheritance. A chain can impose a new check but adds no step. -/
theorem reaches_add_chain (ps : List ObjPropExpr) (target : ObjPropExpr) (p q : WfIri) :
    EL.Reaches (fun ax => Ax ax ∨ ax = .subObjectPropertyOf anns (.chain ps) target) p q ↔
      EL.Reaches Ax p q := by
  constructor
  · intro h
    induction h with
    | self => exact .self
    | step _ edge ih =>
      obtain ⟨notes,e | e⟩ := edge
      · exact .step ih ⟨notes,e⟩
      · cases e
  · exact EL.Reaches.mono (fun _ => Or.inl)

theorem imposes_add_chain (ps : List ObjPropExpr) (target : ObjPropExpr) (p : WfIri)
    (c : ClassId) :
    EL.Imposes (fun ax => Ax ax ∨ ax = .subObjectPropertyOf anns (.chain ps) target) p c ↔
      EL.Imposes Ax p c := by
  simp [EL.Imposes,reaches_add_chain]

/-- The newly required comparison is between all ranges imposed on
the target and those imposed on the *last* property. The existing
chains must still satisfy their own checks. Arity is checked separately. -/
theorem range_add_chain_iff (ps : List ObjPropExpr) (last target : WfIri) :
    EL.RangeRestriction (fun ax => Ax ax ∨ ax =
      .subObjectPropertyOf anns (.chain (ps ++ [.prop last])) (.prop target)) ↔
      EL.RangeRestriction Ax ∧ ∀ c, EL.Imposes Ax target c → EL.Imposes Ax last c := by
  simp only [EL.RangeRestriction,imposes_add_chain]
  constructor
  · intro ok
    exact ⟨fun a xs l t h => ok a xs l t (.inl h),ok anns ps last target (.inr rfl)⟩
  · rintro ⟨old,new⟩ a xs l t (h | eq)
    · exact old a xs l t h
    · simp only [Axiom.subObjectPropertyOf.injEq,SubObjProp.chain.injEq,
        ObjPropExpr.prop.injEq] at eq
      obtain ⟨_,same,rfl⟩ := eq
      have tail := List.append_inj_right' same rfl
      simp only [List.cons.injEq,ObjPropExpr.prop.injEq,and_true] at tail
      exact tail.symm ▸ new

/-- Adding [p,q] ⊑ p passes the two EL axiom conditions exactly when
the original set passes and q already has every range imposed on p.
The class identifiers compare ranges up to structural equivalence. -/
theorem left_recursive_iff (p q : WfIri) :
    EL.Axioms (fun ax => Ax ax ∨ ax =
      .subObjectPropertyOf anns (.chain [.prop p,.prop q]) (.prop p)) ↔
      EL.Axioms Ax ∧ ∀ c, EL.Imposes Ax p c → EL.Imposes Ax q c := by
  have localOk : EL.AxiomSet (fun ax => ax =
      .subObjectPropertyOf anns (.chain [.prop p,.prop q]) (.prop p)) := by
    rintro _ rfl
    have named (u : WfIri) : NamedProp (.prop u) := ⟨u,rfl⟩
    simp [EL.chain_iff,named]
  unfold EL.Axioms
  rw [EL.AxiomSet.union_iff,and_iff_left localOk,and_assoc]
  exact and_congr Iff.rfl (range_add_chain_iff Ax anns [.prop p] q p)

/-- A path from q to p suffices, including the zero-step path for
[p,p] ⊑ p. Other sources of imposed ranges can also suffice. -/
theorem left_recursive_of_reaches {p q : WfIri} (path : EL.Reaches Ax q p) :
    EL.Axioms (fun ax => Ax ax ∨ ax =
      .subObjectPropertyOf anns (.chain [.prop p,.prop q]) (.prop p)) ↔ EL.Axioms Ax :=
  (left_recursive_iff Ax anns p q).trans (and_iff_left fun _ h => h.inherit path)

/-- A declared range of any reachable superproperty of p also has
to be imposed on q, even if no range is declared on p itself. -/
theorem inherited_range {p q r : WfIri} {notes : List Annotation} {d : ClassExpr}
    (ok : EL.RangeRestriction Ax)
    (link : Ax (.subObjectPropertyOf anns (.chain [.prop p,.prop q]) (.prop p)))
    (path : EL.Reaches Ax p r) (range : Ax (.objectPropertyRange notes (.prop r) d)) :
    EL.Imposes Ax q (classId d) :=
  ok anns [.prop p] q p link _ ((EL.Imposes.direct range).inherit path)

#print axioms chain
#print axioms transitive
#print axioms repeated
#print axioms reaches_add_chain
#print axioms imposes_add_chain
#print axioms range_add_chain_iff
#print axioms left_recursive_iff
#print axioms left_recursive_of_reaches
#print axioms inherited_range
end L4Factoidal.OWL.Profiles.Chains
