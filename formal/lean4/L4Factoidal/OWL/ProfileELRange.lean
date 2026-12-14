/-
OWL 2 Profiles, second edition, §2.2.6.
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#Global_Restrictions

Ax is the set of axioms in one OWL 2 axiom closure. All names below
are object property IRIs. In a valid EL input each chain consists of
at least two named object properties. The grammar checks this separately.
-/
import L4Factoidal.OWL.StructuralEquivalence
import L4Factoidal.OWL.ProfileEL

namespace L4Factoidal.OWL.Profiles.EL
open L4Factoidal.RDF Struct Struct.Structural

variable (Ax : Axiom → Prop)

/-- Only simple SubObjectPropertyOf axioms supply edges. A chain,
equivalence or transitivity axiom is not a step in this definition. -/
def Edge (p q : WfIri) : Prop :=
  ∃ anns, Ax (.subObjectPropertyOf anns (.single (.prop p)) (.prop q))

/-- k ≥ 1 permits k = 1 and therefore a path of length zero. -/
inductive Reaches (p : WfIri) : WfIri → Prop where
  | self : Reaches p p
  | step {q r} : Reaches p q → Edge Ax q r → Reaches p r

def Imposes (p : WfIri) (c : ClassId) : Prop :=
  ∃ q, Reaches Ax p q ∧ ∃ anns d, Ax (.objectPropertyRange anns (.prop q) d) ∧ classId d = c

/-- Use the last property of each ordered chain. The range may have
been written in an equivalent form in a different ontology. -/
def RangeRestriction : Prop :=
  ∀ anns ps last target,
    Ax (.subObjectPropertyOf anns (.chain (ps ++ [.prop last])) (.prop target)) →
    ∀ c, Imposes Ax target c → Imposes Ax last c

def Axioms : Prop := AxiomSet Ax ∧ RangeRestriction Ax

variable {Ax} {p q r : WfIri} {c : ClassId}

theorem Reaches.trans (h : Reaches Ax p q) (k : Reaches Ax q r) : Reaches Ax p r := by
  induction k with
  | self => exact h
  | step _ e ih => exact .step ih e

theorem Imposes.inherit (h : Imposes Ax q c) (path : Reaches Ax p q) : Imposes Ax p c := by
  obtain ⟨r, tail, range⟩ := h
  exact ⟨r, path.trans tail, range⟩

theorem Imposes.direct {anns d} (h : Ax (.objectPropertyRange anns (.prop p) d)) :
    Imposes Ax p (classId d) := ⟨p, .self, anns, d, h, rfl⟩

theorem Reaches.mono {B : Axiom → Prop} (sub : ∀ a, Ax a → B a)
    (h : Reaches Ax p q) : Reaches B p q := by
  induction h with
  | self => exact .self
  | step _ h ih =>
    obtain ⟨anns, edge⟩ := h
    exact .step ih ⟨anns, sub _ edge⟩

theorem Imposes.mono {B : Axiom → Prop} (sub : ∀ a, Ax a → B a)
    (h : Imposes Ax p c) : Imposes B p c := by
  obtain ⟨q, path, anns, d, range, rfl⟩ := h
  exact ⟨q, path.mono sub, anns, d, sub _ range, rfl⟩

#print axioms Imposes.inherit
#print axioms Imposes.mono

end L4Factoidal.OWL.Profiles.EL
