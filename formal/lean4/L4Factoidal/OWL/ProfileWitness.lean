/-
OWL 2 Structural Specification §§3, 5.8, 9.2 and 11.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
OWL 2 Profiles §§1–4.
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/

Concrete standalone structures for comparing profile membership. Use
the proved finite structural check for the DL conditions, and discharge
the datatype-map obligations separately.
-/
import L4Factoidal.OWL.ProfileConditions
import L4Factoidal.OWL.FamilySyntaxCheck

namespace L4Factoidal.OWL.Profiles.Witness
open L4Factoidal.RDF Struct Struct.DL Struct.Structural FamilySyntaxCheck

def role : WfIri := ⟨"urn:example:p",rfl⟩

/-- Each absent profile selects an axiom excluded by its grammar.
The chain uses the transitivity case of the DL regularity condition. -/
def sample (el ql rl : Bool) : Ontology :=
  { axioms := [.declaration [] .objectProperty role] ++
      (if el then [] else [.objectPropertyCharacteristic [] .symmetric (.prop role)]) ++
      (if ql then [] else [.subObjectPropertyOf [] (.chain [.prop role,.prop role]) (.prop role)]) ++
      (if rl then [] else [.objectPropertyCharacteristic [] .reflexive (.prop role)]) }

/-- Source membership.
Says: apart from one declaration the source contains exactly the selected
object property axioms.
Does not say: the resulting axiom set is in a particular profile. -/
theorem mem_sample (el ql rl : Bool) (a : Axiom) :
    (sample el ql rl).written.axioms a ↔
      a = .declaration [] .objectProperty role ∨
      (el = false ∧ a = .objectPropertyCharacteristic [] .symmetric (.prop role)) ∨
      (ql = false ∧ a = .subObjectPropertyOf [] (.chain [.prop role,.prop role]) (.prop role)) ∨
      (rl = false ∧ a = .objectPropertyCharacteristic [] .reflexive (.prop role)) := by
  cases el <;> cases ql <;> cases rl <;> simp [sample,Ontology.written]

private def report (doc : Ontology) : Report :=
  review () [()] List.mem_cons_self (fun _ => doc) (fun _ _ => doc)

-- The only possible chain has exactly the two ordered operands [p,p].
-- §11.2 exempts this case from all strict comparisons.
private theorem regular (el ql rl : Bool) :
    (report (sample el ql rl)).regular = true := by
  apply (RoleHierarchy.check_iff (sample el ql rl)).mpr
  apply regular_of_no_comparisons
  rintro p q ⟨anns,ps,⟨a,h,eq⟩,_,required⟩
  rcases (mem_sample el ql rl a).mp h with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases eq
  exact required.2.1 rfl

private theorem structural (el ql rl : Bool) :
    (report (sample el ql rl)).mandatory = true := by
  rw [Report.mandatory,Report.closures,Report.globals,regular]
  cases el <;> cases ql <;> cases rl <;> decide +kernel

/-- DL validity.
Says: each of the eight standalone families meets the DL conditions
for any datatype map with the standard names.
Does not say: a particular serialisation maps to the family. -/
theorem dl {V : Type} (D : DS.DatatypeMap V) (names : D.names = Struct.DL.StandardDatatype)
    (el ql rl : Bool) : (single (sample el ql rl)).Conditions D () := by
  have hit : standalone (sample el ql rl) = some (report (sample el ql rl)) := rfl
  refine (standalone_conditions hit D).mpr ⟨structural el ql rl,names,?_,?_,?_⟩
  · intro i path a h
    rcases (mem_sample el ql rl a).mp h with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
      simp [DS.Scope.axiom,DS.Scope.prop,allNames]
  · intro i path a h
    exact False.elim (List.not_mem_nil h)
  · intro i path a h
    rcases (mem_sample el ql rl a).mp h with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
      simp [AxiomAnnotations,Datatype.annotations,axiomId,images,image,members]

#print axioms mem_sample
#print axioms dl

end L4Factoidal.OWL.Profiles.Witness
