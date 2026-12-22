/-
OWL 2 Structural Specification §3.6 and Conformance §§2.1–2.2.1
(2012). The Table 5 interpretation governs every document in CP 3.
The language conditions themselves, including the extra restrictions
for each profile, remain fixed.
-/
import L4Factoidal.OWL.MappingFirstFamily
import L4Factoidal.OWL.MappingConformance

namespace L4Factoidal.OWL.Mapping.FirstReading
open L4Factoidal.RDF Struct Struct.Imports Conformance Profiles

variable {Id V : Type} (r : FirstReading) (d : RdfInput Id) (standard : DS.DatatypeMap V)

/-- Project the written documents of the structural family. Canonical
parsing only observes these values inside the imports closure. -/
def admits (condition : DL.Family Id → Id → Prop) : Prop :=
  ∃ (F : Index Id) (root : Id) (S : DL.Family Id),
    F.resolve = d.resolve ∧
    r.Populated F d.fetch d.start root (Index.project ∘ S.doc) ∧
    (∀ x, Closure F.edge root x → ∀ i, (F.header x).imports i → S.resolve i = F.resolve i) ∧
    condition S root

def document : OWL2Document where
  full := d.xml
  dlRestrictions := r.admits d (fun S root => S.Conditions standard root)
  elRestrictions := r.admits d (fun S root => Profile.el.Conditions S standard root)
  qlRestrictions := r.admits d (fun S root => Profile.ql.Conditions S standard root)
  rlRestrictions := r.admits d (fun S root => Profile.rl.Conditions S standard root)

theorem profile_iff (p : Profile) :
    (r.document d standard).inLanguage p.language ↔
      d.xml ∧ r.admits d (fun S root => p.Conditions S standard root) := by
  have dl : r.admits d (fun S root => p.Conditions S standard root) →
      r.admits d (fun S root => S.Conditions standard root) := by
    rintro ⟨F,root,S,res,pop,links,valid⟩
    exact ⟨F,root,S,res,pop,links,valid.dl⟩
  cases p <;> exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,dl h.2,h.2⟩⟩

/-- Characterise equality of all language and checker input conditions
from agreement with the base population relation for this retrieval. -/
def Agrees : Prop :=
  ∀ (F : Index Id) (root : Id) (doc : Id → StructuralOntology),
    r.Populated F d.fetch d.start root doc ↔ F.Populated d.fetch d.start root doc

theorem admits_iff (same : r.Agrees d) (P : DL.Family Id → Id → Prop) :
    r.admits d P ↔ d.admits P := by
  constructor
  · rintro ⟨F,root,S,res,pop,links,cond⟩
    exact ⟨F,root,_,S,res,⟨(same ..).mp pop,fun _ _ => rfl,links⟩,cond⟩
  · rintro ⟨F,root,doc,S,res,link,cond⟩
    refine ⟨F,root,S,res,(same ..).mpr ?_,link.resolves,cond⟩
    refine ⟨link.mapping.toAnalyzed,fun x path => ?_⟩
    rw [Function.comp_apply,link.written x path]
    exact link.mapping.parsed x path

theorem document_eq (same : r.Agrees d) : r.document d standard = d.document standard := by
  simp only [document,RdfInput.document,RdfInput.dlStructure,RdfInput.profileStructure,
    admits_iff r d same]

theorem document_iriOrBlank : document .iriOrBlank d standard = d.document standard :=
  document_eq _ _ _ (fun F root doc => populated_iriOrBlank F d.start root doc)

theorem document_of_family (same : FamilySame d.fetch) :
    document .anyObject d standard = d.document standard :=
  document_eq _ _ _ (fun F _ _ => populated_of_family F same)

#print axioms profile_iff
#print axioms admits_iff
#print axioms document_eq
#print axioms document_iriOrBlank
#print axioms document_of_family
end L4Factoidal.OWL.Mapping.FirstReading
