/-
OWL 2 Profiles §§2–4 and 6 and OWL 2 Conformance §§2.1.1 and 3.2.6.
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/

The input is a family of canonical structural objects with the
anonymous individuals already standardised apart. The family supplies
its own resolution of imports. A profile places further conditions on
a DL ontology. Whether a particular document yields these structural
objects is a separate question.
-/
import L4Factoidal.OWL.ProfileELRange
import L4Factoidal.OWL.ProfileQL
import L4Factoidal.OWL.ProfileAnnotations
import L4Factoidal.OWL.ProfileVocabulary
import L4Factoidal.OWL.DLImports
import L4Factoidal.OWL.ConformanceSpec

namespace L4Factoidal.OWL.Profiles
open Struct Struct.Imports

/-- The profiles specified by the 11 December 2012 Recommendation. -/
inductive Profile where
  | el | ql | rl
  deriving DecidableEq, Repr

namespace Profile

def language : Profile → Conformance.Language
  | .el => .el
  | .ql => .ql
  | .rl => .rl

theorem recognised (p : Profile) : Conformance.Edition.owl2012.hasLanguage p.language := by
  cases p <;> simp [language, Conformance.Edition.hasLanguage]

def grammar : Profile → (Axiom → Prop) → Prop
  | .el => EL.AxiomSet
  | .ql => QL.AxiomSet
  | .rl => RL.AxiomSet

def annotations : Profile → DL.Source → Prop
  | .el => EL.Annotations
  | .ql => QL.Annotations
  | .rl => RL.Annotations

/-- EL §2.2.6 is additional to the DL constraints. The other profiles
add no further property chain range condition. -/
def global : Profile → (Axiom → Prop) → Prop
  | .el => EL.RangeRestriction
  | .ql | .rl => fun _ => True

def fragment (p : Profile) (Ax : Axiom → Prop) : Prop :=
  p.grammar Ax ∧ p.global Ax

variable {Id V : Type} (p : Profile) (F : DL.Family Id)

/-- Local grammar is checked on the sources of the axiom closure.
Keep annotations with their own source. The additional range rule is
applied to the complete closure, including cross-document paths. -/
structure Restrictions (root : Id) : Prop where
  grammar : p.grammar (F.axiomSet root)
  annotations : ∀ o, Closure F.edge root o → p.annotations (F.doc o)
  extra : p.global (F.axiomSet root)

/-- Membership at the designated root. The reference map and
canonical parsing obligations are as in DL.Family.Conditions. -/
structure Conditions (standard : DS.DatatypeMap V) (root : Id) : Prop where
  dl : F.Conditions standard root
  profile : p.Restrictions F root

/-- Requiring each imported ontology to qualify independently is a
separate statement. For example, an importer can itself supply a
missing range required by a chain in another source. -/
def EverySource (standard : DS.DatatypeMap V) (root : Id) : Prop :=
  ∀ o, Closure F.edge root o → p.Conditions F standard o

theorem grammar_iff (root : Id) :
    p.grammar (F.axiomSet root) ↔
      ∀ o, Closure F.edge root o → p.grammar (F.doc o).axioms := by
  cases p <;> simp only [grammar, EL.AxiomSet, QL.AxiomSet, RL.AxiomSet]
  all_goals
    constructor
    · exact fun h o path a ha => h a ⟨o, path, ha⟩
    · rintro h a ⟨o, path, ha⟩
      exact h o path a ha

theorem everySource_iff (standard : DS.DatatypeMap V) (root : Id) :
    p.EverySource F standard root ↔ p.Conditions F standard root ∧
      ∀ o, Closure F.edge root o → p.global (F.axiomSet o) := by
  constructor
  · exact fun h => ⟨h root .self, fun o path => (h o path).profile.extra⟩
  · rintro ⟨h, extra⟩ o path
    have trans (i : Id) (step : Closure F.edge o i) : Closure F.edge root i := by
      induction step with
      | self => exact path
      | step _ e ih => exact .step ih e
    exact ⟨h.dl.imported path, (p.grammar_iff F o).mpr
      (fun i step => (p.grammar_iff F root).mp h.profile.grammar i (trans i step)),
      fun i step => h.profile.annotations i (trans i step), extra o path⟩

theorem inherited {standard : DS.DatatypeMap V} {root : Id} (ne : p ≠ .el)
    (h : p.Conditions F standard root) : p.EverySource F standard root := by
  apply (p.everySource_iff F standard root).mpr
  exact ⟨h, fun _ _ => by cases p <;> first | contradiction | trivial⟩

/-- Conformance §3.2.6 quantifies over input ontologies. A conclusion
cannot provide missing profile conditions to the premise. -/
def Inputs (standard : DS.DatatypeMap V) (roots : Id → Prop) : Prop :=
  ∀ o, roots o → p.Conditions F standard o

theorem inputs_pair (standard : DS.DatatypeMap V) (a b : Id) :
    p.Inputs F standard (fun o => o = a ∨ o = b) ↔
      p.Conditions F standard a ∧ p.Conditions F standard b := by
  simp [Inputs, or_imp, forall_and]

end Profile

/-- Supply the RDF/XML syntax and canonical mapping judgements
separately. This relation does not assume any particular parser. -/
def document {Id V : Type} (F : DL.Family Id) (standard : DS.DatatypeMap V) (root : Id)
    (xml mapped : Prop) : Conformance.OWL2Document where
  full := xml
  dlRestrictions := mapped ∧ F.Conditions standard root
  elRestrictions := Profile.el.Restrictions F root
  qlRestrictions := Profile.ql.Restrictions F root
  rlRestrictions := Profile.rl.Restrictions F root

theorem inLanguage_iff {Id V : Type} (F : DL.Family Id) (standard : DS.DatatypeMap V)
    (root : Id) (xml mapped : Prop) (p : Profile) :
    (document F standard root xml mapped).inLanguage p.language ↔
      xml ∧ mapped ∧ p.Conditions F standard root := by
  have unfoldConditions : p.Conditions F standard root ↔
      F.Conditions standard root ∧ p.Restrictions F root :=
    ⟨fun h => ⟨h.dl, h.profile⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [unfoldConditions]
  cases p <;> simp [document, Profile.language, Conformance.OWL2Document.inLanguage, and_assoc]

#print axioms Profile.grammar_iff
#print axioms Profile.everySource_iff
#print axioms Profile.inputs_pair
#print axioms inLanguage_iff

end L4Factoidal.OWL.Profiles
