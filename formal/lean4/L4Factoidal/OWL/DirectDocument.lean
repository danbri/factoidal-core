/-
OWL 2 Conformance (Second Edition) §§2.1.1, 2.2.1, 3.1.2 and 3.2.
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/
Structural Specification §§3.6–3.7, 5.8.1.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

A supplied document has its own syntax, purpose and candidate families.
The relation between the document and the populated families is a
parameter. The document conditions, closure and scope concern one and
the same family. No reader, recovery policy or catalogue is assumed.
-/
import L4Factoidal.OWL.DirectTestForms
import L4Factoidal.OWL.DirectVocabularyExtension
import L4Factoidal.OWL.ProfileReadings
import L4Factoidal.OWL.StandaloneIdentity

namespace L4Factoidal.OWL.Conformance.DLDocument
open Profiles Profiles.Identification Struct Struct.Structural

variable {Id V : Type} (iri : String → Prop)
    (candidate : Input Id → DL.Family Id → Prop) (D : DS.DatatypeMap V)

/-- A failed input condition in every candidate family. The relation
may have no candidates or it may have many. -/
def Excluded (d : Input Id) : Prop :=
  ∀ F, candidate d F → ¬ d.InDL iri F D

/-- Structural agreement on the designated source. Equal logical
consequences alone do not imply this, as declarations matter. -/
def Represents (d : Input Id) (s : DL.Source) : Prop :=
  ∀ F, candidate d F → ontologyId (F.doc d.root) = ontologyId s

variable {D} (v : DS.Vocabulary D)

/-- Document relation for Task.Selects. The proposed theory is the
complete axiom closure used by the DL judgement. -/
def Denotes (d : Input Id) (O : DS.Ontology) : Prop :=
  ∃ F, candidate d F ∧ d.InDL iri F D ∧ F.axiomSet d.root = O ∧
    DS.VocabularyExtension.Scoped v O

variable {iri candidate} {d : Input Id} {s : DL.Source}

/-- Syntax.
Says: a Functional-Style Syntax header violating §3.7 prevents DL
membership for every proposed family independently of the body.
Does not say: a reader's failure to extract a header proves a violation. -/
theorem excluded_header {ds : List FS.Prefix.Declaration} {grammar : Prop}
    (form : d.form = .functional ds grammar) (bad : ¬ FS.Prefix.Valid iri ds) :
    Excluded iri candidate D d := by
  intro F _ ok
  have valid := ok.1.1
  rw [form] at valid
  exact bad valid.1

/-- Mandatory entity typing.
Says: one standalone representative with a missing required declaration
excludes every candidate having its structural identity.
Does not say: the root alone determines typing when it has imports. -/
theorem Represents.excluded_typing (same : Represents candidate d s)
    (none : ∀ i, ¬ s.imports i) (bad : ¬ DL.Typing (ontologyId s).axioms) :
    Excluded iri candidate D d := by
  intro F mem ok
  exact DL.Family.no_conditions_of_typing (same F mem) none bad ok.2

/-- Profile consequence.
Says: an excluded required document prevents positive identification
of the test in any OWL 2 DL profile.
Does not say: an unused form is a required input. -/
theorem Excluded.no_profile {test : Test Id} (bad : Excluded iri candidate D d)
    (req : test.Required d) (p : Profile) : ¬ test.AdmitsProfile iri D p candidate := by
  intro admitted
  obtain ⟨F,mem,ok⟩ := admitted d req
  exact bad F mem ⟨ok.1,ok.2.dl⟩

theorem Excluded.no_theory (bad : Excluded iri candidate D d) (O : DS.Ontology) :
    ¬ Denotes iri candidate v d O := by
  rintro ⟨F,mem,ok,_⟩
  exact bad F mem ok

/-- Coverage.
Says: excluding every supplied alternative for one required role in one
normative form precludes a selection for the whole task.
Does not say: failure on one of several alternatives is enough. -/
theorem no_selection {t : Task} {test : Test Id} {form : Profiles.Identification.Syntax}
    {role : Purpose} (norm : test.normative form) (used : t.uses role)
    (bad : ∀ doc, test.supplied doc → doc.form.kind = form → doc.purpose = role →
      Excluded iri candidate D doc) (chosen : Task.Readings) :
    ¬ t.Selects test (Denotes iri candidate v) chosen :=
  Task.no_selection t test _ chosen norm used
    (fun doc supplied syntaxEq purpose => (bad doc supplied syntaxEq purpose).no_theory v)

#print axioms excluded_header
#print axioms Represents.excluded_typing
#print axioms Excluded.no_profile
#print axioms Excluded.no_theory
#print axioms no_selection
end L4Factoidal.OWL.Conformance.DLDocument
