/-
OWL 2 Conformance §§2.1.1 and 3.2.6, Mapping to RDF Graphs §3 (2012).
An obstruction to every population at a required RDF/XML input
excludes a positive profile identification, whatever the other
documents, their selected roots or the profile-specific grammar.
-/
import L4Factoidal.OWL.ProfileReadings
import L4Factoidal.OWL.MappingTaskDomain

namespace L4Factoidal.OWL.Mapping.FirstReading
open Struct Struct.Imports Profiles Profiles.Identification

variable {Id V : Type} (r : FirstReading) (d : RdfInput Id)

/-- A family candidate at a particular root, before CP 6. -/
def Candidate (root : Id) (S : DL.Family Id) : Prop :=
  ∃ F : Index Id, F.resolve = d.resolve ∧
    r.Populated F d.fetch d.start root (Index.project ∘ S.doc) ∧
    ∀ x, Closure F.edge root x → ∀ i, (F.header x).imports i → S.resolve i = F.resolve i

theorem admits_candidate (P : DL.Family Id → Id → Prop) :
    r.admits d P ↔ ∃ root S, r.Candidate d root S ∧ P S root := by
  constructor
  · rintro ⟨F,root,S,res,pop,links,ok⟩
    exact ⟨root,S,⟨F,res,pop,links⟩,ok⟩
  · rintro ⟨root,S,⟨F,res,pop,links⟩,ok⟩
    exact ⟨F,root,S,res,pop,links,ok⟩

theorem profile_candidate_iff (D : DS.DatatypeMap V) (p : Profile) :
    (r.document d D).inLanguage p.language ↔
      d.xml ∧ ∃ root S, r.Candidate d root S ∧ p.Conditions S D root := by
  rw [profile_iff,admits_candidate]

variable {r d} {t : Test Id} {input : Identification.Input Id} {mapping : Prop}

theorem Blocked.no_candidate (bad : r.Blocked d) (syntaxOk : d.xml) :
    ∀ root S, ¬ r.Candidate d root S := by
  rintro root S ⟨F,res,pop,_⟩
  exact bad ⟨syntaxOk,F,root,_,res,pop⟩

theorem Blocked.no_profile (bad : r.Blocked d) (D : DS.DatatypeMap V) (p : Profile) :
    ¬ (r.document d D).inLanguage p.language := by
  rw [profile_candidate_iff]
  rintro ⟨xml,root,S,pop,_⟩
  exact bad.no_candidate xml root S pop

/-- The candidate relation may impose additional requirements or
different formats on other inputs. Only this document needs the link
to the population relation and the syntax judgement. -/
theorem Blocked.no_identification (bad : r.Blocked d)
    (required : t.Required input) (form : input.form = .rdfXml d.xml mapping)
    {candidate : Identification.Input Id → DL.Family Id → Prop}
    (correct : ∀ S, candidate input S → r.Candidate d input.root S)
    (iri : String → Prop) (D : DS.DatatypeMap V) (p : Profile) :
    ¬ t.AdmitsProfile iri D p candidate := by
  intro all
  obtain ⟨S,mem,ok⟩ := all input required
  have xml := ok.1.1
  rw [form] at xml
  exact bad.no_candidate xml.1 _ S (correct S mem)

#print axioms admits_candidate
#print axioms profile_candidate_iff
#print axioms Blocked.no_candidate
#print axioms Blocked.no_profile
#print axioms Blocked.no_identification
end L4Factoidal.OWL.Mapping.FirstReading
