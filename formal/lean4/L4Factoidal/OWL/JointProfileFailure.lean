/-
Lift an input finding to the whole profile identification test.
A missing result says nothing. A finding covers the default mapping.
The comparison bit is needed for the broader Table 5 interpretation.
-/
import L4Factoidal.OWL.ProfileInputFailure
import L4Factoidal.OWL.MappingTaskCheck

namespace L4Factoidal.OWL.Mapping.TaskCheck
open Struct Profiles

variable {Id V : Type} {r : FirstReading} {d : RdfInput Id}
    {input : Input} {f : Finding} {t : Identification.Test Id}
    {doc : Identification.Input Id} {mapping : Prop}

theorem profile_excluded (source : input.matches d) (hit : inspect input = some f)
    (reading : f.covers r) (D : DS.DatatypeMap V) (p : Profile) :
    ¬ (r.document d D).inLanguage p.language :=
  (sound source hit reading).no_profile D p

theorem profile_test (source : input.matches d) (hit : inspect input = some f)
    (reading : f.covers r) (req : t.Required doc) (form : doc.form = .rdfXml d.xml mapping)
    {candidate : Identification.Input Id → DL.Family Id → Prop}
    (correct : ∀ S, candidate doc S → r.Candidate d doc.root S)
    (iri : String → Prop) (D : DS.DatatypeMap V) (p : Profile) :
    ¬ t.AdmitsProfile iri D p candidate :=
  (sound source hit reading).no_identification req form correct iri D p

/-- Even if the two variants differ on this retrieval, the default
document judgement is excluded by the primary finding. -/
theorem default_profile (source : input.matches d) (hit : inspect input = some f)
    (D : DS.DatatypeMap V) (p : Profile) :
    ¬ (d.document D).inLanguage p.language := by
  rw [← FirstReading.document_iriOrBlank]
  exact profile_excluded source hit (.inl rfl) D p

#print axioms profile_excluded
#print axioms profile_test
#print axioms default_profile
end L4Factoidal.OWL.Mapping.TaskCheck
