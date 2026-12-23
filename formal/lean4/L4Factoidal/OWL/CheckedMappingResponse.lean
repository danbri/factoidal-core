/-
A partial Direct checker for mapped RDF/XML inputs. An obstruction at
a required role takes precedence over a missing reading at the other.
An unsuccessful search supplies neither a reason for Error nor a
semantic answer. See Conformance (2012) §§2.2.1 and 3.1.2.
-/
import L4Factoidal.OWL.CheckedMapping
import L4Factoidal.OWL.CheckedSelection

namespace L4Factoidal.OWL.CheckedStructure
open L4Factoidal.RDF Mapping Conformance Profiles.Identification

def Observation.source? : Observation → Option Source
  | .mapped s => some s
  | _ => none

def Observation.failed : Observation → Bool
  | .blocked _ => true
  | _ => false

structure MappingReport where
  review : Review
  parsing : Bool

def MappingReport.answer (r : MappingReport) (other : Option Failure := none) : Answer :=
  response (if r.parsing then some .parsing else other) r.review.answer

def Config.request (cfg : Config) (p : Observation) (q : Option Observation) : MappingReport :=
  ⟨cfg.ask p.source? (q.map Observation.source?), p.failed || q.any Observation.failed⟩

def Config.inspect (cfg : Config) (t : Conformance.Task) (get : Purpose → Observation) :
    MappingReport :=
  cfg.request (get .premise) (t.goal.map get)

namespace Config
variable (cfg : Config) (t : Conformance.Task) (get : Purpose → Observation)

/-- Representation.
Says: The checked structural review sees only the required roles.
Does not say: A missing source is an empty ontology. -/
theorem review_eq :
    (cfg.inspect t get).review = cfg.reading t (fun role => (get role).source?) := by
  simp [inspect,request,reading,Function.comp_def]

/-- Characterisation.
Says: Parsing failures recorded here come exactly from positive
obstruction findings in a required document.
Does not say: This checker detects every possible parsing failure. -/
theorem parsing_iff :
    (cfg.inspect t get).parsing = true ↔
      ∃ role, t.uses role ∧ ∃ why, get role = .blocked why := by
  have test (role) : (get role).failed = true ↔ ∃ why, get role = .blocked why := by
    cases get role <;> simp [Observation.failed]
  simp only [inspect,request,Bool.or_eq_true,Option.any_eq_true,Option.map_eq_some_iff]
  constructor
  · rintro (bad | ⟨x,⟨role,used,rfl⟩,bad⟩)
    · exact ⟨_,.inl rfl,(test _).mp bad⟩
    · exact ⟨role,.inr used,(test _).mp bad⟩
  · rintro ⟨role,rfl | used,bad⟩
    · exact .inl ((test _).mpr bad)
    · exact .inr ⟨_,⟨role,used,rfl⟩,(test _).mpr bad⟩

variable {cfg t get} {r : FirstReading} {limits : Resolve.Limits}
  {m : Purpose → Material} {docs : Purpose → RdfInput WfIri}

/-- Obstruction.
Says: Whenever this checker records a parsing failure, no family of
DL inputs exists on this reading of the supplied documents.
Does not say: An earlier stage actually supplied all required bytes. -/
theorem parsing_sound (same : ∀ role, t.uses role → (m role).Matches (docs role))
    (bad : (cfg.inspect t (fun role => Material.observe r limits (m role))).parsing = true) :
    FirstReading.TaskBlocked (I := fun _ => WfIri) r t docs := by
  obtain ⟨role,used,why,hit⟩ := (parsing_iff ..).mp bad
  exact ⟨role,used,Material.blocked (same role used) hit⟩

/-- Error precedence.
Says: A certified obstruction at any used role forces Error for the
request even if another failure was also supplied.
Does not say: Failure to obtain a model is a parsing error. -/
theorem parsing_error {role : Purpose} {why : TaskCheck.Obstruction}
    (used : t.uses role) (hit : get role = .blocked why) (other : Option Failure) :
    (cfg.inspect t get).answer other = .error := by
  have h := (parsing_iff cfg t get).mpr ⟨role,used,why,hit⟩
  simp [MappingReport.answer,h,response]

/-- Response classification.
Says: In the absence of a separate failure Error requires a certified
obstruction. An incomplete reader on its own cannot justify Error.
Does not say: All failures are recoverable. -/
theorem error_iff (cfg : Config) (t : Conformance.Task) (get : Purpose → Observation) :
    (cfg.inspect t get).answer none = .error ↔ (cfg.inspect t get).parsing = true := by
  cases h : (cfg.inspect t get).parsing <;>
    cases e : (cfg.inspect t get).review.answer <;> simp [MappingReport.answer,h,e,response]

end Config

#print axioms Config.review_eq
#print axioms Config.parsing_iff
#print axioms Config.parsing_sound
#print axioms Config.parsing_error
#print axioms Config.error_iff
end L4Factoidal.OWL.CheckedStructure
