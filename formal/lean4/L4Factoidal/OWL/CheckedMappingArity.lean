/-
OWL 2 Structural Specification §3.6, CP 6. A mapped document can
still be structurally inadmissible. This client records an additional
obstruction alongside the CP 1–5 observation. The underlying graph
test is independent of the reader's selected axiom set.
-/
import L4Factoidal.OWL.CheckedMappingSound
import L4Factoidal.OWL.MappingArityFailureCheck

namespace L4Factoidal.OWL.CheckedStructure
open L4Factoidal.RDF Mapping RdfBased.JointDatatypes Conformance Profiles.Identification

structure DLObservation where
  observed : Observation
  arity : Bool

namespace Material

private def violates : Material → Bool
  | .graphs x => (FirstCheck.fetch x.files x.start).any ArityFailureCheck.checkGraph
  | _ => false

/-- Reserve the CP 6 diagnostic for roles with a mapped source. -/
def observeDL (r : FirstReading) (limits : Resolve.Limits) (m : Material) : DLObservation :=
  let obs := observe r limits m
  ⟨obs,obs.source?.isSome && violates m⟩

variable {m : Material} {r : FirstReading} {limits : Resolve.Limits} {d : RdfInput WfIri}

theorem arity_mapped (hit : (observeDL r limits m).arity = true) :
    ∃ s, observe r limits m = .mapped s := by
  cases eq : observe r limits m <;> simp [observeDL,eq,Observation.source?] at hit ⊢

/-- Soundness.
Says: given the caller's XML and graph link, the arity diagnostic
excludes every admissible selection for this role.
Does not say: rejecting just one candidate would suffice. -/
theorem arity_sound {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)
    (same : m.Matches d) (hit : (observeDL r limits m).arity = true)
    (O : DS.Ontology) : ¬ r.DLInput d v O := by
  have bad := (Bool.and_eq_true _ _).mp hit |>.2
  cases m with
  | missing | xml => contradiction
  | graphs x =>
    simp only [violates,Option.any_eq_true] at bad
    obtain ⟨g,found,ok⟩ := bad
    have read : d.fetch d.start = some g.denote := by
      have eq : d = x.input d.xml := same.2
      rw [eq]
      change x.retrieval.fetch x.start = some g.denote
      rw [x.fetch_eq,HeaderFailureCheck.den,found]
      rfl
    exact ((ArityFailureCheck.checkGraph_iff g).mp ok).no_input r read v O

#print axioms arity_mapped
#print axioms arity_sound
end Material

structure DLReport extends MappingReport where
  arity : Bool

def DLReport.answer (r : DLReport) (other : Option Failure := none) : Answer :=
  if r.arity then .error else r.toMappingReport.answer other

namespace Config
def requestDL (cfg : Config) (p : DLObservation) (q : Option DLObservation) : DLReport :=
  ⟨cfg.request p.observed (q.map DLObservation.observed), p.arity || q.any DLObservation.arity⟩

def inspectDL (cfg : Config) (t : Conformance.Task) (get : Purpose → DLObservation) : DLReport :=
  cfg.requestDL (get .premise) (t.goal.map get)

variable {cfg : Config} {r : FirstReading} {limits : Resolve.Limits}
    {m : Purpose → Material} {docs : Purpose → RdfInput WfIri}
    {t : Conformance.Task} {b : Bool} {other : Option Failure}

theorem inspectDL_base (cfg : Config) (t : Conformance.Task) (m : Purpose → Material)
    (r : FirstReading) (limits : Resolve.Limits) :
    (cfg.inspectDL t (fun role => Material.observeDL r limits (m role))).toMappingReport =
    cfg.inspect t (fun role => Material.observe r limits (m role)) := by
  simp [inspectDL,requestDL,inspect,Material.observeDL,Function.comp_def]

theorem arity_iff (cfg : Config) (t : Conformance.Task) (get : Purpose → DLObservation) :
    (cfg.inspectDL t get).arity = true ↔ ∃ role, t.uses role ∧ (get role).arity = true := by
  simp only [inspectDL,requestDL,Bool.or_eq_true,Option.any_eq_true,Option.map_eq_some_iff]
  constructor
  · rintro (hit | ⟨_,⟨role,used,rfl⟩,hit⟩)
    · exact ⟨_,.inl rfl,hit⟩
    · exact ⟨role,.inr used,hit⟩
  · rintro ⟨role,rfl | used,hit⟩
    · exact .inl hit
    · exact .inr ⟨_,⟨role,used,rfl⟩,hit⟩

/-- Exclusion.
Says: without an external failure, an Error from either stage excludes
every admissible Direct DL question for this task and vocabulary.
Does not say: every such error is a CP 1–5 population failure. -/
theorem rejectedDL {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)
    (same : ∀ role, t.uses role → (m role).Matches (docs role))
    (bad : (cfg.inspectDL t (fun role => Material.observeDL r limits (m role))).answer none =
      .error) : ¬ ∃ O, r.Question (I := fun _ => WfIri) v t docs O := by
  rw [DLReport.answer,inspectDL_base] at bad
  split at bad
  · rename_i hit
    obtain ⟨role,used,failed⟩ := (arity_iff ..).mp hit
    rintro ⟨O,inputs⟩
    exact Material.arity_sound v (same role used) failed _ (inputs role used)
  · exact (parsing_sound same ((error_iff ..).mp bad)).no_inputs v

/-- Refinement.
Says: definite replies still witness the requested truth value on
a DL reading of all required roles.
Does not say: the checker is complete. -/
theorem answeredDL {o : Options} (law : cfg.policy.Allows o)
    (same : ∀ role, t.uses role → (m role).Matches (docs role))
    (hit : (cfg.inspectDL t (fun role => Material.observeDL r limits (m role))).answer other =
      .definite b) :
    r.Answers (I := fun _ => WfIri) (JointScope.vocab o) t docs b := by
  rw [DLReport.answer,inspectDL_base] at hit
  split at hit
  · contradiction
  · exact answered law same hit

#print axioms inspectDL_base
#print axioms arity_iff
#print axioms rejectedDL
#print axioms answeredDL
end Config
end L4Factoidal.OWL.CheckedStructure
