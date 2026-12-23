/-
CP 2 controls. A imports B, and B either imports C or points back
to A. C has the same ambiguous header in both retrieval snapshots.
-/
import L4Factoidal.OWL.MappingImportFailure
import L4Factoidal.OWL.MappingHeaderFailureCheck
import L4Factoidal.OWL.MappingResolveConformance

namespace L4Factoidal.OWL.Mapping.ImportFailureTests
open L4Factoidal.RDF Struct.Imports Profiles.Identification RdfInput HeaderFailureCheck

private def a : WfIri := ⟨"urn:doc:a",rfl⟩
private def b : WfIri := ⟨"urn:doc:b",rfl⟩
private def c : WfIri := ⟨"urn:doc:c",rfl⟩

private def link (x y : WfIri) : List Triple :=
  [typeTriple (.iri x) owlOntology,⟨.iri x,owlImports,.iri y⟩]

private def ambiguous : FiniteGraph :=
  .ofList [typeTriple (.iri c) owlOntology,typeTriple (.bnode "other") owlOntology]

private def files (next : WfIri) (last : Option FiniteGraph) : Resolve.Retrieval where
  resolve := some
  load i := if i = a then some (.ofList (link a b)) else
    if i = b then some (.ofList (link b next)) else if i = c then last else none

private theorem forced (load : Fetch) (x y : WfIri)
    (read : load x = some (.ofList (link x y)))
    (fixed : noMerges load (.ofList (link x y)) = true)
    (matchHeader : extractHeader (link x y) = some ⟨.iri x,none,[y],[]⟩) :
    ForcedImport (den load) x y := by
  let h : HeaderResult := ⟨.iri x,none,[y],[]⟩
  refine ⟨_,h.header,?_,(noMerges_iff ..).mp fixed,?_,List.mem_singleton.mpr rfl⟩
  · simp [den,read]
  · exact (extractHeader_iff _ _).mp ⟨h,matchHeader,rfl⟩

private theorem two_steps (last : Option FiniteGraph)
    (stable : noMerges (files c last).load (.ofList (link b c)) = true) :
    Closure (ForcedImport (files c last).fetch) a c := by
  let load := (files c last).load
  exact .step (.step .self (forced load a b rfl rfl rfl)) (forced load b c rfl stable rfl)

private def broken := (files c (some ambiguous)).source a True
private def unavailable := (files c none).source a True
private def unresolved : RdfInput WfIri :=
  { unavailable with resolve := fun i => if i = c then none else some i }

theorem bad_header : broken.AnalysisFailure := by
  obtain ⟨stable,bad⟩ := (blocked_iff (files c (some ambiguous)).load ambiguous).mp (by decide)
  exact AnalysisFailure.of_header (two_steps _ rfl) rfl stable bad

theorem missing_graph : unavailable.AnalysisFailure :=
  AnalysisFailure.of_unavailable (two_steps none rfl) rfl

theorem missing_resolution : unresolved.AnalysisFailure :=
  AnalysisFailure.of_unresolved (two_steps none rfl) rfl

example : broken.PopulationFailure := bad_header.populationFailure
example (r : FirstReading) : r.Blocked unavailable := missing_graph.blocked r

-- Redirect the second import to A. A and B form a genuine cycle,
-- and C remains available with the same defective header.
private def cycle := files a (some ambiguous)
private def valid := cycle.source a True

example : ForcedImport cycle.fetch a b ∧ ForcedImport cycle.fetch b a :=
  ⟨forced cycle.load a b rfl rfl rfl,forced cycle.load b a rfl rfl rfl⟩

#guard (Resolve.read cycle ⟨2,1⟩ a).toOption.isSome
#guard match Resolve.read cycle ⟨1,1⟩ a with
  | .error (.documentLimit _) => true
  | _ => false

private theorem only_target {x y z : WfIri}
    (read : cycle.fetch x = some (.ofList (link x y))) (edge : ForcedImport cycle.fetch x z) :
    z = y := by
  obtain ⟨_,h,found,_,unique,used⟩ := edge
  have hit := (unique.1.2.2.2 z).mp used
  rw [Option.some.inj (found.symm.trans read)] at hit
  simp [link,typeTriple,show owlImports ≠ rdfType by decide] at hit
  exact hit.2

theorem unreachable : ¬ Closure (ForcedImport cycle.fetch) a c := by
  intro path
  have visited := least (edge := ForcedImport cycle.fetch) (root := a)
    (S := fun x => x = a ∨ x = b) (.inl rfl) (by
      rintro x y (rfl | rfl) edge
      · exact .inr (only_target rfl edge)
      · exact .inl (only_target rfl edge)) c path
  exact (by decide : ¬ (c = a ∨ c = b)) visited

-- A failed conclusion blocks the entailment task in both readings.
-- Consistency uses only the premise.
private def docs : Purpose → RdfInput WfIri
  | .conclusion => broken
  | _ => valid

theorem blocked_positive (r : FirstReading) :
    r.TaskBlocked (I := fun _ => WfIri) .positive docs :=
  AnalysisFailure.taskBlocked (role := .conclusion) bad_header (.inr rfl) r

example (out : Resolve.Result cycle a) :
    ¬ FirstReading.TaskBlocked (I := fun _ => WfIri) .iriOrBlank .consistency docs := by
  rw [FirstReading.taskBlocked_iff,FirstReading.blocked_iriOrBlank]
  rintro ((invalid | bad) | ⟨_,impossible,_⟩)
  · exact invalid trivial
  · exact bad ⟨out.index,out.root,_,out.resolution,out.mapping⟩
  · contradiction

-- Replacing C with a headerless document makes it an include.
-- The raw owl:imports edge no longer supports the second path step.
private def included := files c (some (.ofList [typeTriple (.iri c) owlClass]))

example : ¬ ForcedImport included.fetch b c := by
  rintro ⟨g,_,read,fixed,_⟩
  have eq : g = .ofList (link b c) := Option.some.inj read.symm
  subst g
  have hit := (noMerges_iff included.load (.ofList (link b c))).mpr fixed
  contradiction

#print axioms bad_header
#print axioms missing_graph
#print axioms missing_resolution
#print axioms unreachable
#print axioms blocked_positive
end L4Factoidal.OWL.Mapping.ImportFailureTests
