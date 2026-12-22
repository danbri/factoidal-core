import L4Factoidal.OWL.MappingInputFailure
import L4Factoidal.OWL.MappingHeaderFailureCheck
import L4Factoidal.OWL.MappingAssignmentFailureCheck
import L4Factoidal.OWL.MappingListTypeFailureCheck
import L4Factoidal.OWL.MappingSimpleBodyCheck
import L4Factoidal.OWL.MappingResolveConformance

/-! Kernel checks from finite graphs to the document and answer conditions.
The RDF/XML syntax judgement is supplied independently in each input. -/
namespace L4Factoidal.OWL.Mapping.InputFailureTests
open L4Factoidal.RDF Conformance RdfInput

private def root : WfIri := ⟨"urn:example:root",rfl⟩
private def child : WfIri := ⟨"urn:example:child",rfl⟩
private def p : WfIri := ⟨"urn:example:p",rfl⟩
private def a : WfIri := ⟨"urn:example:a",rfl⟩
private def b : WfIri := ⟨"urn:example:b",rfl⟩
private def head := typeTriple (.iri root) owlOntology
private def other := typeTriple (.iri child) owlOntology
private def link : Triple := ⟨.iri root,owlImports,.iri child⟩
private def fact : Triple := ⟨.iri a,p,.iri b⟩
private def decl := typeTriple (.iri p) owlObjectProperty

private def files (xs ys : List Triple) : Resolve.Retrieval where
  resolve := some
  load i := if i == root then some (.ofList xs)
    else if i == child then some (.ofList ys) else none

private def input (xs ys : List Triple) := (files xs ys).source root True

-- Even a supplied declaration cannot cross an absent import edge.
private theorem unrelated : (input [head,fact] [other,decl]).PopulationFailure := by
  obtain ⟨absent,bad⟩ := (AssignmentFailureCheck.check_iff [head,fact]).mp (by decide)
  exact PopulationFailure.of_assignment rfl absent bad

-- Adding the import gives a population witness. Success here makes
-- no claim about CP 6 or any particular entailment.
private def linked := files [head,link,fact] [other,decl]
#guard (Resolve.read linked ⟨2,1⟩ root).toOption.isSome
private theorem populated (out : Resolve.Result linked root) :
    ¬ (linked.source root True).PopulationFailure :=
  fun bad => bad ⟨out.index,out.root,_,out.resolution,out.mapping⟩

-- Failure of a bounded traversal of the very same files.
#guard match Resolve.read linked ⟨1,1⟩ root with
  | .error (.documentLimit _) => true
  | _ => false

-- Two distinct candidates preclude a unique Table 4 match in a
-- reachable child. Repeated triples do not add candidates.
private theorem badChild : (input [head,link] [other,head,other]).PopulationFailure := by
  let load := (files [head,link] [other,head,other]).load
  have fixed := (HeaderFailureCheck.noMerges_iff load (.ofList [head,link])).mp (by decide)
  obtain ⟨stable,bad⟩ := (HeaderFailureCheck.blocked_iff load
    (.ofList [other,head,other])).mp (by decide)
  let r : HeaderResult := ⟨.iri root, none, [child], []⟩
  have unique := (extractHeader_iff [head,link] r.header).mp ⟨r,rfl,rfl⟩
  exact PopulationFailure.of_header_import rfl fixed unique (i := child)
    (List.mem_singleton.mpr rfl) rfl stable bad

private theorem headerless : (input [fact] [other,decl]).PopulationFailure := by
  apply PopulationFailure.of_headerless (g := .ofList [fact]) rfl
  exact (HeaderFailureCheck.headerless_iff (.ofList [fact])).mp (by decide)

private def badTail : Triple := ⟨.bnode "cell",rdfRest,.iri a⟩
example : (input [head,badTail] []).PopulationFailure := by
  obtain ⟨absent,bad⟩ := (ListTypeFailureCheck.check_iff [head,badTail]).mp (by decide)
  exact PopulationFailure.of_list_type rfl absent bad

private def anon := typeTriple (.bnode "x") owlNamedIndividual
example : (input [head,anon] []).PopulationFailure := by
  obtain ⟨absent,bad⟩ := (SimpleBodyCheck.check_iff [head,anon]).mp (by decide)
  have empty : ofDeclarations [] = fun _ _ => False := by
    funext k i
    simp [ofDeclarations]
  rw [empty] at bad
  exact PopulationFailure.of_simple_body rfl (fun x i m => absent ⟨x,owlImports,.iri i⟩ m rfl) bad

private theorem language_and_checker {V : Type} (standard : DS.DatatypeMap V) :
    let doc := (input [head,fact] [other,decl]).document standard
    doc.inLanguage .full ∧ ¬ doc.inLanguage .dl ∧
    (∀ p : Profiles.Profile, ¬ doc.inLanguage p.language) ∧
    Checker.full.accepts .rdfBased doc ∧ Checker.rl.accepts .rdfBased doc ∧
    ¬ Checker.dl.accepts .rdfBased doc ∧
    (∀ c : Checker, ¬ c.accepts .direct doc) := by
  exact ⟨True.intro, unrelated.no_dl standard, unrelated.no_profile standard,
    (unrelated.rdfBased_iff standard .full).mpr ⟨True.intro,.inl rfl⟩,
    (unrelated.rdfBased_iff standard .rl).mpr ⟨True.intro,.inr rfl⟩,
    fun ok => unrelated.no_dl standard ok.1, unrelated.no_direct standard⟩

-- Either side can require Error under §2.2.1. This is independent
-- of whether the catalogue expected a positive or negative answer.
example (a : Answer) :
    (input [head,link] [other,head,other]).directMeetsMust
      (linked.source root True) True none a ↔ a = .error :=
  directMeetsMust_error_iff (.inl badChild) _ _ _

example (a : Answer) :
    (linked.source root True).directMeetsMust (input [fact] [other,decl]) False none a ↔
      a = .error :=
  directMeetsMust_error_iff (.inr headerless) _ _ _

-- When both populations exist, retain the independent failure facts.
example (out : Resolve.Result linked root) (holds : Prop) (remaining : Option Failure) :
    (linked.source root True).directMeetsMust (linked.source root True)
      holds remaining .unknown ↔ remaining = none :=
  (directMeetsMust_iff (populated out) (populated out) _ _ _).trans (unknown_iff ..)

#print axioms unrelated
#print axioms populated
#print axioms badChild
#print axioms language_and_checker

end L4Factoidal.OWL.Mapping.InputFailureTests
