/-
Exercise the task interface independently of a catalogue score.
In particular a bad goal cannot block a consistency request.
-/
import L4Factoidal.OWL.MappingTaskCheck
import L4Factoidal.OWL.MappingCheckerDomain
import L4Factoidal.OWL.MappingHeaderExamples

namespace L4Factoidal.OWL.Mapping.TaskCheck.Tests
open L4Factoidal.RDF Conformance Conformance.CheckerContract Profiles.Identification

private def start : WfIri := ⟨"urn:root",rfl⟩
private def source (g : FiniteGraph) : Input := .graphs [(start,g)] start
private def badGoal := source HeaderExamples.conclusion663
private def absent : Finding := ⟨.mapping .missingHeader,true⟩

private theorem found : inspect badGoal = some absent := by decide +kernel

#guard inspect (source HeaderExamples.premise005) == some absent
#guard inspect (source HeaderExamples.conclusion005) == some absent
#guard inspect (.graphs [] start) == none
#guard inspect (source (.ofList [typeTriple (.bnode "o") owlOntology])) == none

-- A literal in a typed list cell can distinguish the readings.
private def cell : FiniteGraph := .ofList
  [typeTriple (.bnode "o") owlOntology, typeTriple (.bnode "c") rdfList,
   ⟨.bnode "c",rdfFirst,.literal (Literal.string "x")⟩, ⟨.bnode "c",rdfRest,.iri rdfNil⟩]
#guard inspect (source cell) == some ⟨.mapping .list,false⟩

-- The first record for an access IRI determines its retrieval.
-- A shadowed list cell must not weaken the assignment certificate.
private def p : WfIri := ⟨"urn:prop",rfl⟩
private def undeclared : FiniteGraph := .ofList
  [typeTriple (.bnode "o") owlOntology,⟨.iri start,p,.iri start⟩]
private def assignment : Finding := ⟨.mapping .assignment,true⟩
#guard inspect (source undeclared) == some assignment
#guard inspect (.graphs [(start,undeclared),(start,cell)] start) == some assignment
#guard inspect (.graphs [(start,cell),(start,undeclared)] start) == some ⟨.mapping .list,false⟩
#guard inspect (.graphs [(start,undeclared),(p,cell)] start) == some ⟨.mapping .assignment,false⟩

theorem shadowed (i root : WfIri) (g h : FiniteGraph) (tail : FirstCheck.Documents) :
    inspect (.graphs ((i,g)::(i,h)::tail) root) = inspect (.graphs ((i,g)::tail) root) := by
  apply inspect_congr
  funext j
  cases e : (j == i) <;> simp [HeaderFailureCheck.den,FirstCheck.fetch,List.lookup_cons,e]

private def typed (body : String) : String :=
  "<r:RDF xmlns:r='http://www.w3.org/1999/02/22-rdf-syntax-ns#' xmlns='urn:test:'>" ++
    "<r:Description><p r:datatype='urn:t'>" ++ body ++ "</p></r:Description></r:RDF>"
#guard inspect (.xml (typed "<q/>")) == some ⟨.syntax,true⟩
#guard inspect (.xml (typed "text")) == none
-- A parser exception by itself supplies no grammar proof.
#guard inspect (.xml "<broken") == none

variable {I : Purpose → Type} {docs : ∀ role, RdfInput (I role)}
    {V Doc : Type} {D : DS.DatatypeMap V}

theorem goal_excludes_task (matchGoal : badGoal.matches (docs .conclusion))
    (r : FirstReading) (v : DS.Vocabulary D) :
    ¬ ∃ O, r.DLTask v .positive docs O :=
  no_reading (role := .conclusion) (.inr rfl) matchGoal found (.inr rfl) v

theorem goal_excludes_direct (matchGoal : badGoal.matches (docs .conclusion))
    {theory : Theory Doc} {files : Purpose → Doc} (r : FirstReading)
    (same : FirstReading.Corresponds theory files r docs D .positive) (c : Checker) :
    ¬ theory.Domain ⟨.second,c,.direct⟩ (files .premise,files .conclusion) := by
  have bad : r.TaskBlocked .positive docs :=
    task (role := .conclusion) (.inr rfl) matchGoal found (.inr rfl)
  exact bad.outside rfl same c

/-- With valid RDF/XML, the two checker classes accepting Full syntax
still have the pair in their RDF-Based domain. -/
theorem full_pair (matchGoal : badGoal.matches (docs .conclusion))
    {theory : Theory Doc} {files : Purpose → Doc} (r : FirstReading)
    (same : FirstReading.Corresponds theory files r docs D .positive)
    (premise : (docs .premise).xml) (goal : (docs .conclusion).xml) (c : Checker) :
    theory.Domain ⟨.second,c,.rdfBased⟩ (files .premise,files .conclusion) ↔
      c = .full ∨ c = .rl := by
  have bad : r.TaskBlocked .positive docs :=
    task (role := .conclusion) (.inr rfl) matchGoal found (.inr rfl)
  have xml : ∀ role, Task.positive.uses role → (docs role).xml := by
    simp [Task.uses,Task.goal,premise,goal]
  exact (theory.rdf_domain _ _ rfl).trans
    ((bad.syntactic rfl same c .rdfBased).trans (and_iff_right xml))

theorem premise_only (r : FirstReading) :
    r.TaskBlocked .consistency docs ↔ r.Blocked (docs .premise) := by
  simp [FirstReading.taskBlocked_iff,Task.goal]

theorem other_goal (r : FirstReading) :
    r.TaskBlocked .negative docs ↔
      r.Blocked (docs .premise) ∨ r.Blocked (docs .nonConclusion) := by
  simp [FirstReading.taskBlocked_iff,Task.goal]

#print axioms found
#print axioms shadowed
#print axioms goal_excludes_task
#print axioms goal_excludes_direct
#print axioms full_pair
#print axioms premise_only
#print axioms other_goal
end L4Factoidal.OWL.Mapping.TaskCheck.Tests
