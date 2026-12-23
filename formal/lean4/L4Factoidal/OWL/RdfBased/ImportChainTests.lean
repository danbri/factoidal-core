/-
Behaviour of three WebOnt RDF/XML tests with the root alone, with
linked documents, and with every supplied document included. These
are choices of premises for the same RDF-Based interpretation clauses.
-/
import L4Factoidal.OWL.RdfBased.ImportExampleTests
import L4Factoidal.OWL.RdfBased.ImportChainInputs
import L4Factoidal.OWL.RdfBased.ImportFragmentModel
import L4Factoidal.OWL.RdfBased.SuppliedGraphs
import L4Factoidal.OWL.RdfBased.TypePaths

namespace L4Factoidal.OWL.RdfBased.ImportChains
open L4Factoidal.RDF Spec2004 RL
open Rdf2004.SuppliedGraphs ImportFragment
open VocabularyTables (owlImports)

def Sample.store (s : Sample) : Store :=
  fun u g => ∃ ts, (u,ts) ∈ s.documents ∧ g = graph ts

def Sample.selected (s : Sample) : Collection := Reach s.store (graph s.root)

def Sample.allGraphs (s : Sample) : Collection :=
  fun g => g = graph s.root ∨ ∃ u, s.store u g

def Sample.rootOnly (s : Sample) : Collection := (· = graph s.root)

theorem Sample.included (s : Sample) : ∀ g, s.selected g → s.allGraphs g := by
  intro g h
  induction h with
  | root => exact .inl rfl
  | step _ _ got _ => exact .inr ⟨_,got⟩

private theorem Sample.complete (s : Sample)
    (every : ∀ u ts, (u,ts) ∈ s.documents → s.selected (graph ts)) :
    s.selected = s.allGraphs := by
  apply eq_of_all (.inl rfl) (fun u _ got => .inr ⟨u,got⟩)
  rintro _ (rfl | ⟨u,ts,mem,rfl⟩)
  · exact .root
  · exact every u ts mem

/-- The earlier example with an anonymous conclusion header also
selects exactly the two graphs in its availability theorem. -/
theorem selected11 :
    Reach (fun u g => u = ImportExample.aux ∧ g = ImportExample.support)
      ImportExample.root = ImportExample.supplied := by
  refine eq_of_all (.inl rfl) (fun _ _ got => .inr got.2) ?_
  rintro _ (rfl | rfl)
  · exact .root
  · exact .step (s := .iri ImportExample.main) (i := ImportExample.aux) .root
      (.inr (.inl rfl)) ⟨rfl,rfl⟩

/-- A single direct import. -/
theorem selected1 : sample1.selected = sample1.allGraphs := by
  apply Sample.complete
  intro u ts mem
  have eq : (u,ts) = (doc1,hierarchy doc1 man1 mortal1) := List.mem_singleton.mp mem
  cases eq
  exact .step (s := .iri source1) (i := doc1) .root (.head _) ⟨_,.head _,rfl⟩

/-- The catalogue supplies the document even though it is not
requested. The namespace declaration creates no import edge. -/
theorem selected2 : sample2.selected = sample2.rootOnly := by
  apply singleton_iff.mpr
  intro u s g edge _
  have same : (⟨s,owlImports,.iri u⟩ : Statement) = member man2 := List.mem_singleton.mp edge
  exact (show owlImports ≠ rdfType by decide +kernel) (congrArg Statement.p same) |>.elim

/-- The target class lives in the second imported document. -/
theorem selected3 : sample3.selected = sample3.allGraphs := by
  have a : sample3.selected (graph firstSupport) :=
    .step (s := .iri source3) (i := doc3a) .root (.head _) ⟨_,.head _,rfl⟩
  have b : sample3.selected (graph secondSupport) :=
    .step (s := .iri doc3a) (i := doc3b) a (.head _) ⟨_,.tail _ (.head _),rfl⟩
  apply Sample.complete
  intro u ts mem
  simp only [sample3,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact a
  · exact b

def firstHop : Collection := fun g => g = graph sample3.root ∨ g = graph firstSupport

def answer (s : Sample) : Collection := (· = graph s.goal)

private theorem single (c : WfIri) :
    graph [member c] = Graph2004.singleton (member c) :=
  Graph2004.ext fun _ => List.mem_singleton

section
variable {A : Type} (d : Rdf2004.Specification A) (multiple : Bool)

private theorem oneStep (s : Sample) (u a b : WfIri)
    (fact : member a ∈ s.root) (file : (u,hierarchy u a b) ∈ s.documents)
    (goal : s.goal = [member b]) :
    Rdf2004.Entails d multiple s.allGraphs (answer s) := by
  unfold answer
  rw [goal,single]
  have src : s.allGraphs (graph s.root) := .inl rfl
  have extra : s.allGraphs (graph (hierarchy u a b)) := .inr ⟨u,_,file,rfl⟩
  have path : Rdf2004.TypePath s.allGraphs socrates a := .fact src fact
  have next : Rdf2004.TypePath s.allGraphs socrates b :=
    .step path extra (.tail _ (.tail _ (.head _)))
  exact next.entails

theorem positive1 : Rdf2004.Entails d multiple sample1.selected (answer sample1) := by
  rw [selected1]
  exact oneStep d multiple sample1 doc1 man1 mortal1 (.tail _ (.head _)) (.head _) rfl

/-- Including the unrelated document reverses the answer in 002. -/
theorem all2 : Rdf2004.Entails d multiple sample2.allGraphs (answer sample2) :=
  oneStep d multiple sample2 doc2 man2 mortal2 (.head _) (.head _) rfl

theorem positive3 : Rdf2004.Entails d multiple sample3.selected (answer sample3) := by
  rw [selected3]
  change Rdf2004.Entails d multiple sample3.allGraphs (· = graph [member mortal3])
  rw [single]
  have root : sample3.allGraphs (graph sample3.root) := .inl rfl
  have a : sample3.allGraphs (graph firstSupport) := .inr ⟨doc3a,_,.head _,rfl⟩
  have b : sample3.allGraphs (graph secondSupport) := .inr ⟨doc3b,_,.tail _ (.head _),rfl⟩
  have human : Rdf2004.TypePath sample3.allGraphs socrates man3 :=
    .fact root (.tail _ (.head _))
  have person : Rdf2004.TypePath sample3.allGraphs socrates person3 :=
    .step human a (.tail _ (.tail _ (.tail _ (.head _))))
  have mortal : Rdf2004.TypePath sample3.allGraphs socrates mortal3 :=
    .step person b (.tail _ (.tail _ (.head _)))
  exact mortal.entails
end

variable {o : JointDatatypes.Options} (pair : Model.Expanded.XmlPair o)
    (tag : String → Prop) (r : Reading) (multiple : Bool)
local notation "Joint" => JointDatatypes.rdf o AliasJoint.admitted tag r

private def top (_ : WfIri) := false
private def bottomAt (u x : WfIri) := decide (x = u)

private theorem accepts (s : Sample)
    (ok : s.root.all (row top) = true ∧
      s.documents.all (fun entry => entry.2.all (row top)) = true) :
    Accepts top s.allGraphs := by
  rintro g (rfl | ⟨u,ts,mem,rfl⟩)
  · exact List.all_eq_true.mp ok.1
  · exact List.all_eq_true.mp (List.all_eq_true.mp ok.2 (u,ts) mem)

include pair

/-- All auxiliary graphs are jointly consistent with the root in
each case. Restricting the collection preserves this witness. -/
theorem consistent_all (s : Sample) (which : s = sample1 ∨ s = sample2 ∨ s = sample3) :
    Rdf2004.Consistent Joint multiple s.allGraphs := by
  apply ImportFragment.consistent pair tag r multiple (accepts s ?_)
  rcases which with rfl | rfl | rfl <;> decide +kernel

theorem consistent_selected (s : Sample) (which : s = sample1 ∨ s = sample2 ∨ s = sample3) :
    Rdf2004.Consistent Joint multiple s.selected :=
  (consistent_all pair tag r multiple s which).fewer s.included

theorem consistent_root (s : Sample) (which : s = sample1 ∨ s = sample2 ∨ s = sample3) :
    Rdf2004.Consistent Joint multiple s.rootOnly :=
  (consistent_all pair tag r multiple s which).fewer (fun _ eq => .inl eq)

private theorem missed (s : Sample) (c : WfIri)
    (ok : s.root.all (row (bottomAt c)) = true)
    (no : rejects (bottomAt c) socrates c = true) (goal : s.goal = [member c]) :
    ¬ Rdf2004.Entails Joint multiple s.rootOnly (answer s) ∧
    Rdf2004.Consistent Joint multiple (answer s) := by
  have checked : Accepts (bottomAt c) s.rootOnly := by
    rintro _ rfl
    exact List.all_eq_true.mp ok
  unfold answer
  rw [goal,single]
  exact ⟨nonentailment pair tag r multiple checked no,goal_consistent pair tag r multiple no⟩

theorem root1 : ¬ Rdf2004.Entails Joint multiple sample1.rootOnly (answer sample1) :=
  (missed pair tag r multiple sample1 mortal1 (by decide +kernel) (by decide +kernel) rfl).1

theorem negative2 :
    ¬ Rdf2004.Entails Joint multiple sample2.selected (answer sample2) ∧
    Rdf2004.Consistent Joint multiple (answer sample2) := by
  rw [selected2]
  exact missed pair tag r multiple sample2 mortal2 (by decide +kernel) (by decide +kernel) rfl

theorem root3 : ¬ Rdf2004.Entails Joint multiple sample3.rootOnly (answer sample3) :=
  (missed pair tag r multiple sample3 mortal3 (by decide +kernel) (by decide +kernel) rfl).1

/-- Even one resolved hop leaves the second inclusion unavailable. -/
theorem stops_early : ¬ Rdf2004.Entails Joint multiple firstHop (answer sample3) := by
  have ok : Accepts (bottomAt mortal3) firstHop := by
    rintro g (rfl | rfl)
    · exact List.all_eq_true.mp (show sample3.root.all (row (bottomAt mortal3)) = true by decide +kernel)
    · exact List.all_eq_true.mp (show firstSupport.all (row (bottomAt mortal3)) = true by decide +kernel)
  change ¬ Rdf2004.Entails Joint multiple firstHop (· = graph [member mortal3])
  rw [single]
  exact nonentailment pair tag r multiple ok
    (show rejects (bottomAt mortal3) socrates mortal3 = true by decide +kernel)

#print axioms selected11
#print axioms selected1
#print axioms selected2
#print axioms selected3
#print axioms positive1
#print axioms all2
#print axioms positive3
#print axioms consistent_all
#print axioms consistent_selected
#print axioms consistent_root
#print axioms root1
#print axioms negative2
#print axioms root3
#print axioms stops_early
end L4Factoidal.OWL.RdfBased.ImportChains
