/-
OWL 2 Structural Specification §3.6, CP 1–2, and Mapping §§3.1.1–3.1.2.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Canonical_Parsing_of_OWL_2_Ontologies
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/#Resolving_Included_RDF_Graphs

Necessary access IRIs can be identified before any successful
population has been found. Resolution may alias several access IRIs
to the same document. Paths need neither a depth bound nor acyclicity.
-/
import L4Factoidal.OWL.MappingTaskDomain

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF Struct.Imports Conformance Profiles.Identification

/-- The source graph is unchanged by includes. Its unique Table 4
match therefore requires this particular import in every analysis.
A headerless include cannot justify such a step. -/
def ForcedImport (fetch : WfIri → Option GraphDen) (i j : WfIri) : Prop :=
  ∃ g h, fetch i = some g ∧ Include.NoMerges fetch g ∧ Header.Unique g h ∧ h.imports j

variable {Id : Type} {F : Index Id} {fetch : WfIri → Option GraphDen}
  {start i : WfIri} {root : Id}

namespace Index.Analyzed

/-- Every access along the path must be requested, resolved and
retrieved, and its document must be reachable from the root. -/
theorem forced (ok : F.Analyzed fetch start root)
    (path : Closure (ForcedImport fetch) start i) :
    F.requested start root i ∧
    ∃ x, Closure F.edge root x ∧ F.resolve i = some x ∧ fetch i = some (F.raw x) := by
  induction path with
  | self => exact ⟨.inl rfl,root,.self,ok.entry,ok.root_graph⟩
  | @step _ j _ edge ih =>
    obtain ⟨g,h,read,stable,unique,used⟩ := edge
    obtain ⟨_,x,reached,_,found⟩ := ih
    have eq := Option.some.inj (read.symm.trans found)
    subst g
    have same : h = F.header x := (ok.fixed_header reached stable).2 h unique.1
    subst h
    have req : F.requested start root j := .inr ⟨x,reached,used⟩
    obtain ⟨y,res,got⟩ := ok.resolved _ req
    exact ⟨req,y,.step reached ⟨j,used,res⟩,res,got⟩

/-- When no reachable document can merge an include, the paths
account for exactly the work set of CP 1–2, including the start IRI. -/
theorem forced_iff_requested (ok : F.Analyzed fetch start root)
    (fixed : ∀ x, Closure F.edge root x → Include.NoMerges fetch (F.raw x)) :
    Closure (ForcedImport fetch) start i ↔ F.requested start root i := by
  refine ⟨fun path => (ok.forced path).1,?_⟩
  rintro (rfl | ⟨x,path,used⟩)
  · exact .self
  have visit : ∃ j, Closure (ForcedImport fetch) start j ∧ fetch j = some (F.raw x) := by
    clear used
    induction path with
    | self => exact ⟨start,.self,ok.root_graph⟩
    | step pre edge ih =>
      obtain ⟨j,walk,found⟩ := ih
      obtain ⟨k,imports,res⟩ := edge
      obtain ⟨_,eq,read⟩ := ok.resolved k (.inr ⟨_,pre,imports⟩)
      cases Option.some.inj (eq.symm.trans res)
      exact ⟨k,.step walk ⟨_,_,found,fixed _ pre,ok.fixed_header pre (fixed _ pre),imports⟩,read⟩
  obtain ⟨_,walk,read⟩ := visit
  exact .step walk ⟨_,_,read,fixed x path,ok.fixed_header path (fixed x path),used⟩

end Index.Analyzed

namespace RdfInput

/-- No choice of document index with the supplied resolver completes CP 2. -/
def AnalysisFailure (d : RdfInput Id) : Prop :=
  ∀ (F : Index Id) (root : Id), F.resolve = d.resolve → ¬ F.Analyzed d.fetch d.start root

namespace AnalysisFailure
variable {d : RdfInput Id} {g : GraphDen}

theorem of_unresolved (path : Closure (ForcedImport d.fetch) d.start i)
    (missing : d.resolve i = none) : d.AnalysisFailure := by
  intro F root same ok
  obtain ⟨_,_,res,_⟩ := (ok.forced path).2
  rw [same,missing] at res
  contradiction

theorem of_unavailable (path : Closure (ForcedImport d.fetch) d.start i)
    (missing : d.fetch i = none) : d.AnalysisFailure := by
  intro F root _ ok
  obtain ⟨_,_,_,found⟩ := (ok.forced path).2
  rw [missing] at found
  contradiction

theorem of_header (path : Closure (ForcedImport d.fetch) d.start i)
    (read : d.fetch i = some g) (fixed : Include.NoMerges d.fetch g)
    (bad : Header.Failure g) : d.AnalysisFailure := by
  intro F root _ ok
  obtain ⟨_,reached,_,found⟩ := (ok.forced path).2
  have eq := Option.some.inj (read.symm.trans found)
  subst g
  exact bad ⟨_,ok.fixed_header reached fixed⟩

theorem populationFailure (bad : d.AnalysisFailure) : d.PopulationFailure := by
  rintro ⟨F,root,_,res,pop⟩
  exact bad F root res pop.toAnalyzed

/-- The two readings of Table 5 differ only after the header analysis. -/
theorem blocked (bad : d.AnalysisFailure) (r : FirstReading) : r.Blocked d := by
  rintro ⟨_,F,root,_,res,pop⟩
  exact bad F root res pop.1

theorem taskBlocked {I : Purpose → Type} {docs : ∀ role, RdfInput (I role)}
    {role : Purpose} {t : Task} (bad : (docs role).AnalysisFailure)
    (used : t.uses role) (r : FirstReading) : r.TaskBlocked t docs :=
  ⟨role,used,bad.blocked r⟩

end AnalysisFailure
end RdfInput

#print axioms Index.Analyzed.forced
#print axioms Index.Analyzed.forced_iff_requested
#print axioms RdfInput.AnalysisFailure.of_unresolved
#print axioms RdfInput.AnalysisFailure.of_unavailable
#print axioms RdfInput.AnalysisFailure.of_header
#print axioms RdfInput.AnalysisFailure.populationFailure
#print axioms RdfInput.AnalysisFailure.blocked
#print axioms RdfInput.AnalysisFailure.taskBlocked
end L4Factoidal.OWL.Mapping
