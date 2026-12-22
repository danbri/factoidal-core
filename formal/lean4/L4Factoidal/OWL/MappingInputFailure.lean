/-
OWL 2 Structural Specification §3.6, Mapping to RDF Graphs §3, and
Conformance §§2.1–2.2.1 (2012).
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/

Failure of canonical parsing for a fixed all-RDF retrieval environment.
The obstruction quantifies over all derivations in MappingSpec, with
its RDF term convention and the IRI-or-blank reading of Table 5.
Changing that reading can change the result for a literal rdf:first.
A reader declining an input supplies no evidence of this obstruction.
-/
import L4Factoidal.OWL.MappingConformance
import L4Factoidal.OWL.MappingHeaderFailure
import L4Factoidal.OWL.MappingListTypeFailure
import L4Factoidal.OWL.MappingSimpleBody

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF Struct Struct.Imports Conformance Profiles

variable {Id V : Type} {F : Index Id} {fetch : WfIri → Option GraphDen}
  {root : Id} {start : WfIri}

theorem Index.Analyzed.root_graph (h : F.Analyzed fetch start root) :
    fetch start = some (F.raw root) := by
  obtain ⟨key,res,read⟩ := h.resolved start (.inl rfl)
  rw [h.entry] at res
  cases res
  exact read

/-- With no IRI import, CP 3.1 contributes no imported declarations.
Even a nonempty retrieval environment cannot supply types from an
unrelated document. Local declarations and built-ins still apply. -/
theorem Index.Analyzed.no_imported (h : F.Analyzed fetch start root)
    (absent : ∀ x i, (⟨x,owlImports,.iri i⟩ : Triple) ∉ F.raw root) :
    F.imported root = fun _ _ => False := by
  obtain ⟨_,inc,_,unique⟩ := h.document root .self
  rw [(Includes.no_imports absent).mp inc] at unique
  have isolated : ∀ p, ¬ F.edge root p := by
    rintro p ⟨i,used,_⟩
    exact absent _ i ((unique.1.2.2.2 i).mp used)
  have atRoot : ∀ p, Closure F.edge root p → p = root := by
    intro p path
    induction path with
    | self => rfl
    | step _ e ih => rw [ih] at e; exact (isolated _ e).elim
  funext k i
  apply propext
  apply iff_false_intro
  rintro ⟨p,⟨q,path,e⟩,_⟩
  rw [atRoot q path] at e
  exact isolated p e

namespace RdfInput

/-- Impossibility of CP 1–5 is sufficient for parsing to fail.
Passing these steps still leaves CP 6, including the DL restrictions. -/
def PopulationFailure (d : RdfInput Id) : Prop :=
  ¬ ∃ (F : Index Id) (root : Id) (doc : Id → StructuralOntology),
    F.resolve = d.resolve ∧ F.Populated d.fetch d.start root doc

variable {d : RdfInput Id} {g child : GraphDen}

namespace PopulationFailure

theorem of_unresolved (missing : d.resolve d.start = none) : d.PopulationFailure := by
  rintro ⟨F,r,_,res,ok⟩
  have entry := ok.entry
  rw [res,missing] at entry
  contradiction

theorem of_unavailable (missing : d.fetch d.start = none) : d.PopulationFailure := by
  rintro ⟨_,_,_,_,ok⟩
  have read := ok.root_graph
  rw [missing] at read
  contradiction

/-- Apply a CP 2 obstruction to every index compatible with the input. -/
theorem of_analysis (read : d.fetch d.start = some g)
    (blocked : ∀ (F : Index Id) (r : Id), F.raw r = g → ¬ F.Analyzed d.fetch d.start r) :
    d.PopulationFailure := by
  rintro ⟨F,r,_,_,ok⟩
  exact blocked F r (Option.some.inj (ok.root_graph.symm.trans read)) ok.toAnalyzed

theorem of_maps (read : d.fetch d.start = some g)
    (blocked : ∀ ds o, ¬ Maps d.fetch g ds o) : d.PopulationFailure := by
  rintro ⟨F,r,doc,_,ok⟩
  have eq := Option.some.inj (read.symm.trans ok.root_graph)
  exact blocked _ _ (eq.symm ▸ ok.maps .self)

theorem of_headerless (read : d.fetch d.start = some g)
    (absent : Include.Headerless g) : d.PopulationFailure :=
  of_maps read fun _ _ => absent.no_maps

theorem of_header (read : d.fetch d.start = some g)
    (fixed : Include.NoMerges d.fetch g) (bad : Header.Failure g) : d.PopulationFailure :=
  of_maps read fun _ _ => bad.no_maps fixed

/-- The obstructed child must actually be imported by the root. -/
theorem of_header_import {h : Header} {i : WfIri} (read : d.fetch d.start = some g)
    (fixed : Include.NoMerges d.fetch g) (unique : Header.Unique g h)
    (used : h.imports i) (found : d.fetch i = some child)
    (stable : Include.NoMerges d.fetch child) (bad : Header.Failure child) :
    d.PopulationFailure := by
  apply of_analysis read
  intro F r source
  rw [← source] at fixed unique
  exact bad.no_analysis_import stable fixed unique used found

/-- A body obstruction assuming empty imported declarations needs
evidence that the input cannot in fact receive any imports. -/
theorem of_no_imports (read : d.fetch d.start = some g)
    (absent : ∀ x i, (⟨x,owlImports,.iri i⟩ : Triple) ∉ g)
    (blocked : ∀ o, ¬ Maps d.fetch g (fun _ _ => False) o) : d.PopulationFailure := by
  rintro ⟨F,r,doc,_,ok⟩
  have eq := Option.some.inj (ok.root_graph.symm.trans read)
  subst g
  have maps := ok.maps .self
  rw [ok.no_imported absent] at maps
  exact blocked _ maps

theorem of_assignment (read : d.fetch d.start = some g)
    (absent : ∀ x i, (⟨x,owlImports,.iri i⟩ : Triple) ∉ g)
    (bad : AssignmentFailure.Failure g (fun _ _ => False)) : d.PopulationFailure :=
  of_no_imports read absent fun _ => bad.no_maps absent

theorem of_list_type (read : d.fetch d.start = some g)
    (absent : ∀ x i, (⟨x,owlImports,.iri i⟩ : Triple) ∉ g)
    (bad : ListTypeFailure.Failure g (fun _ _ => False)) : d.PopulationFailure :=
  of_no_imports read absent fun _ => bad.no_maps absent

theorem of_simple_body (read : d.fetch d.start = some g)
    (absent : ∀ x i, (⟨x,owlImports,.iri i⟩ : Triple) ∉ g)
    (bad : SimpleBody.Failure g (fun _ _ => False)) : d.PopulationFailure :=
  of_no_imports read absent fun _ m => bad.no_parses ((Maps.no_imports absent).mp m)

variable (bad : d.PopulationFailure) (standard : DS.DatatypeMap V)
include bad

theorem no_admits (P : DL.Family Id → Id → Prop) : ¬ d.admits P := by
  rintro ⟨F,r,doc,_,res,link,_⟩
  exact bad ⟨F,r,doc,res,link.mapping⟩

theorem no_dlStructure : ¬ d.dlStructure standard :=
  bad.no_admits _

theorem no_dl : ¬ (d.document standard).inLanguage .dl :=
  fun h => bad.no_dlStructure standard ((d.dl_iff standard).mp h).2

theorem no_profile (p : Profile) : ¬ (d.document standard).inLanguage p.language :=
  fun h => bad.no_admits _ ((d.profile_iff standard p).mp h).2

/-- Full only requires RDF/XML validity. -/
theorem language_iff (l : Language) :
    (d.document standard).inLanguage l ↔ d.xml ∧ l = .full := by
  cases l <;> simp [OWL2Document.inLanguage,document,bad.no_dlStructure standard]

theorem no_direct (c : Checker) : ¬ c.accepts .direct (d.document standard) :=
  fun h => bad.no_dl standard (h.2 rfl)

/-- The RL and Full checkers both take Full documents. This says
nothing about whether the RDF-Based entailment computation succeeds. -/
theorem rdfBased_iff (c : Checker) :
    c.accepts .rdfBased (d.document standard) ↔ d.xml ∧ (c = .full ∨ c = .rl) := by
  rw [Checker.accepts,bad.language_iff standard]
  cases c <;> simp [Checker.input]

end PopulationFailure

/-- §2.2.1 for a Direct entailment request. Record a mandatory parsing
failure on either input before consulting the remaining failure facts.
These may themselves include a later parse failure. The semantic fact
is immaterial on failure. This is independent of test catalogue labels. -/
def directMeetsMust {J : Type} (premise : RdfInput Id) (conclusion : RdfInput J)
    (holds : Prop) (remaining : Option Failure) (a : Answer) : Prop :=
  let blocked := premise.PopulationFailure ∨ conclusion.PopulationFailure
  (blocked → a.meetsMust holds (some .parsing)) ∧
  (¬ blocked → a.meetsMust holds remaining)

variable {J : Type} {e : RdfInput J}

theorem directMeetsMust_error_iff (bad : d.PopulationFailure ∨ e.PopulationFailure)
    (holds : Prop) (remaining : Option Failure) (a : Answer) :
    d.directMeetsMust e holds remaining a ↔ a = .error :=
  ⟨fun h => (must_error_iff holds .parsing a).mp (h.1 bad),
   fun eq => ⟨fun _ => (must_error_iff holds .parsing a).mpr eq,fun h => (h bad).elim⟩⟩

theorem directMeetsMust_iff (left : ¬ d.PopulationFailure) (right : ¬ e.PopulationFailure)
    (holds : Prop) (remaining : Option Failure) (a : Answer) :
    d.directMeetsMust e holds remaining a ↔ a.meetsMust holds remaining :=
  ⟨fun h => h.2 (fun f => f.elim left right),
   fun ok => ⟨fun f => (f.elim left right).elim,fun _ => ok⟩⟩

#print axioms Index.Analyzed.no_imported
#print axioms PopulationFailure.of_headerless
#print axioms PopulationFailure.of_header
#print axioms PopulationFailure.of_header_import
#print axioms PopulationFailure.of_assignment
#print axioms PopulationFailure.of_list_type
#print axioms PopulationFailure.of_simple_body
#print axioms PopulationFailure.no_dl
#print axioms PopulationFailure.no_profile
#print axioms PopulationFailure.language_iff
#print axioms PopulationFailure.no_direct
#print axioms PopulationFailure.rdfBased_iff
#print axioms directMeetsMust_error_iff
#print axioms directMeetsMust_iff

end RdfInput
end L4Factoidal.OWL.Mapping
