/-
OWL 2 Mapping to RDF Graphs (2012), §§3.1.1–3.1.2, Table 4.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/
Structural Specification §3.6, CP 2.2 and CP 2.3.

A missing ontology type precludes a mapping at any retrieval environment.
An ambiguous match on a raw document needs more care. An include could
add the ontology-property evidence excluding a candidate. We require that
no include can be merged before testing uniqueness on the raw graph.
-/
import L4Factoidal.OWL.MappingFamily

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF Struct.Imports

/-- Zero or multiple maximal matches for Table 4. -/
def Header.Failure (g : GraphDen) : Prop := ¬ ∃ h, Header.Unique g h

/-- No §3.1.1 request could merge a headerless target. A failed
retrieval also cannot cause a merge. It may still block CP 2. -/
def Include.NoMerges (fetch : WfIri → Option GraphDen) (g : GraphDen) : Prop :=
  ∀ x i doc, Request g x i → fetch i = some doc → ¬ Headerless doc

variable {g child : GraphDen} {fetch : WfIri → Option GraphDen}
  {imported : Declarations} {o : StructuralOntology}

theorem Include.Headerless.no_maps (absent : Include.Headerless g) :
    ¬ Maps fetch g imported o := by
  rintro ⟨_, _, run, d, _⟩
  exact absent d.header.node ((run.headers _).mp d.prepared.unique.1.1.1)

theorem Header.Failure.of_candidates {x y : Subject} (left : Header.Candidate g x)
    (right : Header.Candidate g y) (ne : x ≠ y) : Header.Failure g := by
  rintro ⟨h, ok⟩
  have unique := ((Header.unique_iff g h).mp ok).1.2
  exact ne ((unique x left).trans (unique y right).symm)

theorem Header.Failure.no_parses (failure : Header.Failure g) :
    ¬ Parses g imported o := by
  rintro ⟨d, _⟩
  exact failure ⟨d.header, d.prepared.unique⟩

theorem Header.Failure.no_maps (failure : Header.Failure g)
    (fixed : Include.NoMerges fetch g) : ¬ Maps fetch g imported o := by
  rintro ⟨_, _, run, parsed⟩
  rw [run.unchanged fixed] at parsed
  exact failure.no_parses parsed

variable {Id : Type} {F : Index Id} {start : WfIri} {root key : Id}

/-- CP 2.2 requires the unique match in every reachable document. -/
theorem Index.Analyzed.fixed_header (ok : F.Analyzed fetch start root)
    (path : Closure F.edge root key) (fixed : Include.NoMerges fetch (F.raw key)) :
    Header.Unique (F.raw key) (F.header key) := by
  obtain ⟨_, run, _, unique⟩ := ok.document key path
  rwa [run.unchanged fixed] at unique

theorem Header.Failure.no_analysis (failure : Header.Failure (F.raw root))
    (fixed : Include.NoMerges fetch (F.raw root)) : ¬ F.Analyzed fetch start root :=
  fun ok => failure ⟨_, ok.fixed_header .self fixed⟩

/-- A direct import with no unique header blocks the family even when
the root itself has a unique header. Its import must actually be present
in the matched header. A supplied auxiliary document alone is irrelevant. -/
theorem Header.Failure.no_analysis_import {h : Header} {i : WfIri}
    (failure : Header.Failure child) (stable : Include.NoMerges fetch child)
    (fixed : Include.NoMerges fetch (F.raw root)) (unique : Header.Unique (F.raw root) h)
    (used : h.imports i) (read : fetch i = some child) : ¬ F.Analyzed fetch start root := by
  intro ok
  have same : h = F.header root := (ok.fixed_header .self fixed).2 h unique.1
  subst h
  obtain ⟨key, resolved, found⟩ := ok.resolved i (.inr ⟨root, .self, used⟩)
  have eq : child = F.raw key := Option.some.inj (read.symm.trans found)
  subst child
  exact failure ⟨_, ok.fixed_header (.step .self ⟨i,used,resolved⟩) stable⟩

#print axioms Include.Headerless.no_maps
#print axioms Header.Failure.of_candidates
#print axioms Header.Failure.no_parses
#print axioms Header.Failure.no_maps
#print axioms Header.Failure.no_analysis
#print axioms Header.Failure.no_analysis_import

end L4Factoidal.OWL.Mapping
