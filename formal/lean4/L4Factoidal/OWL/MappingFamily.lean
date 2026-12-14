/-
OWL 2 Structural Specification, second edition, §3.6, CP 1–5
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Canonical_Parsing_of_OWL_2_Ontologies
OWL 2 Mapping to RDF Graphs, second edition, §3
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

All documents here have RDF syntax. The retrieval relation supplies
their graphs in the appropriate blank-node scopes. Document identities
allow multiple IRIs to resolve to a single document. CP 6 and decisions
about DL or profiles are separate from populating the structural objects.
-/
import L4Factoidal.OWL.MappingSpec

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF Struct Struct.Structural Struct.Imports

/-- CP 2. The index supplies the results of include processing and
header analysis for each document. Only reachable entries matter. -/
structure Index (Id : Type) where
  resolve : WfIri → Option Id
  raw : Id → GraphDen
  expanded : Id → GraphDen
  header : Id → Header

namespace Index
variable {Id : Type} (F : Index Id)

def edge (o p : Id) : Prop := ∃ i, (F.header o).imports i ∧ F.resolve i = some p

/-- Positive transitive closure, as distinct from the imports closure
that always contains the document itself. A cycle can import its origin. -/
def imports (o p : Id) : Prop := ∃ q, Closure F.edge o q ∧ F.edge q p

def body (o : Id) := declarationResidual ((F.header o).residual (F.expanded o))

/-- CP 3.1. Read Table 7 on each imported document's own residual.
No declarations flow from a parent to its child merely by inclusion
of the child in the retrieval set. -/
def imported (o : Id) : Declarations :=
  fun k i => ∃ p, F.imports o p ∧ Decl (F.body p) k i

def requested (start : WfIri) (root : Id) (i : WfIri) : Prop :=
  i = start ∨ ∃ o, Closure F.edge root o ∧ (F.header o).imports i

/-- CP 1–2. The work set must be exhaustible. A finite enumeration
witness is used only for membership. All requested IRIs must resolve
and aliases must agree with retrieval. Headerless includes have already
been merged and are absent from the corresponding header imports. -/
structure Analyzed (fetch : WfIri → Option GraphDen) (start : WfIri) (root : Id) : Prop where
  entry : F.resolve start = some root
  finite : ∃ names : List WfIri, ∀ i, F.requested start root i ↔ i ∈ names
  resolved : ∀ i, F.requested start root i →
    ∃ p, F.resolve i = some p ∧ fetch i = some (F.raw p)
  document : ∀ o, Closure F.edge root o →
    Input (F.raw o) ∧ Includes fetch (F.raw o) (F.expanded o) ∧
    Input (F.expanded o) ∧ Header.Unique (F.expanded o) (F.header o)

/-- CP 3.2–5. The output family is populated against the declarations
of its own import graph. The associations are determined by `edge` and
`imports`. No independent guess at the set of imported names remains. -/
structure Populated (fetch : WfIri → Option GraphDen) (start : WfIri) (root : Id)
    (doc : Id → StructuralOntology) : Prop extends F.Analyzed fetch start root where
  parsed : ∀ o, Closure F.edge root o → Parses (F.expanded o) (F.imported o) (doc o)

variable {F} {o p q root : Id} {fetch : WfIri → Option GraphDen}
  {start : WfIri} {doc : Id → StructuralOntology}

theorem imports.path (h : F.imports o p) : Closure F.edge o p := by
  obtain ⟨_,prefixPath,e⟩ := h
  exact .step prefixPath e

theorem imports.trans (h : F.imports o p) (k : F.imports p q) : F.imports o q := by
  obtain ⟨r,path,e⟩ := k
  refine ⟨r,?_,e⟩
  clear e
  induction path with
  | self => exact h.path
  | step _ e ih => exact .step ih e

/-- The exact sources of an assignment, including names introduced
by Table 6 before extracting Table 7. Reflexive closure accounts for
the local document whether or not it is part of a cycle. -/
theorem allDecl_iff (F : Index Id) (o : Id) (k : EntityKind) (i : WfIri) :
    AllDecl (F.body o) (F.imported o) k i ↔
      (∃ p, Closure F.edge o p ∧ Decl (F.body p) k i) ∨ DL.Builtin k i := by
  constructor
  · rintro (own | ⟨p,path,decl⟩ | builtin)
    · exact .inl ⟨o,.self,own⟩
    · exact .inl ⟨p,path.path,decl⟩
    · exact .inr builtin
  · rintro (⟨p,path,decl⟩ | builtin)
    · cases path with
      | self => exact .inl decl
      | step pre e => exact .inr (.inl ⟨_,⟨_,pre,e⟩,decl⟩)
    · exact .inr (.inr builtin)

theorem Populated.maps (h : F.Populated fetch start root doc) (path : Closure F.edge root o) :
    Maps fetch (F.raw o) (F.imported o) (doc o) := by
  obtain ⟨inp,inc,_⟩ := h.document _ path
  exact ⟨inp,_,inc,h.parsed _ path⟩

theorem Populated.header (h : F.Populated fetch start root doc) (path : Closure F.edge root o) :
    (doc o).iri = (F.header o).iri ∧ (doc o).versionIri = (F.header o).version ∧
    (doc o).imports = (F.header o).imports := by
  obtain ⟨d,eq⟩ := h.parsed o path
  have head := (h.document _ path).2.2.2.2 _ d.prepared.unique.1
  rw [← eq, ← head]
  exact ⟨rfl,rfl,rfl⟩

theorem Populated.compatible (h : F.Populated fetch start root doc) (path : Closure F.edge root o) :
    Compatible (AllDecl (F.body o) (F.imported o)) := by
  obtain ⟨d,_⟩ := h.parsed o path
  unfold body
  rw [← (h.document _ path).2.2.2.2 _ d.prepared.unique.1]
  exact d.prepared.compatible

theorem Populated.direct (h : F.Populated fetch start root doc) (path : Closure F.edge root o) :
    Directly doc (fun i j => F.resolve i = some j) o p ↔ F.edge o p := by
  unfold Directly edge
  rw [(h.header path).2.2]

theorem Populated.closure (h : F.Populated fetch start root doc) :
    Closure (Directly doc (fun i j => F.resolve i = some j)) root p ↔ Closure F.edge root p := by
  constructor
  · intro path
    induction path with
    | self => exact .self
    | step _ e ih => exact .step ih ((h.direct ih).mp e)
  · intro path
    induction path with
    | self => exact .self
    | step pre e ih => exact .step ih ((h.direct pre).mpr e)

theorem Populated.requires (h : F.Populated fetch start root doc) (path : Closure F.edge root o)
    {i : WfIri} (used : (doc o).imports i) :
    ∃ p, F.resolve i = some p ∧ fetch i = some (F.raw p) ∧
      Maps fetch (F.raw p) (F.imported p) (doc p) := by
  rw [(h.header path).2.2] at used
  obtain ⟨p,res,retrieved⟩ := h.resolved i (.inr ⟨o,path,used⟩)
  exact ⟨p,res,retrieved,h.maps (.step path ⟨_,used,res⟩)⟩

#print axioms imports.trans
#print axioms allDecl_iff
#print axioms Populated.compatible
#print axioms Populated.closure
#print axioms Populated.requires

end Index
end L4Factoidal.OWL.Mapping
