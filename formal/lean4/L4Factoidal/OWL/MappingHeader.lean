/-
OWL 2 Mapping to RDF Graphs, second edition, §3 and §3.1.2, Table 4.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/#Parsing_of_the_Ontology_Header_and_Declarations

The input graph is in one blank-node scope after §3.1.1 includes.
The header node is retained for §3.2.3 ontology annotations. Different
blank nodes give different matches even for identical output headers.
-/
import L4Factoidal.OWL.MappingVocabulary

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF

structure Header where
  node : Subject
  version : Option WfIri
  imports : WfIri → Prop

namespace Header

def iri (h : Header) : Option WfIri :=
  match h.node with
  | .iri i => some i
  | .bnode _ => none

@[ext] theorem ext {a b : Header} (n : a.node = b.node) (v : a.version = b.version)
    (i : ∀ x, a.imports x ↔ b.imports x) : a = b := by
  cases a
  cases b
  simp only [Header.mk.injEq]
  exact ⟨n, v, funext fun x => propext (i x)⟩

/-- Both rows exclude a node x when u w x occurs with u an ontology
and w an ontology property. The direction of the triple matters. -/
def Candidate (g : GraphDen) (x : Subject) : Prop :=
  ⟨x, rdfType, .iri owlOntology⟩ ∈ g ∧
  ¬ ∃ t ∈ g, t.o = x.toTerm ∧ ⟨t.s, rdfType, .iri owlOntology⟩ ∈ g ∧
    ⟨.iri t.p, rdfType, .iri owlOntologyProperty⟩ ∈ g

def Version (g : GraphDen) (x : Subject) (v : WfIri) : Prop :=
  match x with
  | .iri _ => ⟨x, owlVersionIRI, .iri v⟩ ∈ g
  | .bnode _ => False

/-- Maximal matching (§3) takes every IRI import and, whenever
possible, the optional version IRI. Two distinct version IRIs give
two competing matches. A non-IRI version matches neither row. -/
def Matches (g : GraphDen) (h : Header) : Prop :=
  Candidate g h.node ∧
  (∀ i, h.version = some i → Version g h.node i) ∧
  (h.version = none → ∀ i, ¬ Version g h.node i) ∧
  (∀ i, h.imports i ↔ ⟨h.node, owlImports, .iri i⟩ ∈ g)

def Unique (g : GraphDen) (h : Header) : Prop :=
  Matches g h ∧ ∀ b, Matches g b → b = h

private theorem some_match {g : GraphDen} {x : Subject} (hx : Candidate g x) :
    ∃ b, Matches g b ∧ b.node = x := by
  let imp := fun i => (⟨x, owlImports, .iri i⟩ : Triple) ∈ g
  by_cases ver : ∃ i, Version g x i
  · obtain ⟨i, hi⟩ := ver
    exact ⟨⟨x, some i, imp⟩, ⟨hx, by simpa using hi, by simp, fun _ => Iff.rfl⟩, rfl⟩
  · exact ⟨⟨x, none, imp⟩, ⟨hx, by simp, fun _ i h => ver ⟨i,h⟩, fun _ => Iff.rfl⟩, rfl⟩

theorem unique_iff (g : GraphDen) (h : Header) :
    Unique g h ↔ (Candidate g h.node ∧ ∀ x, Candidate g x → x = h.node) ∧
      (∀ i, h.version = some i ↔ Version g h.node i) ∧
      (∀ i, h.imports i ↔ ⟨h.node, owlImports, .iri i⟩ ∈ g) := by
  constructor
  · rintro ⟨⟨candidate, ver, _, imp⟩, only⟩
    refine ⟨⟨candidate, ?_⟩, fun i => ⟨ver i, ?_⟩, imp⟩
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := some_match hx
      exact congrArg node (only b hb)
    · intro hi
      have match_i : Matches g { h with version := some i } :=
        ⟨candidate, by simpa using hi, by simp, imp⟩
      exact congrArg version (only _ match_i).symm
  · rintro ⟨⟨candidate, only⟩, ver, imp⟩
    refine ⟨⟨candidate, fun i => (ver i).mp, ?_, imp⟩, ?_⟩
    · intro hn i hi
      cases hn.symm.trans ((ver i).mpr hi)
    · rintro b ⟨cand, vb, nb, ib⟩
      have same := only _ cand
      rw [same] at vb nb ib
      apply ext same _ (fun i => (ib i).trans (imp i).symm)
      cases hv : b.version with
      | some i => exact ((ver i).mpr (vb i hv)).symm
      | none =>
        cases hq : h.version with
        | none => rfl
        | some i => exact False.elim (nb hv i ((ver i).mp hq))

theorem Matches.valid_version {g h} (hm : Matches g h) (hv : h.version ≠ none) :
    h.iri ≠ none := by
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hv
  have := hm.2.1 i hi
  cases hnode : h.node <;> simp [iri, Version, hnode] at *

/-- The matched triples alone are removed at the Table 4 step.
Table 5 and the later parsing stages operate on the remainder. -/
def consumes (h : Header) (t : Triple) : Prop :=
  t.s = h.node ∧
    ((t.p = rdfType ∧ t.o = .iri owlOntology) ∨
      match t.o with
      | .iri i => (t.p = owlImports ∧ h.imports i) ∨ (t.p = owlVersionIRI ∧ h.version = some i)
      | _ => False)

def residual (h : Header) (g : GraphDen) : GraphDen :=
  ⟨fun t => t ∈ g ∧ ¬ h.consumes t⟩

@[simp] theorem mem_residual (h : Header) (g : GraphDen) (t : Triple) :
    t ∈ h.residual g ↔ t ∈ g ∧ ¬ h.consumes t := Iff.rfl

theorem Matches.consumed_mem {g h} (hm : Matches g h) {t : Triple} (ht : h.consumes t) :
    t ∈ g := by
  rcases t with ⟨s, p, o⟩
  simp only [consumes] at ht
  rcases ht with ⟨rfl, ⟨rfl, rfl⟩ | hobj⟩
  · exact hm.1.1
  cases o with
  | iri i =>
    rcases hobj with ⟨rfl, hi⟩ | ⟨rfl, hv⟩
    · exact (hm.2.2.2 i).mp hi
    · have := hm.2.1 i hv
      cases he : h.node <;> simp [Version, he] at *
      assumption
  | _ => contradiction

theorem Matches.partition {g h} (hm : Matches g h) :
    g = (⟨h.consumes⟩ : GraphDen) ∪ h.residual g := by
  apply GraphDen.ext
  intro t
  change t ∈ g ↔ h.consumes t ∨ t ∈ g ∧ ¬ h.consumes t
  exact ⟨fun ht => (Classical.em (h.consumes t)).imp_right (fun miss => ⟨ht, miss⟩),
    fun h => h.elim hm.consumed_mem And.left⟩

/-- Additional condition for clients targeting OWL 2 DL, where
owl:imports and owl:versionIRI cannot be user-defined properties.
Other residual triples still require the remaining mapping stages. -/
def Clean (g : GraphDen) (h : Header) : Prop :=
  Unique g h ∧ ∀ t ∈ h.residual g, t.p ≠ owlImports ∧ t.p ≠ owlVersionIRI

theorem Clean.version_target {g h} (ok : Clean g h) {s o}
    (ht : (⟨s, owlVersionIRI, o⟩ : Triple) ∈ g) :
    s = h.node ∧ ∃ i, o = .iri i ∧ h.version = some i := by
  have matched : h.consumes ⟨s, owlVersionIRI, o⟩ :=
    Classical.byContradiction fun miss => (ok.2 _ ⟨ht, miss⟩).2 rfl
  have a : owlVersionIRI ≠ rdfType := by decide
  have b : owlVersionIRI ≠ owlImports := by decide
  cases o <;> simp [consumes, a, b] at matched ⊢
  exact matched

#print axioms unique_iff
#print axioms Matches.partition
#print axioms Clean.version_target
#print axioms Matches.valid_version

end Header
end L4Factoidal.OWL.Mapping
