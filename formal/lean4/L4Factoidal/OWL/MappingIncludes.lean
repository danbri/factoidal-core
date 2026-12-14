/-
OWL 2 Mapping to RDF Graphs, second edition, §3.1.1.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

Before extracting the ontology header, apply the OWL 1 compatibility
rule for includes. The parameter fetch gives the outcome of augmented
retrieval (Structural Specification §3.2) followed by RDF parsing.
None covers failure of either step. This relation has no network effects,
traversal order, or depth limit.
-/
import L4Factoidal.OWL.MappingVocabulary
import L4Factoidal.RDF.Instance

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF

namespace Include

/-- Occurrence in the shared RDF term carrier, including recursively
nested terms. The OWL 2 input language itself predates triple terms. -/
def InTerm (b : BNodeId) : Term → Prop
  | .bnode x => b = x
  | .tripleTerm s _ o => s = .bnode b ∨ InTerm b o
  | _ => False

def Occurs (g : GraphDen) (b : BNodeId) : Prop :=
  ∃ t ∈ g, t.s = .bnode b ∨ InTerm b t.o

/-- RDF merge with the current graph's labels held fixed. Use the RDF
instance relation in both membership directions and rename the incoming
graph injectively on its blank nodes. This preserves the identity of
subjects in pairs already considered. The choice of fresh names is free. -/
structure FreshCopy (base source copy : GraphDen) : Prop where
  apart : ∀ b, Occurs base b → ¬ Occurs copy b
  rename : ∃ f : BNodeId → BNodeId,
    (∀ b c, Occurs source b → Occurs source c → f b = f c → b = c) ∧
    GraphDen.IsInstanceOf (fun b => .bnode (f b)) copy source

private theorem self_term : ∀ t : Term, TermInst Term.bnode t t
  | .bnode _ | .iri _ | .literal _ => rfl
  | .tripleTerm s _ o =>
      ⟨s, o, rfl, by cases s <;> rfl, self_term o⟩

theorem FreshCopy.self {base source : GraphDen}
    (apart : ∀ b, Occurs base b → ¬ Occurs source b) :
    FreshCopy base source source := by
  have refl : ∀ t, TripleInst Term.bnode t t := by
    rintro ⟨s, p, o⟩
    exact ⟨rfl, by cases s <;> rfl, self_term o⟩
  exact ⟨apart, id, fun _ _ _ _ h => h,
    (fun t ht => ⟨t, ht, refl t⟩), (fun t ht => ⟨t, ht, refl t⟩)⟩

/-- The §3.1.1 test is just the presence of a type triple. No Table 4
uniqueness requirement applies to the retrieved graph at this step. -/
def Headerless (g : GraphDen) : Prop :=
  ∀ z, (⟨z, rdfType, .iri owlOntology⟩ : Triple) ∉ g

theorem FreshCopy.headerless {base source copy : GraphDen}
    (p : FreshCopy base source copy) (absent : Headerless source) : Headerless copy := by
  intro z hz
  obtain ⟨f, _, _, fromSource⟩ := p.rename
  obtain ⟨⟨s, pred, o⟩, h, hp, _, ho⟩ := fromSource _ hz
  change pred = rdfType at hp
  subst pred
  cases o <;> simp [TermInst] at ho
  subst_vars
  exact absent s h

abbrev Seen := Subject → WfIri → Prop

def mark (seen : Seen) (x : Subject) (i : WfIri) : Seen :=
  fun y j => seen y j ∨ (x = y ∧ i = j)

def Request (g : GraphDen) (x : Subject) (i : WfIri) : Prop :=
  (⟨x, rdfType, .iri owlOntology⟩ : Triple) ∈ g ∧
  (⟨x, owlImports, .iri i⟩ : Triple) ∈ g

/-- Merge the copy, then remove the triggering triple from the result.
Even if the copy itself contained that triple, it is now absent. -/
def included (g copy : GraphDen) (x : Subject) (i : WfIri) : GraphDen :=
  ⟨fun t => t ∈ g ∪ copy ∧ t ≠ ⟨x, owlImports, .iri i⟩⟩

@[simp] theorem mem_included (t : Triple) (g copy : GraphDen) (x : Subject) (i : WfIri) :
    t ∈ included g copy x i ↔ (t ∈ g ∨ t ∈ copy) ∧ t ≠ ⟨x, owlImports, .iri i⟩ := Iff.rfl

/-- Outcome for one pair. Only the last case consumes its import. -/
inductive Action (fetch : WfIri → Option GraphDen) (g : GraphDen)
    (x : Subject) (i : WfIri) : GraphDen → Prop where
  | unresolved (failed : fetch i = none) : Action fetch g x i g
  | imported {doc : GraphDen} (found : fetch i = some doc)
      (header : ∃ z, (⟨z, rdfType, .iri owlOntology⟩ : Triple) ∈ doc) :
      Action fetch g x i g
  | merged {doc copy : GraphDen} (found : fetch i = some doc)
      (absent : Headerless doc) (fresh : FreshCopy g doc copy) :
      Action fetch g x i (included g copy x i)

/-- Each step chooses any applicable pair, including one introduced
by an earlier merge. A finite derivation must exhaust all unvisited
pairs. There is no assumption that every choice of fetch terminates. -/
inductive Run (fetch : WfIri → Option GraphDen) : GraphDen → Seen → GraphDen → Prop where
  | done {g seen} (terminal : ∀ x i, Request g x i → seen x i) : Run fetch g seen g
  | step {g seen x i next result} (req : Request g x i) (new : ¬ seen x i)
      (action : Action fetch g x i next) (more : Run fetch next (mark seen x i) result) :
      Run fetch g seen result

variable {fetch : WfIri → Option GraphDen} {g result : GraphDen} {seen : Seen}

/-- Header triples survive, and a headerless include cannot create a new
requesting ontology node. -/
theorem Run.headers (run : Run fetch g seen result) (z : Subject) :
    (⟨z, rdfType, .iri owlOntology⟩ : Triple) ∈ result ↔
    (⟨z, rdfType, .iri owlOntology⟩ : Triple) ∈ g := by
  induction run with
  | done => rfl
  | step _ _ action _ ih =>
    rw [ih]
    cases action with
    | unresolved | imported => rfl
    | merged _ absent fresh =>
      have no := fresh.headerless absent z
      have different : rdfType ≠ owlImports := by decide
      simp [no, different]

theorem Run.unchanged (run : Run fetch g seen result)
    (keep : ∀ x i doc, Request g x i → fetch i = some doc → ¬ Headerless doc) :
    result = g := by
  induction run with
  | done => rfl
  | step req _ action _ ih =>
    cases action with
    | unresolved | imported => exact ih keep
    | merged found absent _ => exact False.elim (keep _ _ _ req found absent)

theorem Run.preserves (run : Run fetch g seen result)
    {t : Triple} (different : t.p ≠ owlImports) (ht : t ∈ g) : t ∈ result := by
  induction run with
  | done => exact ht
  | step _ _ action _ ih =>
    apply ih
    cases action with
    | unresolved | imported => exact ht
    | merged => exact ⟨.inl ht, fun h => different (congrArg Triple.p h)⟩

end Include

/-- The input to §3.1.2 after all applicable §3.1.1 steps. -/
def Includes (fetch : WfIri → Option GraphDen) (g result : GraphDen) : Prop :=
  Include.Run fetch g (fun _ _ => False) result

theorem Includes.no_pairs {fetch : WfIri → Option GraphDen} {g result : GraphDen}
    (none : ∀ x i, ¬ Include.Request g x i) :
    Includes fetch g result ↔ result = g := by
  constructor
  · intro run
    exact Include.Run.unchanged run fun x i _ pair => False.elim (none x i pair)
  · rintro rfl
    exact .done none

theorem Includes.no_imports {fetch : WfIri → Option GraphDen} {g result : GraphDen}
    (none : ∀ x i, (⟨x, owlImports, .iri i⟩ : Triple) ∉ g) :
    Includes fetch g result ↔ result = g :=
  no_pairs fun x i req => none x i req.2

#print axioms Include.FreshCopy.self
#print axioms Include.FreshCopy.headerless
#print axioms Include.Run.headers
#print axioms Include.Run.unchanged
#print axioms Include.Run.preserves
#print axioms Includes.no_pairs
#print axioms Includes.no_imports
end L4Factoidal.OWL.Mapping
