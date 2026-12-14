/-
OWL 2 Mapping to RDF Graphs, Second Edition, §§3.1.2, 3.2.2–3 and 3.2.5.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

Table 10 consumes triples from the residual graph. Only a leaf
owl:Annotation frame can be removed. Its already collected annotations
become the annotations of the new annotation. This is a relation on
sets. It assumes neither a traversal order nor a depth bound.
-/
import L4Factoidal.OWL.MappingReification
import L4Factoidal.OWL.StructuralEquivalence

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF Struct Struct.Structural

namespace ANN

abbrev Store := Subject → AnnotationId → Prop

structure State where
  graph : GraphDen
  ann : Store

def start (g : GraphDen) : State := ⟨g, fun _ _ => False⟩

/-- In the RDF 1.1 carrier the literal representation preserves a
language tag. OWL 2 excludes directed literals and triple terms. -/
def value : Term → Option AnnValue
  | .iri i => some (.iri i)
  | .bnode b => some (.anon b)
  | .literal l => if l.val.direction = none then some (.lit l) else none
  | .tripleTerm .. => none

/-- A match consists of the annotation triple and an optional
reification. Only owl:Annotation participates in Table 10. -/
structure Pattern where
  main : Triple
  node : Option BNodeId

def Pattern.triples (m : Pattern) : GraphDen :=
  match m.node with
  | none => {m.main}
  | some b => {m.main} ∪ frame owlAnnotation b m.main

def Occurs (b : BNodeId) (u : Triple) : Prop :=
  u.s = .bnode b ∨ u.o = .bnode b

/-- Table 10 tests the absence of *other* occurrences in the
current graph, after earlier matches have been removed. -/
def Available (g : GraphDen) (m : Pattern) : Prop :=
  match m.node with
  | none => ¬ ∃ b, Reifies g owlAnnotation b m.main
  | some b => Reifies g owlAnnotation b m.main ∧
      ∀ u ∈ g, Occurs b u → u ∈ m.triples

/-- AP is supplied by Table 9 using all declarations in scope. -/
def Matches (AP : WfIri → Prop) (g : GraphDen) (m : Pattern) (v : AnnValue) : Prop :=
  m.main ∈ g ∧ AP m.main.p ∧ value m.main.o = some v ∧ Available g m

def Children (s : State) (m : Pattern) : Annotations :=
  match m.node with
  | none => fun _ => False
  | some b => s.ann (.bnode b)

def record (s : State) (m : Pattern) (v : AnnValue) (xs : List Annotation) : State where
  graph := ⟨fun u => u ∈ s.graph ∧ u ∉ m.triples⟩
  ann x a := (x = m.main.s ∧ a = annotationId (.mk xs m.main.p v)) ∨ s.ann x a

/-- Written representatives of the children give the same result
whenever their sets of structural identities coincide. -/
theorem record_eq (s : State) (m : Pattern) (v : AnnValue) {xs ys : List Annotation}
    (e : images annotationId xs = images annotationId ys) :
    record s m v xs = record s m v ys := by
  have same := (annotationId_eq_iff xs ys m.main.p m.main.p v v).mpr ⟨⟨rfl, rfl⟩, e⟩
  simp only [record, same]

inductive Step (AP : WfIri → Prop) : State → State → Prop where
  | take {s m v xs} : Matches AP s.graph m v →
      images annotationId xs = Children s m →
      Step AP s (record s m v xs)

def Exhausted (AP : WfIri → Prop) (g : GraphDen) : Prop :=
  ∀ m v, ¬ Matches AP g m v

/-- Stop only when neither Table 10 production can be matched.
Ill-formed frames may still remain. The final §3.2.5 requirement
that no triples remain applies after the subsequent phases. -/
inductive Run (AP : WfIri → Prop) : State → State → Prop where
  | done {s} : Exhausted AP s.graph → Run AP s s
  | next {s t u} : Step AP s t → Run AP t u → Run AP s u

variable {AP : WfIri → Prop} {s t : State}

theorem Step.removes (h : Step AP s t) :
    t.graph ⊆ s.graph ∧ ∃ u ∈ s.graph, u ∉ t.graph := by
  cases h with
  | @take m v xs ok _ =>
    refine ⟨fun _ hu => hu.1, m.main, ok.1, fun hu => hu.2 ?_⟩
    cases e : m.node <;> simp [Pattern.triples, e]

theorem Run.subset (h : Run AP s t) : t.graph ⊆ s.graph := by
  induction h with
  | done => exact fun _ h => h
  | next step _ ih => exact fun _ h => step.removes.1 (ih h)

theorem Run.extends (h : Run AP s t) {x a} : s.ann x a → t.ann x a := by
  induction h with
  | done => exact id
  | next step _ ih =>
    cases step
    exact fun ha => ih (.inr ha)

theorem Run.exhausted (h : Run AP s t) : Exhausted AP t.graph := by
  induction h with
  | done stop => exact stop
  | next _ _ ih => exact ih

/-- §3.2.3 keeps exactly the annotations on the node from Table 4. -/
def OntologyAnnotations (s : State) (header : Subject) : Annotations := s.ann header

def individual : Subject → Individual
  | .iri i => .named i
  | .bnode b => .anon b

/-- Literal §3.2.5 rule. RIND is computed on the graph before
consuming annotations. In particular Table 8 contains no separate
exemption for the ontology header node. -/
def Assertion (original : GraphDen) (s : State) (a : AxiomId) : Prop :=
  ∃ x xs p v, ¬ RIND original x ∧ s.ann x (annotationId (.mk xs p v)) ∧
    a = axiomId (.annotationAssertion xs p (individual x) v)

theorem header_assertion (g : GraphDen) (x : Subject) (xs : List Annotation) (p : WfIri)
    (v : AnnValue) (plain : ¬ RIND g x)
    (h : OntologyAnnotations s x (annotationId (.mk xs p v))) :
    Assertion g s (axiomId (.annotationAssertion xs p (individual x) v)) :=
  ⟨x, xs, p, v, plain, h, rfl⟩

#print axioms record_eq
#print axioms Step.removes
#print axioms Run.subset
#print axioms Run.extends
#print axioms Run.exhausted
#print axioms header_assertion

end ANN
end L4Factoidal.OWL.Mapping
