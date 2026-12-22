/-
Transfer of evidence between two parsed standalone inputs.
OWL 2 Mapping to RDF Graphs §3 and Direct Semantics §§2.3–2.5 (2012).

A graph is supplied as a finite set. The other reader supplies a
structural document. No byte parser, ontology editor or catalogue is
involved. The result concerns the particular structural witness returned
by the partial RDF reader. Eligibility, confluence and fidelity of text
parsing require separate evidence.
-/
import L4Factoidal.OWL.ReadingComparison
import L4Factoidal.OWL.MappingDirectCheck

namespace L4Factoidal.OWL.Mapping.Alignment
open L4Factoidal.RDF Struct DirectCheck

/-- The second reader may produce its own document, including different
declarations or annotations. Importing documents need resolved families. -/
def compare (g : FiniteGraph) (other : Ontology) : Option ReadingComparison.Result :=
  (Checked.readGraph g).map fun p => ReadingComparison.check p other

theorem compare_congr {xs ys : List Triple} (h : GraphDen.ofList xs = .ofList ys)
    (other : Ontology) : compare (.ofList xs) other = compare (.ofList ys) other :=
  congrArg (compare · other) (FiniteGraph.ext h)

variable {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)
    (fetch : WfIri → Option GraphDen)
    {g k : FiniteGraph} {p q : Ontology} {b : Bool}

/-- A positive or negative comparison and its exact datatype obligation. -/
def Supports (D : DS.DatatypeMap V) (g : FiniteGraph) (p : Ontology) (b : Bool) : Prop :=
  ∃ r, compare g p = some r ∧ r.requires D ∧ r.answer = some b

theorem mapped (h : Supports D g p b) :
    ∃ doc, Checked.readGraph g = some doc ∧
      Maps fetch g.denote (ofDeclarations []) doc.structural ∧
      (b = true ↔ DS.Equivalent v doc.written.axioms p.written.axioms) := by
  obtain ⟨r, he, laws, answer⟩ := h
  obtain ⟨doc, read, rfl⟩ := Option.map_eq_some_iff.mp he
  exact ⟨doc, read, Checked.readGraph_sound read fetch,
    (ReadingComparison.sound v laws answer).2.2⟩

/-- For a concrete answer on the second document, produce a checked
mapping with the corresponding satisfiability result on the first. -/
theorem consistency (same : Supports D g p true) (scope : StructuralCheck.InScope v p)
    (laws : (DirectCheck.consistency p).requires D)
    (answer : (DirectCheck.consistency p).answer = some b) :
    ∃ doc, Checked.readGraph g = some doc ∧
      Maps fetch g.denote (ofDeclarations []) doc.structural ∧
      (b = true ↔ DS.Satisfiable v doc.written.axioms) := by
  obtain ⟨doc, read, mapping, ok⟩ := mapped v fetch same
  have source := (consistency_structure_sound v scope laws answer).2
  exact ⟨doc, read, mapping, source.trans (DS.equivalent_equisatisfiable v (ok.mp rfl)).symm⟩

/-- Both the premise and the goal must agree. A definite negative answer
is transported by the same biconditional as a positive one. -/
theorem entailment (premise : Supports D g p true) (goal : Supports D k q true)
    (scope : StructuralCheck.InScope v p)
    (laws : (DirectCheck.entailment p q).requires D)
    (answer : (DirectCheck.entailment p q).answer = some b) :
    ∃ x y, Checked.readGraph g = some x ∧ Checked.readGraph k = some y ∧
      Maps fetch g.denote (ofDeclarations []) x.structural ∧
      Maps fetch k.denote (ofDeclarations []) y.structural ∧
      (b = true ↔ DS.Entails v x.written.axioms y.written.axioms) := by
  obtain ⟨x, rx, mx, a⟩ := mapped v fetch premise
  obtain ⟨y, ry, my, d⟩ := mapped v fetch goal
  have source := (entailment_structure_sound v scope laws answer).2.2
  have left := a.mp rfl
  have right := d.mp rfl
  refine ⟨x, y, rx, ry, mx, my, source.trans ?_⟩
  exact ⟨fun h => DS.entails_trans v left.1 (DS.entails_trans v h right.2),
    fun h => DS.entails_trans v left.2 (DS.entails_trans v h right.1)⟩

#print axioms compare_congr
#print axioms mapped
#print axioms consistency
#print axioms entailment
end L4Factoidal.OWL.Mapping.Alignment
