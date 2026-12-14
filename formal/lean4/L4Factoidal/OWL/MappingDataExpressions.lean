/-
OWL 2 Mapping to RDF Graphs, second edition, §3.2.4, Tables 11, 12 and 14.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

Each rule determines a graph of exactly the matched triples. The surrounding
parsing step tests that graph against the remaining input, removes it and
checks the §3.2.1 assignment invariants. SeparateLists handles interference
between list occurrences across the input.
-/
import L4Factoidal.OWL.MappingDeclarations
import L4Factoidal.OWL.MappingSequence
import L4Factoidal.OWL.StructuralArity

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF Struct

def owlDatatypeComplementOf : WfIri :=
  ⟨"http://www.w3.org/2002/07/owl#datatypeComplementOf", rfl⟩
def owlOnDatatype : WfIri := ⟨"http://www.w3.org/2002/07/owl#onDatatype", rfl⟩

/-- Table 11. The argument is a named property, initialized in Table 9.
The inverse expression is assigned to a previously undefined blank node. -/
inductive InverseRule (a : Assignments) (b : BNodeId) : ObjPropExpr → GraphDen → Prop
  | inverse {y p : WfIri} (fresh : a.OPE (.bnode b) = none)
      (known : a.OPE (.iri y) = some (.prop p)) :
      InverseRule a b (.inverse p) {⟨.bnode b, owlInverseOf, .iri y⟩}

theorem InverseRule.nonempty {a : Assignments} {b : BNodeId} {p : ObjPropExpr}
    {g : GraphDen} (h : InverseRule a b p g) : ∃ t, t ∈ g := by
  cases h; exact ⟨_, rfl⟩

/-- The type triple and constructor edge shared by the data range rows. -/
def dataEdges (b : BNodeId) (ty p : WfIri) (o : Term) : GraphDen :=
  {typeTriple (.bnode b) ty} ∪ {⟨.bnode b, p, o⟩}

/-- Each position in the owl:withRestrictions list supplies a blank
node and a corresponding facet pair. Repeated edges count once. -/
def facetEdges (fs : List (BNodeId × WfIri × WfLiteral)) : GraphDen :=
  ⟨fun t => ∃ z ∈ fs, t = ⟨.bnode z.1, z.2.1, .literal z.2.2⟩⟩

/-- §3 requires a maximal subset of the current graph for a pattern
with a variable number of triples. For a fixed list match, two positions
may name the same facet node. Binding both to the same literal edge is
not maximal if another edge could also have been consumed. Compare the
whole pattern, including its fixed root and list triples, by inclusion. -/
def MaximalFacets (available fixed : GraphDen) (fs : List (BNodeId × WfIri × WfLiteral)) : Prop :=
  ∀ gs : List (BNodeId × WfIri × WfLiteral), gs.map Prod.fst = fs.map Prod.fst →
    fixed ∪ facetEdges fs ⊆ fixed ∪ facetEdges gs →
    fixed ∪ facetEdges gs ⊆ available →
    fixed ∪ facetEdges gs ⊆ fixed ∪ facetEdges fs

theorem MaximalFacets.full (fixed : GraphDen) (fs : List (BNodeId × WfIri × WfLiteral)) :
    MaximalFacets (fixed ∪ facetEdges fs) fixed fs :=
  fun _ _ _ sub => sub

/-- Tables 12 and 14. In `DataRule a b d consumed available`, the last
graph is the residual at the start of the step. Only the restriction
rule needs this context to compare facet choices.

A list of pairs records each node together with
its DR value. This preserves the correspondence even at repeated positions.
The bounds here count matched list positions. Structural multiplicity and
the admissibility of facets are checked separately. -/
inductive DataRule (a : Assignments) (b : BNodeId) : DataRange → GraphDen → GraphDen → Prop
  | intersection {available : GraphDen} {ys : List (Subject × DataRange)}
      {head : Term} {side : GraphDen}
      (seq : Sequence head (ys.map fun y => y.1.toTerm) side)
      (arity : 2 ≤ ys.length) (known : ∀ y ∈ ys, a.DR y.1 = some y.2) :
      DataRule a b (.intersection (ys.map Prod.snd))
        (dataEdges b rdfsDatatype owlIntersectionOf head ∪ side) available
  | union {available : GraphDen} {ys : List (Subject × DataRange)}
      {head : Term} {side : GraphDen}
      (seq : Sequence head (ys.map fun y => y.1.toTerm) side)
      (arity : 2 ≤ ys.length) (known : ∀ y ∈ ys, a.DR y.1 = some y.2) :
      DataRule a b (.union (ys.map Prod.snd))
        (dataEdges b rdfsDatatype owlUnionOf head ∪ side) available
  | complement {available : GraphDen} {y : Subject} {d : DataRange} (known : a.DR y = some d) :
      DataRule a b (.complement d)
        (dataEdges b rdfsDatatype owlDatatypeComplementOf y.toTerm) available
  | oneOf {available : GraphDen} {ls : List WfLiteral} {head : Term} {side : GraphDen}
      (seq : Sequence head (ls.map Term.literal) side) (arity : 1 ≤ ls.length) :
      DataRule a b (.oneOf ls) (dataEdges b rdfsDatatype owlOneOf head ∪ side) available
  | restriction {available : GraphDen} {y dt : WfIri} {fs : List (BNodeId × WfIri × WfLiteral)}
      {head : Term} {side : GraphDen} (known : a.DR (.iri y) = some (.datatype dt))
      (seq : Sequence head (fs.map fun f => .bnode f.1) side)
      (maximal : MaximalFacets available (dataEdges b rdfsDatatype owlOnDatatype (.iri y) ∪
        {⟨.bnode b, owlWithRestrictions, head⟩} ∪ side) fs) :
      DataRule a b (.restriction dt (fs.map Prod.snd))
        (dataEdges b rdfsDatatype owlOnDatatype (.iri y) ∪
          {⟨.bnode b, owlWithRestrictions, head⟩} ∪ side ∪ facetEdges fs) available
  | legacyOneOf {available : GraphDen} {ls : List WfLiteral} {head : Term} {side : GraphDen}
      (seq : Sequence head (ls.map Term.literal) side) (arity : 1 ≤ ls.length) :
      DataRule a b (.oneOf ls) (dataEdges b owlDataRange owlOneOf head ∪ side) available
  | legacyEmpty {available : GraphDen} {head : Term} {side : GraphDen}
      (seq : Sequence head [] side) :
      DataRule a b (.complement (.datatype DS.rdfsLiteral))
        (dataEdges b owlDataRange owlOneOf head ∪ side) available

theorem DataRule.typed {a : Assignments} {b : BNodeId} {d : DataRange}
    {g available : GraphDen} (h : DataRule a b d g available) :
    typeTriple (.bnode b) rdfsDatatype ∈ g ∨ typeTriple (.bnode b) owlDataRange ∈ g := by
  cases h <;> simp [dataEdges]

theorem DataRule.nonempty {a : Assignments} {b : BNodeId} {d : DataRange}
    {g available : GraphDen} (h : DataRule a b d g available) : ∃ t, t ∈ g :=
  h.typed.elim (fun ht => ⟨_, ht⟩) (fun ht => ⟨_, ht⟩)

/-- The printed restriction row has no explicit lower bound on n.
Structural Specification §7.5 requires at least one facet pair.
Consequently a match with an empty list cannot yield a well-formed
restriction, even though T(SEQ) is defined. -/
theorem restriction_arity_iff (dt : WfIri) (fs : List (WfIri × WfLiteral)) :
    Arity.range (.restriction dt fs) ↔ fs ≠ [] := by
  rw [Arity.range_iff]
  cases fs <;> simp [Structural.rangeView, Arity.rangeRoot, Arity.One,
    Structural.images, Structural.image, Structural.members]

#print axioms MaximalFacets.full
#print axioms InverseRule.nonempty
#print axioms DataRule.typed
#print axioms DataRule.nonempty
#print axioms restriction_arity_iff

end L4Factoidal.OWL.Mapping
