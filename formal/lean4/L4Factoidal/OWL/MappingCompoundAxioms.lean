/-
OWL 2 Mapping to RDF Graphs, Second Edition, §3.2.5, Tables 16 and 18.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

These rows specify possible matches. A caller checks the main triple
and side graph against the residual graph, applies Table 17 or ANN
where required, and enforces the order of the parsing phases. Table
18 applies only in the final compatibility phase.
-/
import L4Factoidal.OWL.MappingDeclarations
import L4Factoidal.OWL.MappingAxiomAnnotations
import L4Factoidal.OWL.MappingSequence

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF Struct

def owlSourceIndividual : WfIri := ⟨"http://www.w3.org/2002/07/owl#sourceIndividual", rfl⟩
def owlAssertionProperty : WfIri := ⟨"http://www.w3.org/2002/07/owl#assertionProperty", rfl⟩
def owlTargetIndividual : WfIri := ⟨"http://www.w3.org/2002/07/owl#targetIndividual", rfl⟩
def owlTargetValue : WfIri := ⟨"http://www.w3.org/2002/07/owl#targetValue", rfl⟩

namespace Axioms

/-- Each member must be a node and have a defined assignment.
The two lists have matching positions even for repeated operands. -/
def Assigned {α : Type} (f : Subject → Option α) (head : Term) (vs : List α)
    (side : GraphDen) : Prop :=
  ∃ ys : List Subject, Sequence head (ys.map Subject.toTerm) side ∧ ys.map f = vs.map some

/-- Table 16, HasKey. Partition the positions, preserving the order
inside each subsequence. Object and data properties may interleave.
The HasKey row separately requires a nonempty result. -/
inductive KeyPartition (a : Assignments) :
    List Subject → List ObjPropExpr → List WfIri → Prop where
  | nil : KeyPartition a [] [] []
  | obj {y p ys ps ds} (op : a.OPE y = some p) (rest : KeyPartition a ys ps ds) :
      KeyPartition a (y :: ys) (p :: ps) ds
  | data {y d ys ps ds} (dp : a.DPE y = some d) (rest : KeyPartition a ys ps ds) :
      KeyPartition a (y :: ys) ps (d :: ds)

theorem KeyPartition.length {a ys ps ds} (h : KeyPartition a ys ps ds) :
    ys.length = ps.length + ds.length := by
  induction h <;> simp_all [Nat.succ_add, Nat.add_assoc]

/-- Under §3.2.1's exclusivity condition the two parts are fixed.
In particular no arbitrary tie breaker for a punned property enters. -/
theorem KeyPartition.unique {a ys ps ds qs es} (ok : Assignments.valid a)
    (left : KeyPartition a ys ps ds) (right : KeyPartition a ys qs es) :
    ps = qs ∧ ds = es := by
  induction left generalizing qs es with
  | nil => cases right; exact ⟨rfl, rfl⟩
  | @obj y p ys ps ds op _ ih =>
    cases right with
    | obj op' rest =>
      cases Option.some.inj (op.symm.trans op')
      exact ⟨congrArg (p :: ·) (ih rest).1, (ih rest).2⟩
    | data dp _ => exact False.elim ((ok y).1 ⟨by simp [op], by simp [dp]⟩)
  | @data y d ys ps ds dp _ ih =>
    cases right with
    | data dp' rest =>
      cases Option.some.inj (dp.symm.trans dp')
      exact ⟨(ih rest).1, congrArg (d :: ·) (ih rest).2⟩
    | obj op _ => exact False.elim ((ok y).1 ⟨by simp [op], by simp [dp]⟩)

/-- Side triples on a reification node. The rdf:type triple is the
main triple for all four kinds taking annotations directly. -/
def membersSide (b : BNodeId) (p : WfIri) (head : Term) (side : GraphDen) : GraphDen :=
  {⟨.bnode b, p, head⟩} ∪ side

def negativeSide (b : BNodeId) (w y : Subject) (target : WfIri) (v : Term) : GraphDen :=
  {⟨.bnode b, owlSourceIndividual, w.toTerm⟩} ∪
  {⟨.bnode b, owlAssertionProperty, y.toTerm⟩} ∪
  {⟨.bnode b, target, v⟩}

/-- The ten rows of Table 16 with list patterns or additional
triples. The two spellings of AllDifferent share a constructor.
A typed carrier has a blank-node subject. DisjointUnion has a named
class on the left. A property chain may include inverse expressions. -/
inductive Compound (a : Assignments) : Occurrence → GraphDen → Prop where
  | disjointClasses (b : BNodeId) {h cs g}
      (seq : Assigned a.CE h cs g) (arity : 2 ≤ cs.length) :
      Compound a ⟨typeTriple (.bnode b) owlAllDisjointClasses, .disjointClasses [] cs⟩
        (membersSide b owlMembers h g)
  | disjointUnion {x c h cs g} (named : a.CE (.iri x) = some (.cls c))
      (seq : Assigned a.CE h cs g) (arity : 2 ≤ cs.length) :
      Compound a ⟨⟨.iri x, owlDisjointUnionOf, h⟩, .disjointUnion [] c cs⟩ g
  | propertyChain {x p h ps g} (sup : a.OPE x = some p)
      (seq : Assigned a.OPE h ps g) (arity : 2 ≤ ps.length) :
      Compound a ⟨⟨x, owlPropertyChainAxiom, h⟩, .subObjectPropertyOf [] (.chain ps) p⟩ g
  | disjointObjectProperties (b : BNodeId) {h ps g}
      (seq : Assigned a.OPE h ps g) (arity : 2 ≤ ps.length) :
      Compound a ⟨typeTriple (.bnode b) owlAllDisjointProperties, .disjointObjectProperties [] ps⟩
        (membersSide b owlMembers h g)
  | disjointDataProperties (b : BNodeId) {h ds g}
      (seq : Assigned a.DPE h ds g) (arity : 2 ≤ ds.length) :
      Compound a ⟨typeTriple (.bnode b) owlAllDisjointProperties, .disjointDataProperties [] ds⟩
        (membersSide b owlMembers h g)
  | hasKey {x c h g ps ds} (ys : List Subject) (cls : a.CE x = some c)
      (seq : Sequence h (ys.map Subject.toTerm) g) (partition : KeyPartition a ys ps ds)
      (nonempty : 0 < ps.length ∨ 0 < ds.length) :
      Compound a ⟨⟨x, owlHasKey, h⟩, .hasKey [] c ps ds⟩ g
  | differentIndividuals (b : BNodeId) {p h g} (ys : List Subject)
      (spelling : p = owlMembers ∨ p = owlDistinctMembers)
      (seq : Sequence h (ys.map Subject.toTerm) g) (arity : 2 ≤ ys.length) :
      Compound a ⟨typeTriple (.bnode b) owlAllDifferent,
        .differentIndividuals [] (ys.map ANN.individual)⟩ (membersSide b p h g)
  | negativeObject (b : BNodeId) (w z : Subject) {y p} (op : a.OPE y = some p) :
      Compound a ⟨typeTriple (.bnode b) owlNegativePropertyAssertion,
        .negativeObjectPropertyAssertion [] p (ANN.individual w) (ANN.individual z)⟩
        (negativeSide b w y owlTargetIndividual z.toTerm)
  | negativeData (b : BNodeId) (w : Subject) (l : WfLiteral) {y p}
      (dp : a.DPE y = some p) (literal : l.val.direction = none) :
      Compound a ⟨typeTriple (.bnode b) owlNegativePropertyAssertion,
        .negativeDataPropertyAssertion [] p (ANN.individual w) l⟩
        (negativeSide b w y owlTargetValue (.literal l))

/-- Table 18 names only IRI subjects. Empty and singleton class
lists produce named constants and direct equivalences, respectively.
A nonempty oneOf requires IRIs and retains even a single member. -/
inductive Legacy (a : Assignments) : Occurrence → GraphDen → Prop where
  | complement {x y c d} (cls : a.CE (.iri x) = some c) (arg : a.CE y = some d) :
      Legacy a ⟨⟨.iri x, owlComplementOf, y.toTerm⟩, .equivalentClasses [] [c, .complement d]⟩ ∅
  | unionEmpty {x c} (cls : a.CE (.iri x) = some c) :
      Legacy a ⟨⟨.iri x, owlUnionOf, .iri rdfNil⟩, .equivalentClasses [] [c, .cls owlNothing]⟩ ∅
  | unionSingle {x c h d g} (cls : a.CE (.iri x) = some c) (seq : Assigned a.CE h [d] g) :
      Legacy a ⟨⟨.iri x, owlUnionOf, h⟩, .equivalentClasses [] [c, d]⟩ g
  | union {x c h ds g} (cls : a.CE (.iri x) = some c)
      (seq : Assigned a.CE h ds g) (arity : 2 ≤ ds.length) :
      Legacy a ⟨⟨.iri x, owlUnionOf, h⟩, .equivalentClasses [] [c, .union ds]⟩ g
  | intersectionEmpty {x c} (cls : a.CE (.iri x) = some c) :
      Legacy a ⟨⟨.iri x, owlIntersectionOf, .iri rdfNil⟩, .equivalentClasses [] [c, .cls owlThing]⟩ ∅
  | intersectionSingle {x c h d g} (cls : a.CE (.iri x) = some c) (seq : Assigned a.CE h [d] g) :
      Legacy a ⟨⟨.iri x, owlIntersectionOf, h⟩, .equivalentClasses [] [c, d]⟩ g
  | intersection {x c h ds g} (cls : a.CE (.iri x) = some c)
      (seq : Assigned a.CE h ds g) (arity : 2 ≤ ds.length) :
      Legacy a ⟨⟨.iri x, owlIntersectionOf, h⟩, .equivalentClasses [] [c, .intersection ds]⟩ g
  | oneOfEmpty {x c} (cls : a.CE (.iri x) = some c) :
      Legacy a ⟨⟨.iri x, owlOneOf, .iri rdfNil⟩, .equivalentClasses [] [c, .cls owlNothing]⟩ ∅
  | oneOf {x c h g} (ys : List WfIri) (cls : a.CE (.iri x) = some c)
      (seq : Sequence h (ys.map Term.iri) g) (arity : 1 ≤ ys.length) :
      Legacy a ⟨⟨.iri x, owlOneOf, h⟩, .equivalentClasses [] [c, .oneOf (ys.map Individual.named)]⟩ g

#print axioms KeyPartition.length
#print axioms KeyPartition.unique

end Axioms
end L4Factoidal.OWL.Mapping
