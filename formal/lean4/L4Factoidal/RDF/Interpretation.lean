/-
RDF interpretation reduct and satisfaction. RDF 1.1 Semantics §§5–5.2.
https://www.w3.org/TR/2014/REC-rdf11-mt-20140225/#simpleentailment

For simple entailment IEXT is totalised over the domain. Membership
in a property extension implies propertyhood where RDF imposes it.
The literal map is total here. For D-interpretations, ill-typed literals
must be excluded from true triples by additional conditions. This
reduct alone does not define datatype, RDF or RDFS entailment.
-/
import L4Factoidal.RDF.Instance
import L4Factoidal.RDFS.Vocabulary

namespace L4Factoidal.RDF

/-! ## Interpretations -/

/-- A simple interpretation, folded into one record.

`idom` is the domain of discourse IR, an arbitrary type with at least
one inhabitant. Infinite domains and embedded datatype value spaces
come for free: any type may serve, and nothing here ever decides or
enumerates membership.

`iTt` is an uninterpreted operation in this shared reduct. In particular
it does not enforce RDF 1.2 IT injectivity. See RDF 1.2 Semantics §5.
The RDF 1.1 results apply to graphs without triple terms. -/
structure Interp where
  idom : Type
  idomWit : idom
  iIri : WfIri → idom
  iLit : WfLiteral → idom
  iTt : idom → idom → idom → idom
  iext : idom → idom → idom → Prop

/-- A blank-node assignment — Hayes' "mapping A". -/
abbrev BnodeAssignment (d : Type) := BNodeId → d

/-! ## Denotation -/

def denotSubject (i : Interp) (a : BnodeAssignment i.idom) : Subject → i.idom
  | .iri x => i.iIri x
  | .bnode b => a b

def denotTerm (i : Interp) (a : BnodeAssignment i.idom) : Term → i.idom
  | .iri x => i.iIri x
  | .bnode b => a b
  | .literal l => i.iLit l
  | .tripleTerm s p o => i.iTt (denotSubject i a s) (i.iIri p) (denotTerm i a o)

/-- A subject denotes the same resource in either role. Mechanical, and
used constantly, because the rule rows round-trip objects into
subjects. -/
theorem denot_subjTerm (i : Interp) (a : BnodeAssignment i.idom) (s : Subject) :
    denotTerm i a (subjTerm s) = denotSubject i a s := by
  cases s <;> rfl

theorem denot_toSubject? (i : Interp) (a : BnodeAssignment i.idom)
    {t : Term} {s : Subject} (h : t.toSubject? = some s) :
    denotSubject i a s = denotTerm i a t := by
  rw [← subjTerm_of_toSubject? h, denot_subjTerm]

/-! ## Satisfaction and entailment -/

/-- One triple is true under a fixed assignment when the pair of the
subject's and object's denotations is in IEXT of the predicate's. -/
def TripleHolds (i : Interp) (a : BnodeAssignment i.idom) (t : Triple) : Prop :=
  i.iext (i.iIri t.p) (denotSubject i a t.s) (denotTerm i a t.o)

namespace GraphDen

/-- A whole graph under a FIXED assignment. Soundness proofs work at
this level: the rule rows mint no fresh blank nodes, so one assignment
serves input and output alike. -/
def HoldsAll (i : Interp) (a : BnodeAssignment i.idom) (g : GraphDen) : Prop :=
  ∀ t : Triple, t ∈ g → TripleHolds i a t

/-- Hayes §5.2: "I(G) = true if [I+A](G) = true for SOME mapping A." -/
def Satisfies (i : Interp) (g : GraphDen) : Prop :=
  ∃ a : BnodeAssignment i.idom, HoldsAll i a g

/-- Entailment relative to a class of interpretations, kept as a
parameter so a later rung can grow the condition bundle without
restating theorems. -/
def EntailsUnder (conds : Interp → Prop) (g1 g2 : GraphDen) : Prop :=
  ∀ i : Interp, conds i → Satisfies i g1 → Satisfies i g2

/-- Simple entailment, model-theoretically — RDF 1.1 Semantics §5.2
verbatim: "A graph G simply entails a graph E when every interpretation
which satisfies G also satisfies E." No condition on the
interpretation, which is what makes it the BOTTOM rung. -/
def SimpleEntailsMt (a b : GraphDen) : Prop := ∀ i : Interp, Satisfies i a → Satisfies i b

end GraphDen

/-! ## Class extension — ICEXT, OWL 2 RDF-Based Semantics §4.2 -/

def icext (i : Interp) (x c : i.idom) : Prop := i.iext (i.iIri RDFS.rdfType) x c

end L4Factoidal.RDF
