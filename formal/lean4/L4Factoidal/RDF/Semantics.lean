/-
Interpolation and assignment lemmas for RDF.Interpretation.
RDF 1.1 Semantics §5.3. The forward proof composes assignments.
The converse constructs a Herbrand model on triple-term-free graphs.
-/
import L4Factoidal.RDF.Interpolation
import L4Factoidal.RDF.AssignmentAgreement
import L4Factoidal.RDF.EntailmentSimpleSpec

namespace L4Factoidal.RDF

/-! Finite presentations for the existing closure and matcher proofs.
All four judgements factor through the set of triples. -/
def HoldsAll (i : Interp) (a : BnodeAssignment i.idom) (g : Graph) : Prop :=
  GraphDen.HoldsAll i a (.ofList g)

def Satisfies (i : Interp) (g : Graph) : Prop :=
  GraphDen.Satisfies i (.ofList g)

def EntailsUnder (conds : Interp → Prop) (g h : Graph) : Prop :=
  GraphDen.EntailsUnder conds (.ofList g) (.ofList h)

def SimpleEntailsMt (g h : Graph) : Prop :=
  GraphDen.SimpleEntailsMt (.ofList g) (.ofList h)

theorem interpolationSound {a b : Graph} (h : SimpleEntailmentSpec a b) :
    SimpleEntailsMt a b :=
  GraphDen.interpolationSound h

/-- The same from the tree's own COMPUTED definition, so the decision
procedure's answer reaches the model theory in one step. -/
theorem simpleEntails_sound_mt {a b : Graph} (h : SimpleEntails a b) :
    SimpleEntailsMt a b :=
  interpolationSound ((spec_iff_simpleEntails a b).mpr h)

/-- The same Herbrand model on the sets presented to the closure proofs. -/
def herbIext (a : Graph) := GraphDen.herbIext (.ofList a)
def herbrand (a : Graph) := GraphDen.herbrand (.ofList a)

theorem herbrand_satisfies {a : Graph} (h : GraphTtFree a) : Satisfies (herbrand a) a :=
  GraphDen.herbrand_satisfies h

theorem herbrand_reflects {a b : Graph} (hsat : Satisfies (herbrand a) b)
    (htt : GraphTtFree b) : SimpleEntailmentSpec a b :=
  GraphDen.herbrand_reflects hsat htt

theorem interpolationComplete {a b : Graph} (h : SimpleEntailsMt a b)
    (hta : GraphTtFree a) (htb : GraphTtFree b) : SimpleEntailmentSpec a b :=
  GraphDen.interpolationComplete h hta htb

theorem interpolationLemma {a b : Graph} (hta : GraphTtFree a) (htb : GraphTtFree b) :
    SimpleEntailmentSpec a b ↔ SimpleEntailsMt a b :=
  GraphDen.interpolationLemma hta htb

/-- And therefore the tree's own decision procedure, when it says yes,
is saying something about every interpretation. -/
theorem simpleEntails_iff_mt {a b : Graph} (hta : GraphTtFree a) (htb : GraphTtFree b) :
    SimpleEntails a b ↔ SimpleEntailsMt a b :=
  ⟨simpleEntails_sound_mt,
   fun h => (spec_iff_simpleEntails a b).mp (interpolationComplete h hta htb)⟩

def graphBnodeIds (g : Graph) : List BNodeId := g.flatMap tripleBnodes

theorem mem_graphBnodeIds (g : Graph) (b : BNodeId) :
    b ∈ graphBnodeIds g ↔ (GraphDen.ofList g).Mentions b :=
  List.mem_flatMap

#print axioms mem_graphBnodeIds

/-! ## Build-time checks

The definitions above are `Prop`-valued over an arbitrary domain, so
nothing here can be decided by evaluation. What CAN be checked is the
syntactic machinery the theorems rest on. -/

section Checks

private def iriW (s : String) : WfIri :=
  if h : isIri s then ⟨s, h⟩ else ⟨"http://e.org/", by decide⟩

#guard subjectBnodes (.bnode "x") == ["x"]
#guard subjectBnodes (.iri (iriW "http://e.org/a")) == []
#guard termBnodes (.tripleTerm (.bnode "s") (iriW "http://e.org/p") (.bnode "o")) == ["s", "o"]
#guard graphBnodeIds [⟨.bnode "x", iriW "http://e.org/p", .bnode "y"⟩] == ["x", "y"]

/-! A ground graph mentions none, which is what makes the locality
lemmas say something about it rather than nothing. -/

#guard graphBnodeIds [⟨.iri (iriW "http://e.org/a"), iriW "http://e.org/p",
                       .iri (iriW "http://e.org/b")⟩] == []

end Checks

end L4Factoidal.RDF
