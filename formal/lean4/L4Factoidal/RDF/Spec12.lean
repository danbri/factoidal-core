/-
RDF 1.2 Semantics §5, W3C Candidate Recommendation Draft, 10 December 2026.
https://www.w3.org/TR/2026/CRD-rdf12-semantics-20261210/#simpleentailment

Simple interpretation of the shared RDF syntax. IR and IP are predicates
on a common carrier. They can overlap. A predicate need not be a resource.
The option types expose undefinedness, including inside a triple term.
See Spec12Interpolation for the interpolation proof and Spec12Refinement
for the connection to finite search. Datatype and vocabulary conditions
belong to the stronger regimes in §§7–9.
-/
import L4Factoidal.RDF.GraphDenotation

namespace L4Factoidal.RDF.Spec12

/-- §5. IEXT and IT take arguments in the order used by the draft:
IEXT(p)(s,o) and IT(s,p,o). IT is defined exactly on IR × IP × IR.
Injectivity is required there, with no well-foundedness or unique-name
assumption on the denotations of RDF terms. -/
structure Model where
  Carrier : Type
  IR : Carrier → Prop
  IP : Carrier → Prop
  witness : Carrier
  inhabited : IR witness
  IS : WfIri → Carrier
  name : ∀ i, IR (IS i) ∨ IP (IS i)
  IL : WfLiteral → Option Carrier
  literal : ∀ {l v}, IL l = some v → IR v
  IEXT : Carrier → Carrier → Carrier → Prop
  extension : ∀ {p s o}, IEXT p s o → IR s ∧ IP p ∧ IR o
  IT : Carrier → Carrier → Carrier → Option Carrier
  domain : ∀ s p o, (∃ v, IT s p o = some v) ↔ IR s ∧ IP p ∧ IR o
  proposition : ∀ {s p o v}, IT s p o = some v → IR v
  injective : ∀ {s p o s' p' o' v}, IT s p o = some v → IT s' p' o' = some v →
    s = s' ∧ p = p' ∧ o = o'

/-- §5.1. Total assignment, extending any assignment on the graph by
the distinguished inhabitant of IR on unused labels. -/
abbrev Assignment (i : Model) := BNodeId → {x : i.Carrier // i.IR x}

def subject (i : Model) (a : Assignment i) : Subject → i.Carrier
  | .iri k => i.IS k
  | .bnode b => (a b).val

def value (i : Model) (a : Assignment i) : Term → Option i.Carrier
  | .iri k => some (i.IS k)
  | .literal l => i.IL l
  | .bnode b => some (a b).val
  | .tripleTerm s p o => (value i a o).bind (i.IT (subject i a s) (i.IS p))

/-- Only asserted triples require membership in IEXT. A triple term
in object position contributes its value via IT. -/
def Holds (i : Model) (a : Assignment i) (t : Triple) : Prop :=
  ∃ o, value i a t.o = some o ∧ i.IEXT (i.IS t.p) (subject i a t.s) o

def Satisfies (i : Model) (g : GraphDen) : Prop :=
  ∃ a : Assignment i, ∀ t ∈ g, Holds i a t

def Entails (g h : GraphDen) : Prop :=
  ∀ i, Satisfies i g → Satisfies i h

/-- §5.3. IPR is the image of IT. The domain constraint is in Model. -/
def Proposition (i : Model) (v : i.Carrier) : Prop :=
  ∃ s p o, i.IT s p o = some v

def Fact (i : Model) (v : i.Carrier) : Prop :=
  ∃ s p o, i.IT s p o = some v ∧ i.IEXT p s o

def denotesTriple (i : Model) (a : Assignment i) (t : Triple) : Option i.Carrier :=
  value i a (.tripleTerm t.s t.p t.o)

/-- A partial denotation cannot be silently dropped from FEXT. Each
asserted triple must denote a fact, including when IL is partial. -/
def AssertsFacts (i : Model) (a : Assignment i) (g : GraphDen) : Prop :=
  ∀ t ∈ g, ∃ v, denotesTriple i a t = some v ∧ Fact i v

end L4Factoidal.RDF.Spec12
