/-
OWL 2 Mapping to RDF Graphs, Second Edition, §§1, 3 and 3.2.4,
Tables 13 and 15.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

ClassRule describes one extension of CE and the exact set of triples
it consumes. The enclosing parse checks that this set is available,
applies the global list conditions, checks the resulting assignments,
and repeats until no expression rule applies. Structural arity and
OWL 2 DL restrictions on the resulting objects are separate checks.
-/
import L4Factoidal.OWL.MappingDeclarations
import L4Factoidal.OWL.MappingSequence
import L4Factoidal.OWL.NumericSemantics

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF Struct

def owlOnProperty : WfIri := ⟨"http://www.w3.org/2002/07/owl#onProperty", rfl⟩
def owlSomeValuesFrom : WfIri := ⟨"http://www.w3.org/2002/07/owl#someValuesFrom", rfl⟩
def owlAllValuesFrom : WfIri := ⟨"http://www.w3.org/2002/07/owl#allValuesFrom", rfl⟩
def owlHasValue : WfIri := ⟨"http://www.w3.org/2002/07/owl#hasValue", rfl⟩
def owlHasSelf : WfIri := ⟨"http://www.w3.org/2002/07/owl#hasSelf", rfl⟩
def owlOnClass : WfIri := ⟨"http://www.w3.org/2002/07/owl#onClass", rfl⟩
def owlOnDataRange : WfIri := ⟨"http://www.w3.org/2002/07/owl#onDataRange", rfl⟩
def owlMinCardinality : WfIri := ⟨"http://www.w3.org/2002/07/owl#minCardinality", rfl⟩
def owlMaxCardinality : WfIri := ⟨"http://www.w3.org/2002/07/owl#maxCardinality", rfl⟩
def owlCardinality : WfIri := ⟨"http://www.w3.org/2002/07/owl#cardinality", rfl⟩
def owlMinQualifiedCardinality : WfIri := ⟨"http://www.w3.org/2002/07/owl#minQualifiedCardinality", rfl⟩
def owlMaxQualifiedCardinality : WfIri := ⟨"http://www.w3.org/2002/07/owl#maxQualifiedCardinality", rfl⟩
def owlQualifiedCardinality : WfIri := ⟨"http://www.w3.org/2002/07/owl#qualifiedCardinality", rfl⟩

/-- §3 NN_INT(n) tests the value in the OWL 2 datatype map. This
includes exact integer values of xsd:decimal and owl:rational, along
with the integer types and their respective lexical and value bounds.
xsd:float and xsd:double are disjoint from owl:real (Structural
Specification §4.2). External datatype extensions are outside this map. -/
def NNInt (l : WfLiteral) (n : Nat) : Prop :=
  DS.Numeric.code l = some (n : Rat)

/-- Agreement with the value-based reading of §3, including the reverse
implication on all literals of the real-family map. -/
theorem nnInt_iff (l : WfLiteral) (n : Nat) :
    NNInt l n ↔ DS.Numeric.numericMap.value l = some (DS.Numeric.RealValue.ofRat n) := by
  by_cases h : l.val.direction = none <;>
    simp [NNInt, DS.Numeric.code, DS.DatatypeMap.value, DS.Numeric.numericMap,
      DS.Numeric.fragment, h, Option.map_eq_some_iff, DS.Numeric.RealValue.ofRat_eq]

theorem NNInt.functional {l : WfLiteral} {m n : Nat} (p : NNInt l m) (q : NNInt l n) :
    m = n := Rat.natCast_inj.mp (Option.some.inj (Eq.trans (Eq.symm p) q))

/-- The hasSelf row instead specifies a concrete RDF literal. -/
def trueLiteral : WfLiteral := ⟨⟨"true", xsdBoolean, none, none⟩, rfl⟩

def classEdges (b : BNodeId) (p : WfIri) (o : Term) : GraphDen :=
  {typeTriple (.bnode b) owlClass} ∪ {⟨.bnode b, p, o⟩}

def restrictionEdges (b : BNodeId) (y : Subject) (p : WfIri) (o : Term) : GraphDen :=
  {typeTriple (.bnode b) owlRestriction} ∪
  ({⟨.bnode b, owlOnProperty, y.toTerm⟩} ∪ {⟨.bnode b, p, o⟩})

def propertiesEdges (b : BNodeId) (head : Term) (p : WfIri) (z : Subject) : GraphDen :=
  {typeTriple (.bnode b) owlRestriction} ∪
  ({⟨.bnode b, owlOnProperties, head⟩} ∪ {⟨.bnode b, p, z.toTerm⟩})

/-- Positionwise definedness and values. Sequences preserve the order of
data properties even when a property is repeated in another position. -/
def Assigned {α : Type} (f : Subject → Option α) (ys : List Subject) (vs : List α) : Prop :=
  ys.map f = vs.map some

/-- Table 13 uses *:yᵢ for ObjectOneOf and *:z for ObjectHasValue.
By §1 those are IRIs. Bare y and z can stand for either IRIs or
blank nodes. RDF 1.2 directional literals are outside these rules. -/
inductive ClassRule (a : Assignments) (b : BNodeId) : ClassExpr → GraphDen → Prop where
  -- Table 13, Boolean combinations and enumeration
  | intersection {h : Term} {ys : List Subject} {cs : List ClassExpr} {g : GraphDen}
      (seq : Sequence h (ys.map Subject.toTerm) g) (arity : 2 ≤ ys.length)
      (ce : Assigned a.CE ys cs) :
      ClassRule a b (.intersection cs) (classEdges b owlIntersectionOf h ∪ g)
  | union {h : Term} {ys : List Subject} {cs : List ClassExpr} {g : GraphDen}
      (seq : Sequence h (ys.map Subject.toTerm) g) (arity : 2 ≤ ys.length)
      (ce : Assigned a.CE ys cs) :
      ClassRule a b (.union cs) (classEdges b owlUnionOf h ∪ g)
  | complement {y : Subject} {c : ClassExpr} (ce : a.CE y = some c) :
      ClassRule a b (.complement c) (classEdges b owlComplementOf y.toTerm)
  | oneOf {h : Term} {is : List WfIri} {g : GraphDen}
      (seq : Sequence h (is.map Term.iri) g) (arity : 1 ≤ is.length) :
      ClassRule a b (.oneOf (is.map Individual.named)) (classEdges b owlOneOf h ∪ g)

  -- Table 13, object property restrictions
  | someValuesFrom {y z : Subject} {p : ObjPropExpr} {c : ClassExpr}
      (ope : a.OPE y = some p) (ce : a.CE z = some c) :
      ClassRule a b (.someValuesFrom p c) (restrictionEdges b y owlSomeValuesFrom z.toTerm)
  | allValuesFrom {y z : Subject} {p : ObjPropExpr} {c : ClassExpr}
      (ope : a.OPE y = some p) (ce : a.CE z = some c) :
      ClassRule a b (.allValuesFrom p c) (restrictionEdges b y owlAllValuesFrom z.toTerm)
  | hasValue {y : Subject} {p : ObjPropExpr} (z : WfIri) (ope : a.OPE y = some p) :
      ClassRule a b (.hasValue p (.named z)) (restrictionEdges b y owlHasValue (.iri z))
  | hasSelf {y : Subject} {p : ObjPropExpr} (ope : a.OPE y = some p) :
      ClassRule a b (.hasSelf p) (restrictionEdges b y owlHasSelf (.literal trueLiteral))
  | minCardQualified {y z : Subject} {p : ObjPropExpr} {c : ClassExpr} {l : WfLiteral} {n : Nat}
      (count : NNInt l n) (ope : a.OPE y = some p) (ce : a.CE z = some c) :
      ClassRule a b (.minCard n p (some c))
        (restrictionEdges b y owlMinQualifiedCardinality (.literal l) ∪
          {⟨.bnode b, owlOnClass, z.toTerm⟩})
  | maxCardQualified {y z : Subject} {p : ObjPropExpr} {c : ClassExpr} {l : WfLiteral} {n : Nat}
      (count : NNInt l n) (ope : a.OPE y = some p) (ce : a.CE z = some c) :
      ClassRule a b (.maxCard n p (some c))
        (restrictionEdges b y owlMaxQualifiedCardinality (.literal l) ∪
          {⟨.bnode b, owlOnClass, z.toTerm⟩})
  | exactCardQualified {y z : Subject} {p : ObjPropExpr} {c : ClassExpr} {l : WfLiteral} {n : Nat}
      (count : NNInt l n) (ope : a.OPE y = some p) (ce : a.CE z = some c) :
      ClassRule a b (.exactCard n p (some c))
        (restrictionEdges b y owlQualifiedCardinality (.literal l) ∪
          {⟨.bnode b, owlOnClass, z.toTerm⟩})
  | minCard {y : Subject} {p : ObjPropExpr} {l : WfLiteral} {n : Nat}
      (count : NNInt l n) (ope : a.OPE y = some p) :
      ClassRule a b (.minCard n p none)
        (restrictionEdges b y owlMinCardinality (.literal l))
  | maxCard {y : Subject} {p : ObjPropExpr} {l : WfLiteral} {n : Nat}
      (count : NNInt l n) (ope : a.OPE y = some p) :
      ClassRule a b (.maxCard n p none)
        (restrictionEdges b y owlMaxCardinality (.literal l))
  | exactCard {y : Subject} {p : ObjPropExpr} {l : WfLiteral} {n : Nat}
      (count : NNInt l n) (ope : a.OPE y = some p) :
      ClassRule a b (.exactCard n p none)
        (restrictionEdges b y owlCardinality (.literal l))

  -- Table 13, data property restrictions
  | dataHasValue {y : Subject} {p : WfIri} {l : WfLiteral}
      (dpe : a.DPE y = some p) (ordinary : l.val.direction = none) :
      ClassRule a b (.dataHasValue p l) (restrictionEdges b y owlHasValue (.literal l))
  | dataSomeValuesFrom {y z : Subject} {p : WfIri} {r : DataRange}
      (dpe : a.DPE y = some p) (dr : a.DR z = some r) :
      ClassRule a b (.dataSomeValuesFrom [p] r) (restrictionEdges b y owlSomeValuesFrom z.toTerm)
  | dataSomeValuesFromList {h : Term} {ys : List Subject} {ps : List WfIri}
      {z : Subject} {r : DataRange} {g : GraphDen}
      (seq : Sequence h (ys.map Subject.toTerm) g) (arity : 1 ≤ ys.length)
      (dpe : Assigned a.DPE ys ps) (dr : a.DR z = some r) :
      ClassRule a b (.dataSomeValuesFrom ps r) (propertiesEdges b h owlSomeValuesFrom z ∪ g)
  | dataAllValuesFrom {y z : Subject} {p : WfIri} {r : DataRange}
      (dpe : a.DPE y = some p) (dr : a.DR z = some r) :
      ClassRule a b (.dataAllValuesFrom [p] r) (restrictionEdges b y owlAllValuesFrom z.toTerm)
  | dataAllValuesFromList {h : Term} {ys : List Subject} {ps : List WfIri}
      {z : Subject} {r : DataRange} {g : GraphDen}
      (seq : Sequence h (ys.map Subject.toTerm) g) (arity : 1 ≤ ys.length)
      (dpe : Assigned a.DPE ys ps) (dr : a.DR z = some r) :
      ClassRule a b (.dataAllValuesFrom ps r) (propertiesEdges b h owlAllValuesFrom z ∪ g)
  | dataMinCardQualified {y z : Subject} {p : WfIri} {c : DataRange} {l : WfLiteral} {n : Nat}
      (count : NNInt l n) (dpe : a.DPE y = some p) (dr : a.DR z = some c) :
      ClassRule a b (.dataMinCard n p (some c))
        (restrictionEdges b y owlMinQualifiedCardinality (.literal l) ∪
          {⟨.bnode b, owlOnDataRange, z.toTerm⟩})
  | dataMaxCardQualified {y z : Subject} {p : WfIri} {c : DataRange} {l : WfLiteral} {n : Nat}
      (count : NNInt l n) (dpe : a.DPE y = some p) (dr : a.DR z = some c) :
      ClassRule a b (.dataMaxCard n p (some c))
        (restrictionEdges b y owlMaxQualifiedCardinality (.literal l) ∪
          {⟨.bnode b, owlOnDataRange, z.toTerm⟩})
  | dataExactCardQualified {y z : Subject} {p : WfIri} {c : DataRange} {l : WfLiteral} {n : Nat}
      (count : NNInt l n) (dpe : a.DPE y = some p) (dr : a.DR z = some c) :
      ClassRule a b (.dataExactCard n p (some c))
        (restrictionEdges b y owlQualifiedCardinality (.literal l) ∪
          {⟨.bnode b, owlOnDataRange, z.toTerm⟩})
  | dataMinCard {y : Subject} {p : WfIri} {l : WfLiteral} {n : Nat}
      (count : NNInt l n) (dpe : a.DPE y = some p) :
      ClassRule a b (.dataMinCard n p none)
        (restrictionEdges b y owlMinCardinality (.literal l))
  | dataMaxCard {y : Subject} {p : WfIri} {l : WfLiteral} {n : Nat}
      (count : NNInt l n) (dpe : a.DPE y = some p) :
      ClassRule a b (.dataMaxCard n p none)
        (restrictionEdges b y owlMaxCardinality (.literal l))
  | dataExactCard {y : Subject} {p : WfIri} {l : WfLiteral} {n : Nat}
      (count : NNInt l n) (dpe : a.DPE y = some p) :
      ClassRule a b (.dataExactCard n p none)
        (restrictionEdges b y owlCardinality (.literal l))

  -- Table 15, OWL 1 DL compatibility
  | unionNil {h : Term} {g : GraphDen} (seq : Sequence h [] g) :
      ClassRule a b (.cls owlNothing) (classEdges b owlUnionOf h ∪ g)
  | unionSingle {h : Term} {y : Subject} {c : ClassExpr} {g : GraphDen}
      (seq : Sequence h [y.toTerm] g) (ce : a.CE y = some c) :
      ClassRule a b c (classEdges b owlUnionOf h ∪ g)
  | intersectionNil {h : Term} {g : GraphDen} (seq : Sequence h [] g) :
      ClassRule a b (.cls owlThing) (classEdges b owlIntersectionOf h ∪ g)
  | intersectionSingle {h : Term} {y : Subject} {c : ClassExpr} {g : GraphDen}
      (seq : Sequence h [y.toTerm] g) (ce : a.CE y = some c) :
      ClassRule a b c (classEdges b owlIntersectionOf h ∪ g)
  | oneOfNil {h : Term} {g : GraphDen} (seq : Sequence h [] g) :
      ClassRule a b (.cls owlNothing) (classEdges b owlOneOf h ∪ g)

theorem ClassRule.type_mem {a : Assignments} {b : BNodeId} {c : ClassExpr} {g : GraphDen}
    (r : ClassRule a b c g) :
    typeTriple (.bnode b) owlClass ∈ g ∨ typeTriple (.bnode b) owlRestriction ∈ g := by
  cases r <;> simp [classEdges, restrictionEdges, propertiesEdges]

theorem ClassRule.nonempty {a : Assignments} {b : BNodeId} {c : ClassExpr} {g : GraphDen}
    (r : ClassRule a b c g) : ∃ t, t ∈ g :=
  r.type_mem.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)

#print axioms nnInt_iff
#print axioms NNInt.functional
#print axioms ClassRule.type_mem
#print axioms ClassRule.nonempty

end L4Factoidal.OWL.Mapping
