/-
Finite client for OWL 2 Mapping to RDF Graphs, second edition, Table 13.
The witness for each restriction gives the exact matched triples. The
enclosing parser must verify their presence, consume them and check
the resulting assignments before proceeding.
-/
import L4Factoidal.OWL.MappingMatch
import L4Factoidal.OWL.MappingSequenceCheck
import L4Factoidal.OWL.NumericCode

namespace L4Factoidal.OWL.Mapping.Match
open L4Factoidal.RDF Struct

/-- Check NN_INT by value. For example, +002 as an integer and 6/3
as a rational both denote two. The choice of candidate natural is
checked against the full rational before accepting it. -/
def readNNInt (l : WfLiteral) : Option Nat :=
  (DS.Numeric.readCode l).bind fun q =>
    let n := q.num.toNat
    if q = (n : Rat) then some n else none

theorem readNNInt_iff (l : WfLiteral) (n : Nat) :
    readNNInt l = some n ↔ NNInt l n := by
  rw [NNInt, ← DS.Numeric.readCode_eq]
  unfold readNNInt
  constructor
  · rintro h
    obtain ⟨q,e,eq⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at eq
    split at eq
    · rename_i he
      rw [e, he, Option.some.inj eq]
    · contradiction
  · intro e
    simp [e]

private def basic (b : BNodeId) (y : Subject) (k : WfIri) (o : Term) : List Triple :=
  [typeTriple (.bnode b) owlRestriction, ⟨.bnode b, owlOnProperty, y.toTerm⟩, ⟨.bnode b,k,o⟩]

private theorem basic_eq (b : BNodeId) (y : Subject) (k : WfIri) (o : Term) :
    GraphDen.ofList (basic b y k o) = restrictionEdges b y k o := by
  apply GraphDen.ext
  intro t
  simp [basic, restrictionEdges]

private def single {a : Assignments} {b : BNodeId} {y : Subject} {k : WfIri} {o : Term}
    (c : ClassExpr) (rule : ClassRule a b c (restrictionEdges b y k o)) : ClassMatch a b :=
  ⟨c, basic b y k o, by rw [basic_eq]; exact rule⟩

private def qualified {a : Assignments} {b : BNodeId} {y : Subject} {k j : WfIri}
    {o v : Term} (c : ClassExpr)
    (rule : ClassRule a b c (restrictionEdges b y k o ∪ {⟨.bnode b,j,v⟩})) : ClassMatch a b :=
  ⟨c, basic b y k o ++ [⟨.bnode b,j,v⟩], by
    rw [GraphDen.ofList_append, basic_eq, ofList_one]
    exact rule⟩

private def countAt {a : Assignments} {b : BNodeId} (xs : List Triple) (k : WfIri)
    (use : ∀ {l : WfLiteral} {n : Nat}, NNInt l n → ClassMatch a b) : Option (ClassMatch a b) := do
  let some (.literal l) := first xs (.bnode b) k | none
  match h : readNNInt l with
  | none => none
  | some n => some (use ((readNNInt_iff l n).mp h))

private def objectCards {a : Assignments} {b : BNodeId} (xs : List Triple)
    {y : Subject} {p : ObjPropExpr} (op : a.OPE y = some p) : Option (ClassMatch a b) :=
  let filled := do
    let z ← subject xs (.bnode b) owlOnClass
    match h : a.CE z with
    | none => none
    | some c =>
      countAt xs owlMinQualifiedCardinality
        (fun n => qualified (.minCard _ p (some c)) (.minCardQualified n op h)) <|>
      countAt xs owlMaxQualifiedCardinality
        (fun n => qualified (.maxCard _ p (some c)) (.maxCardQualified n op h)) <|>
      countAt xs owlQualifiedCardinality
        (fun n => qualified (.exactCard _ p (some c)) (.exactCardQualified n op h))
  countAt xs owlMinCardinality (fun n => single (.minCard _ p none) (.minCard n op)) <|>
  countAt xs owlMaxCardinality (fun n => single (.maxCard _ p none) (.maxCard n op)) <|>
  countAt xs owlCardinality (fun n => single (.exactCard _ p none) (.exactCard n op)) <|>
  filled

private def dataCards {a : Assignments} {b : BNodeId} (xs : List Triple)
    {y : Subject} {p : WfIri} (dp : a.DPE y = some p) : Option (ClassMatch a b) :=
  let filled := do
    let z ← subject xs (.bnode b) owlOnDataRange
    match h : a.DR z with
    | none => none
    | some c =>
      countAt xs owlMinQualifiedCardinality
        (fun n => qualified (.dataMinCard _ p (some c)) (.dataMinCardQualified n dp h)) <|>
      countAt xs owlMaxQualifiedCardinality
        (fun n => qualified (.dataMaxCard _ p (some c)) (.dataMaxCardQualified n dp h)) <|>
      countAt xs owlQualifiedCardinality
        (fun n => qualified (.dataExactCard _ p (some c)) (.dataExactCardQualified n dp h))
  countAt xs owlMinCardinality (fun n => single (.dataMinCard _ p none) (.dataMinCard n dp)) <|>
  countAt xs owlMaxCardinality (fun n => single (.dataMaxCard _ p none) (.dataMaxCard n dp)) <|>
  countAt xs owlCardinality (fun n => single (.dataExactCard _ p none) (.dataExactCard n dp)) <|>
  filled

private def objectRestriction {a : Assignments} {b : BNodeId} (xs : List Triple)
    {y : Subject} {p : ObjPropExpr} (op : a.OPE y = some p) : Option (ClassMatch a b) :=
  let someValues := do
    let z ← subject xs (.bnode b) owlSomeValuesFrom
    match h : a.CE z with
    | none => none
    | some c => some (single (.someValuesFrom p c) (.someValuesFrom op h))
  let allValues := do
    let z ← subject xs (.bnode b) owlAllValuesFrom
    match h : a.CE z with
    | none => none
    | some c => some (single (.allValuesFrom p c) (.allValuesFrom op h))
  let hasValue := match first xs (.bnode b) owlHasValue with
    | some (.iri z) => some (single (.hasValue p (.named z)) (.hasValue z op))
    | _ => none
  let hasSelf := if first xs (.bnode b) owlHasSelf == some (.literal trueLiteral)
    then some (single (.hasSelf p) (.hasSelf op)) else none
  someValues <|> allValues <|> hasValue <|> hasSelf <|> objectCards xs op

private def dataRestriction {a : Assignments} {b : BNodeId} (xs : List Triple)
    {y : Subject} {p : WfIri} (dp : a.DPE y = some p) : Option (ClassMatch a b) :=
  let someValues := do
    let z ← subject xs (.bnode b) owlSomeValuesFrom
    match h : a.DR z with
    | none => none
    | some c => some (single (.dataSomeValuesFrom [p] c) (.dataSomeValuesFrom dp h))
  let allValues := do
    let z ← subject xs (.bnode b) owlAllValuesFrom
    match h : a.DR z with
    | none => none
    | some c => some (single (.dataAllValuesFrom [p] c) (.dataAllValuesFrom dp h))
  let hasValue := match first xs (.bnode b) owlHasValue with
    | some (.literal l) =>
      if hl : l.val.direction = none then
        some (single (.dataHasValue p l) (.dataHasValue dp hl))
      else none
    | _ => none
  someValues <|> allValues <|> hasValue <|> dataCards xs dp

private def withList {a : Assignments} {b : BNodeId} {h : Term} {k : WfIri} {z : Subject}
    {ts : List Triple} (c : ClassExpr)
    (rule : ClassRule a b c (propertiesEdges b h k z ∪ .ofList ts)) : ClassMatch a b :=
  ⟨c, [typeTriple (.bnode b) owlRestriction, ⟨.bnode b, owlOnProperties, h⟩,
      ⟨.bnode b, k, z.toTerm⟩] ++ ts, by
    rw [GraphDen.ofList_append, ofList_cons, ofList_cons, ofList_one]
    exact rule⟩

private def listRestriction (a : Assignments) (xs : List Triple) (b : BNodeId) :
    Option (ClassMatch a b) := do
  let h ← first xs (.bnode b) owlOnProperties
  let ⟨ys,ts⟩ ← subjects xs h
  if arity : 1 ≤ ys.length then
    let ps ← assign a.DPE ys
    let someValues := do
      let z ← subject xs (.bnode b) owlSomeValuesFrom
      match e : a.DR z with
      | none => none
      | some c => some (withList (.dataSomeValuesFrom ps.val c)
          (.dataSomeValuesFromList ts.property arity ps.property e))
    let allValues := do
      let z ← subject xs (.bnode b) owlAllValuesFrom
      match e : a.DR z with
      | none => none
      | some c => some (withList (.dataAllValuesFrom ps.val c)
          (.dataAllValuesFromList ts.property arity ps.property e))
    someValues <|> allValues
  else none

/-- Select a Table 13 restriction with a currently defined property
and, where applicable, a currently defined filler. The derivation in
the result uses exactly the listed triples, even for a property list.
The surrounding parser checks availability and global conditions. -/
def restriction (a : Assignments) (xs : List Triple) (b : BNodeId) :
    Option (ClassMatch a b) := do
  guard (xs.contains (typeTriple (.bnode b) owlRestriction))
  match subject xs (.bnode b) owlOnProperty with
  | none => listRestriction a xs b
  | some y =>
    match op : a.OPE y with
    | some _ => objectRestriction xs op
    | none =>
      match dp : a.DPE y with
      | some _ => dataRestriction xs dp
      | none => none

theorem restriction_sound {a : Assignments} {xs : List Triple} {b : BNodeId}
    {c : ClassExpr} {ts : List Triple}
    (ok : (restriction a xs b).map (fun w => (w.1, w.2.val)) = some (c, ts)) :
    ClassRule a b c (.ofList ts) := by
  obtain ⟨w, _, e⟩ := Option.map_eq_some_iff.mp ok
  cases e
  exact w.2.property

#print axioms readNNInt_iff
#print axioms restriction_sound

end L4Factoidal.OWL.Mapping.Match
