/-
A second producer for Finite.verify. Boolean coordinates describe a
possible interpretation on a small object domain. All constraints here
are search hints. In particular, failure to find an assignment carries
no semantic meaning, and a proposed countermodel must still exclude
every reassignment of anonymous individuals in the conclusion.
-/
import L4Factoidal.OWL.FiniteSearch
import L4Factoidal.OWL.ProposalClauses

namespace L4Factoidal.OWL.Finite
open L4Factoidal.RDF Struct
namespace Proposal

private inductive Coordinate where
  | cls (iri : String) (x : Nat)
  | edge (iri : String) (x y : Nat)
  | data (iri : String) (x : Nat)
  | name (iri : String) (x : Nat)
  | anon (label : String) (x : Nat)
  deriving BEq, Hashable

private def denotes : Individual → Nat → Coordinate
  | .named i => .name i.val
  | .anon i => .anon i

private structure Circuit where
  budget : Nat
  next : Nat := 2
  atoms : Std.HashMap Coordinate Nat := {}
  clauses : Clauses := [[1]]
  firstIndividual : Bool := true

private abbrev Build := StateT Circuit Option

private def spend (n : Nat := 1) : Build Unit := do
  guard (n ≤ (← get).budget)
  modify fun s => { s with budget := s.budget - n }

private def fresh : Build Lit := do
  let n := (← get).next
  modify fun s => { s with next := n + 1 }
  return n

private def atom (c : Coordinate) : Build Lit := do
  spend
  if let some i := (← get).atoms[c]? then return i
  let i ← fresh
  modify fun s => { s with atoms := s.atoms.insert c i.natAbs }
  return i

private def emit (ls : List Lit) : Build Unit := do
  spend
  modify fun s => { s with clauses := ls :: s.clauses }

-- A gate represents an entire conjunction, in both polarities.
private def conj (ls : List Lit) : Build Lit := do
  if ls.contains (-1) then return -1
  let ls := ls.filter (· != 1)
  match ls with
  | [] => return 1
  | [l] => return l
  | _ =>
    let g ← fresh
    for l in ls do emit [-g,l]
    emit (g :: ls.map (-·))
    return g

private def disj (ls : List Lit) : Build Lit := do
  return -(← conj (ls.map (-·)))

private def implies (l r : Lit) : Build Lit := disj [-l,r]

private def agree : List Lit → Build Lit
  | [] => pure 1
  | l :: ls => do
    let rest ← ls.mapM fun r => do conj [← implies l r, ← implies r l]
    conj rest

private def unique : List Lit → Build Lit
  | [] => pure 1
  | l :: ls => do
    spend
    conj [← implies l (-(← disj ls)), ← unique ls]

-- Each individual denotes exactly one point. Different individuals may
-- denote the same point. Fix the first at zero to remove a permutation.
private def ind (dom : List Nat) (a : Individual) (x : Nat) : Build Lit := do
  if dom.length == 1 then return 1
  if !(← get).atoms.contains (denotes a x) then
    let group ← dom.mapM fun y => atom (denotes a y)
    emit group
    emit [← unique group]
    if (← get).firstIndividual then
      emit [group.headD 1]
      modify fun s => { s with firstIndividual := false }
  atom (denotes a x)

private def cls (c : WfIri) (x : Nat) : Build Lit :=
  if c == DS.thing then pure 1 else if c == DS.nothing then pure (-1) else atom (.cls c.val x)

private def edge (p : WfIri) (x y : Nat) : Build Lit :=
  if p == DS.topObject then pure 1 else if p == DS.bottomObject then pure (-1)
  else atom (.edge p.val x y)

private def op : ObjPropExpr → Nat → Nat → Build Lit
  | .prop p,x,y => edge p x y
  | .inverse p,x,y => edge p y x

private def data (p : WfIri) (x : Nat) : Build Lit :=
  if p == DS.topData then pure 1 else if p == DS.bottomData then pure (-1)
  else atom (.data p.val x)

/-- Count qualifying points. Only called on domains of at most four points. -/
private def atLeast (k : Nat) : List Lit → Build Lit
  | [] => pure (if k == 0 then 1 else -1)
  | l :: ls => do
    if k == 0 then return 1
    if k > ls.length + 1 then return -1
    disj [← conj [l, ← atLeast (k-1) ls], ← atLeast k ls]

private def expr (dom : List Nat) : Nat → Nat → ClassExpr → Build Lit
  | 0, _, _ => failure
  | fuel+1, x, c => do
    spend
    let fillers := fun p (q : Option ClassExpr) => dom.mapM fun y => do
      let l ← op p x y
      match q with
      | none => pure l
      | some d => conj [l, ← expr dom fuel y d]
    match c with
    | .cls i => cls i x
    | .intersection cs => conj (← cs.mapM (expr dom fuel x))
    | .union cs => disj (← cs.mapM (expr dom fuel x))
    | .complement d => return -(← expr dom fuel x d)
    | .oneOf is => disj (← is.mapM fun a => ind dom a x)
    | .hasSelf p => op p x x
    | .hasValue p a => disj (← dom.mapM fun y => do conj [← op p x y, ← ind dom a y])
    | .someValuesFrom p d => disj (← fillers p (some d))
    | .allValuesFrom p d =>
      conj (← dom.mapM fun y => do implies (← op p x y) (← expr dom fuel y d))
    | .minCard k p q => atLeast k (← fillers p q)
    | .maxCard k p q => return -(← atLeast (k+1) (← fillers p q))
    | .exactCard k p q =>
      let fs ← fillers p q
      conj [← atLeast k fs, -(← atLeast (k+1) fs)]
    | .dataMinCard 0 _ _ => return 1
    | .dataHasValue p _ | .dataMinCard 1 p none => data p x
    | .dataMaxCard 0 p none | .dataExactCard 0 p none => return -(← data p x)
    | _ => failure

private def allAt (dom : List Nat) (f : Nat → Build Lit) : Build Lit := do
  conj (← dom.mapM f)

private def includeEdges (dom : List Nat) (ps : List ObjPropExpr) (sup : ObjPropExpr) :
    Build Lit :=
  allAt dom fun x => allAt dom fun z => do
    match ps with
    | [p] => implies (← op p x z) (← op sup x z)
    | [p,q] => allAt dom fun y => do
      disj [-(← op p x y), -(← op q y z), ← op sup x z]
    | _ => failure

private def characteristic (dom : List Nat) (ch : ObjPropChar) (p : ObjPropExpr) :
    Build Lit :=
  match ch with
  | .functional => allAt dom fun x => do unique (← dom.mapM (op p x))
  | .inverseFunctional => allAt dom fun y => do unique (← dom.mapM fun x => op p x y)
  | .reflexive => allAt dom fun x => op p x x
  | .irreflexive => allAt dom fun x => do return -(← op p x x)
  | .symmetric => allAt dom fun x => allAt dom fun y => do
    implies (← op p x y) (← op p y x)
  | .asymmetric => allAt dom fun x => allAt dom fun y => do
    implies (← op p x y) (-(← op p y x))
  | .transitive => includeEdges dom [p,p] p

private def assertion (dom : List Nat) (p : ObjPropExpr) (a b : Individual) : Build Lit :=
  allAt dom fun x => allAt dom fun y => do
    disj [-(← ind dom a x), -(← ind dom b y), ← op p x y]

private def operands (cs : List ClassExpr) : List ClassExpr :=
  cs.foldl (fun seen c => if seen.any (Structural.sameClass c) then seen else c :: seen) []

private def constraint (dom : List Nat) : Axiom → Build Lit
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => pure 1
  | .subClassOf _ c d => allAt dom fun x => do
    implies (← expr dom 64 x c) (← expr dom 64 x d)
  | .equivalentClasses _ cs => allAt dom fun x => do agree (← cs.mapM (expr dom 64 x))
  | .disjointClasses _ cs => allAt dom fun x => do
    unique (← (operands cs).mapM (expr dom 64 x))
  | .disjointUnion _ c cs => allAt dom fun x => do
    let parts ← (operands cs).mapM (expr dom 64 x)
    conj [← unique parts, ← agree [← cls c x, ← disj parts]]
  | .objectPropertyDomain _ p c => allAt dom fun x => allAt dom fun y => do
    implies (← op p x y) (← expr dom 64 x c)
  | .objectPropertyRange _ p c => allAt dom fun x => allAt dom fun y => do
    implies (← op p x y) (← expr dom 64 y c)
  | .objectPropertyCharacteristic _ ch p => characteristic dom ch p
  | .subObjectPropertyOf _ sub sup => includeEdges dom (Structural.subOperands sub) sup
  | .inverseObjectProperties _ p q => allAt dom fun x => allAt dom fun y => do
    agree [← op p x y, ← op q y x]
  | .equivalentObjectProperties _ ps => allAt dom fun x => allAt dom fun y => do
    agree (← ps.mapM fun p => op p x y)
  | .classAssertion _ c i => allAt dom fun x => do
    implies (← ind dom i x) (← expr dom 64 x c)
  | .objectPropertyAssertion _ p a b => assertion dom p a b
  | .negativeObjectPropertyAssertion _ p a b => do return -(← assertion dom p a b)
  | .dataPropertyAssertion _ p a _ => allAt dom fun x => do
    implies (← ind dom a x) (← data p x)
  | .negativeDataPropertyAssertion _ p a _ => allAt dom fun x => do
    implies (← ind dom a x) (-(← data p x))
  | .sameIndividual _ is => allAt dom fun x => do agree (← is.mapM fun i => ind dom i x)
  | .differentIndividuals _ is => allAt dom fun x => do
    let distinct := is.eraseDupsBy (fun i j => denotes i 0 == denotes j 0)
    unique (← distinct.mapM fun i => ind dom i x)
  | _ => failure

private def encode (dom : List Nat) (xs : List Axiom) (goal : Option (List Axiom)) :
    Build Unit := do
  for ax in xs do emit [← constraint dom ax]
  if let some ys := goal then
    let obligations ← ys.mapM (constraint dom)
    emit (obligations.map (-·))

private def decode (n : Nat) (s : Circuit) (a : Assignment) : Model n :=
  let bit := fun c => ((s.atoms[c]?.bind fun i => a[i]?.join).getD false)
  let point := fun name => ((points n).find? fun x => bit (denotes name x.val)).getD 0
  { named := fun i => point (.named i)
    anonymous := fun label => point (.anon label)
    classesAt := fun c x => bit (.cls c.val x.val)
    edges := fun p x y => bit (.edge p.val x.val y.val)
    dataAt := fun d x => bit (.data d.val x.val) }

def candidate (cfg : Limits) (xs : List Axiom) (goal : Option (List Axiom)) (n : Nat) :
    Option (Model n) := do
  guard (n < 4)
  let (_,s) ← (encode (List.range (n+1)) xs goal).run { budget := cfg.maxProposalTerms }
  let a ← findAssignment cfg.maxProposalSteps s.next s.clauses.reverse
  return decode n s a

end Proposal

/-- The producer can miss models. Every accepted answer is checked
independently of the clause encoding and the propositional search. -/
def propose (cfg : Limits) (xs : List Axiom) (goal : Option (List Axiom)) :
    Option (Witness xs goal) := do
  let all := xs ++ goal.getD []
  guard (cfg.maxProposalSteps > 0 && all.length ≤ cfg.maxAxioms)
  guard (all.all (Search.within 64 128))
  let several := all.all (Search.within (min cfg.maxDepth 6) cfg.maxChainLength)
  (if several then [0,1,2,3] else [0] : List Nat).findSome? fun n => do
    let m ← Proposal.candidate cfg xs goal n
    verify xs goal cfg.maxAssignments m

#print axioms propose
end L4Factoidal.OWL.Finite
