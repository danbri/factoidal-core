/-
A bounded producer of candidate OWL 2 Direct Semantics interpretations.
Choose a small object relation from assertions before searching for class
extensions. This avoids a separate propositional variable for every pair
of points. The chosen graph need not contain all edges required in a
model. Every candidate goes through Finite.verify on the original input.
-/
import L4Factoidal.OWL.FiniteSearch
import L4Factoidal.OWL.ProposalClauses

namespace L4Factoidal.OWL.Finite
open L4Factoidal.RDF Struct

namespace EdgeProposal
open Proposal

def maxObjects : Nat := 24
def maxAxioms : Nat := 512
def maxFrames : Nat := 6
def maxSteps : Nat := 512
def maxTerms : Nat := 16384

private abbrev Pair := WfIri × WfIri

private def link : Axiom → Option (WfIri × Pair)
  | .objectPropertyAssertion _ (.prop p) (.named a) (.named b) => some (p,a,b)
  | .objectPropertyAssertion _ (.inverse p) (.named a) (.named b) => some (p,b,a)
  | _ => none

private def subject : Axiom → Option WfIri
  | .classAssertion _ _ (.named a) => some a
  | _ => none

private def inert : Axiom → Bool
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | _ => false

private def definitionPair : Axiom → Option (WfIri × ClassExpr)
  | .equivalentClasses _ [.cls i, d] | .equivalentClasses _ [d, .cls i] => some (i,d)
  | _ => none

private def relevant (ax : Axiom) : Bool :=
  inert ax || (definitionPair ax).isSome || (subject ax).isSome || (link ax).isSome

/-- A frame fixes the denotation of individuals and the relation of one
property. Other properties may still be empty or have loops at a point. -/
private structure Frame where
  role : WfIri
  size : Nat
  index : WfIri → Nat
  edges : List (Nat × Nat)

private def Frame.targets (f : Frame) (x : Nat) : List Nat :=
  f.edges.filterMap fun (i,j) => if i == x then some j else none

/-- Optionally identify a terminal target whose only membership is
owl:Thing with a more constrained target of the same source. This is
one search choice. There is no unique name or equality assumption. -/
private def frame (xs : List Axiom) (p : WfIri) (links : List Pair)
    (names : List WfIri) (merge : Bool) : Frame :=
  let constrained := ((links.map Prod.fst) ++ xs.filterMap fun
    | .classAssertion _ (.cls c) (.named a) => if c == DS.thing then none else some a
    | ax => subject ax).eraseDups
  let alias := fun i =>
    if !merge || constrained.contains i then i
    else (links.findSome? fun (a,b) =>
      if b == i then links.findSome? fun (c,d) =>
        if c == a && constrained.contains d then some d else none
      else none).getD i
  let keys := (names.map alias).eraseDups
  let table := names.map fun i => (i, keys.idxOf (alias i))
  let index := fun i => (table.lookup i).getD 0
  ⟨p,keys.length,index,(links.map fun (i,j) => (index i,index j)).eraseDups⟩

/-- In an acyclic graph, try continuing a longest path towards an
isolated individual. Prefer an endpoint with several positive types.
An intermediate point allows a fresh existential witness. -/
private def extensions (xs : List Axiom) (f : Frame) : List Frame := Id.run do
  let ends := f.edges.map Prod.snd
  let starts := f.edges.map Prod.fst
  let detached := (List.range f.size).filter fun i => !ends.contains i && !starts.contains i
  let i :: more := detached | return []
  let weight := fun n => xs.countP fun
    | .classAssertion _ (.cls c) (.named a) => c != DS.thing && f.index a == n
    | _ => false
  let dest := more.foldl (fun best j => if weight j > weight best then j else best) i
  let mut layer := ends
  for _ in [:f.size] do
    let next := f.edges.filterMap fun (a,b) => if layer.contains a then some b else none
    if next.isEmpty then
      let last :: _ := layer | return []
      let short := { f with edges := (last,dest) :: f.edges }
      if f.size == maxObjects then return [short]
      let edges := (last,f.size) :: (f.size,dest) :: f.edges
      let long := { f with size := f.size + 1, edges }
      return [short,long]
    layer := next
  return []

private inductive Key where
  | cls (iri : String) (x : Nat)
  | loop (iri : String) (x : Nat)
  | data (iri : String) (x : Nat)
  deriving BEq, Hashable

private structure Circuit where
  remaining : Nat
  next : Nat := 2
  keys : Std.HashMap Key Nat := {}
  clauses : Clauses := [[1]]

private abbrev Build := StateT Circuit Option

private def fresh : Build Lit := do
  let n := (← get).next
  modify fun s => { s with next := n + 1 }
  return n

private def atom (k : Key) : Build Lit := do
  if let some n := (← get).keys[k]? then return n
  let l ← fresh
  modify fun s => { s with keys := s.keys.insert k l.natAbs }
  return l

private def emit (clause : List Lit) : Build Unit := do
  guard ((← get).remaining > 0)
  modify fun s => { s with remaining := s.remaining - 1, clauses := clause :: s.clauses }

/-- l is true exactly when every member of the list is true. -/
private def define (l : Lit) (ls : List Lit) : Build Unit := do
  for t in ls do emit [-l,t]
  emit (l :: ls.map (-·))

private def allOf : List Lit → Build Lit
  | [] => pure 1
  | [l] => pure l
  | ls => do
    let l ← fresh
    define l ls
    return l

private def cls (i : WfIri) (x : Nat) : Build Lit :=
  if i == DS.thing then pure 1 else if i == DS.nothing then pure (-1) else atom (.cls i.val x)

private def signed (x : Nat) : ClassExpr → Build Lit
  | .cls c => cls c x
  | .complement (.cls c) => do return -(← cls c x)
  | _ => failure

private def presence (f : Frame) (x : Nat) : ObjPropExpr → Build Lit
  | .prop p | .inverse p =>
    if p == f.role then failure else atom (.loop p.val x)

/-- Constraints for shallow definitions. Unqualified cardinality tests
on auxiliary properties only ask whether the extension is empty. -/
private def terms (f : Frame) (x : Nat) : ClassExpr → Build (List Lit)
  | .intersection cs => cs.mapM (signed x)
  | .someValuesFrom (.prop p) d => do
    guard (p == f.role)
    let ts ← (f.targets x).mapM fun y => signed y d
    return [-(← allOf (ts.map (-·)))]
  | .allValuesFrom (.prop p) d => do
    guard (p == f.role)
    (f.targets x).mapM fun y => signed y d
  | .minCard 1 p none => do return [← presence f x p]
  | .maxCard 0 p none | .exactCard 0 p none => do return [-(← presence f x p)]
  | .dataMinCard 1 p none => do return [← atom (.data p.val x)]
  | .dataMaxCard 0 p none | .dataExactCard 0 p none => do return [-(← atom (.data p.val x))]
  | c => do return [← signed x c]

private def encode (f : Frame) (xs : List Axiom) (goal : Option (List Axiom)) :
    Build Unit := do
  for ax in xs do
    if let .classAssertion _ c (.named a) := ax then
      for l in ← terms f (f.index a) c do emit [l]
  if let some ys := goal then
    let mut negated := []
    for ax in ys do
      if let .classAssertion _ c (.named a) := ax then
        negated := (-(← signed (f.index a) c)) :: negated
      else guard (inert ax)
    emit negated
  let defs := xs.filterMap definitionPair
  for x in [:f.size] do
    for (c,d) in defs do define (← cls c x) (← terms f x d)

private def decode (f : Frame) (s : Circuit) (a : Assignment) : Model (f.size - 1) :=
  let bit := fun (k : Key) => ((s.keys[k]?.bind fun i => a[i]?.join).getD false)
  { named := fun i => Fin.ofNat _ (f.index i)
    classesAt := fun c x => bit (.cls c.val x.val)
    edges := fun p x y =>
      if p == f.role then f.edges.contains (x.val,y.val) else x == y && bit (.loop p.val x.val)
    dataAt := fun p x => bit (.data p.val x.val) }

private def tryFrame (cfg : Limits) (xs : List Axiom) (goal : Option (List Axiom)) (f : Frame) :
    Option (Witness xs goal) := do
  let (_,s) ← (encode f xs goal).run { remaining := min cfg.maxProposalTerms maxTerms }
  let a ← findAssignment (min cfg.maxEdgeSteps maxSteps) s.next s.clauses.reverse
  verify xs goal cfg.maxAssignments (decode f s a)

end EdgeProposal

open EdgeProposal in
/-- Try a small family of interpretations for definitions over a single
asserted object relation. Search failure is inconclusive. -/
def proposeEdges (cfg : Limits) (xs : List Axiom) (goal : Option (List Axiom)) :
    Option (Witness xs goal) := do
  let all := xs ++ goal.getD []
  guard (cfg.maxProposalSteps > 0 && cfg.maxEdgeSteps > 0 && cfg.maxProposalTerms > 0)
  guard (all.length ≤ min cfg.maxAxioms maxAxioms)
  guard (xs.any (fun ax => (definitionPair ax).isSome) && xs.all relevant)
  let arcs := (xs.filterMap link).eraseDups
  let (p,_) :: _ := arcs | none
  guard (arcs.all (·.1 == p) && all.all (Search.within (min cfg.maxDepth 1) 0))
  let pairs := arcs.map Prod.snd
  let names := ((all.filterMap subject) ++ pairs.flatMap fun (a,b) => [a,b]).eraseDups
  guard (names.length ≤ maxObjects)
  let plain := frame xs p pairs names false
  let shared := frame xs p pairs names true
  let tries := if shared.size == plain.size then [plain] else [plain,shared]
  let frames := (tries ++ tries.flatMap (extensions xs)).take maxFrames
  frames.findSome? (tryFrame cfg xs goal)

#print axioms proposeEdges

end L4Factoidal.OWL.Finite
