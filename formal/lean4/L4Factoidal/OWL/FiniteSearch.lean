/-
A bounded producer of candidate interpretations. Its options and the
order in which proposals are tried are engineering choices. Soundness
depends only on the returned witness passing the semantic checks in
FiniteWitness and FiniteCountermodels. All failures leave the question
open. The search makes no use of a task's expected answer.
-/
import L4Factoidal.OWL.FiniteCountermodels

namespace L4Factoidal.OWL.Finite
open L4Factoidal.RDF Struct

structure Limits where
  maxAxioms : Nat := 128
  maxBits : Nat := 6
  maxAssignments : Nat := 256
  /-- Maximum nested object quantifiers and cardinalities when trying
  more than one object. Each level can visit the whole domain. -/
  maxDepth : Nat := 6
  /-- Maximum property chain length when trying more than one object. -/
  maxChainLength : Nat := 64
  /-- Independent budget for Boolean proposals per object domain.
  Zero disables that producer. -/
  maxProposalSteps : Nat := 128
  maxProposalTerms : Nat := 4096
  /-- Independent search steps per proposed object relation.
  Setting either this or maxProposalSteps to zero disables that search. -/
  maxEdgeSteps : Nat := 512

/-- The producer builds an eager list of at most 4096 bit patterns. -/
def Limits.bitBudget (cfg : Limits) : Nat := min cfg.maxBits 12

/-- An absent goal asks for a model. A present goal, even the empty
ontology, asks for a countermodel. -/
structure Witness (xs : List Axiom) (goal : Option (List Axiom)) where
  n : Nat
  model : Model n
  accepts : model.accepts xs = true
  limit : Nat
  excludes : ∀ ys, goal = some ys → model.excludes limit ys = true

namespace Witness
variable {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)
  {xs ys : List Axiom}

theorem consistent (hit : Witness xs none) : DS.Satisfiable v (fun a => a ∈ xs) :=
  hit.model.satisfiable v hit.accepts

theorem negative (hit : Witness xs (some ys)) (scope : ∀ a ∈ ys, DS.Scope.axiom v a) :
    ¬ DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) :=
  hit.model.counterexample_sound v (limit := hit.limit) scope
    (by rw [Model.counterexample,hit.accepts,hit.excludes ys rfl]; rfl)

end Witness

/-- A caller can also propose an interpretation directly, independent
of the built-in search and its limits on axioms and bits. -/
def verify {n : Nat} (xs : List Axiom) (goal : Option (List Axiom))
    (limit : Nat) (m : Model n) : Option (Witness xs goal) :=
  if h : m.accepts xs then
    match goal with
    | none => some ⟨n,m,h,limit,fun _ eq => by contradiction⟩
    | some ys =>
      if bad : m.excludes limit ys then
        some ⟨n,m,h,limit,fun _ eq => by cases eq; exact bad⟩
      else none
  else none

namespace Search

-- Even a single axiom can contain many nested restrictions. The first
-- argument bounds recursion through Boolean connectives as well. The
-- second only counts steps that may inspect every possible successor.
private def fits : Nat → Nat → ClassExpr → Bool
  | 0, _, _ => false
  | fuel+1, depth, c =>
    match c with
    | .intersection cs | .union cs => cs.all (fits fuel depth)
    | .complement d => fits fuel depth d
    | .someValuesFrom _ d | .allValuesFrom _ d =>
      depth != 0 && fits fuel (depth - 1) d
    | .minCard _ _ d | .maxCard _ _ d | .exactCard _ _ d =>
      depth != 0 && d.all (fits fuel (depth - 1))
    | _ => true

def within (depth chain : Nat) : Axiom → Bool
  | .subClassOf _ a b => fits 64 depth a && fits 64 depth b
  | .equivalentClasses _ cs | .disjointClasses _ cs | .disjointUnion _ _ cs =>
    cs.all (fits 64 depth)
  | .objectPropertyDomain _ _ c | .objectPropertyRange _ _ c
  | .classAssertion _ c _ | .hasKey _ c _ _ => fits 64 depth c
  | .subObjectPropertyOf _ (.chain ps) _ => decide (ps.length ≤ chain)
  | _ => true

-- Only proposed coordinates of the model vary. The checker still sees
-- every axiom, including each use of a name absent from this inventory.
private def className : ClassExpr → List (EntityKind × WfIri)
  | .cls c => [(.cls,c)]
  | _ => []

private def propName : ObjPropExpr → List (EntityKind × WfIri)
  | .prop p | .inverse p => [(.objectProperty,p)]

private def symbols : Axiom → List (EntityKind × WfIri)
  | .declaration _ k i => [(k,i)]
  | .subClassOf _ a b => className a ++ className b
  | .equivalentClasses _ cs | .disjointClasses _ cs => cs.flatMap className
  | .classAssertion _ c _ => className c
  | .objectPropertyAssertion _ p _ _ | .negativeObjectPropertyAssertion _ p _ _ =>
    propName p
  | .objectPropertyDomain _ p c | .objectPropertyRange _ p c => propName p ++ className c
  | .equivalentObjectProperties _ ps | .disjointObjectProperties _ ps => ps.flatMap propName
  | .objectPropertyCharacteristic _ _ p => propName p
  | _ => []

private def dimension : EntityKind × WfIri → Bool
  | (.cls,i) => i != DS.thing && i != DS.nothing
  | (.objectProperty,i) => i != DS.topObject && i != DS.bottomObject
  | (.dataProperty,i) => i != DS.topData && i != DS.bottomData
  | _ => false

/-- On a singleton, each varying extension has one truth value. A
class and an object property with the same IRI have independent bits. -/
private def single (f : EntityKind × WfIri → Bool) : Model 0 where
  classesAt c _ := f (.cls,c)
  edges p _ _ := f (.objectProperty,p)
  dataAt d _ := f (.dataProperty,d)

/-- Seed a singleton from class assertions and nonempty nominals, then
try a few rounds of named class inclusions. The verifier still checks
the entire premise, including all complex expressions and properties.
A property sharing an IRI with a class gets its own proposal. -/
private def seeded (xs : List Axiom) (compound : Bool) : Model 0 :=
  let facts := xs.flatMap fun
    | .classAssertion _ c _ => className c
    | .objectPropertyAssertion _ p _ _ => propName p
    | .dataPropertyAssertion _ p _ _ => [(.dataProperty,p)]
    | _ => []
  let grow := fun (known : List (EntityKind × WfIri)) =>
    let simple : ClassExpr → Bool
      | .cls c => c == DS.thing || known.contains (.cls,c)
      | .oneOf is => !is.isEmpty
      | _ => false
    -- A second proposal also propagates complex descriptions that
    -- hold on the current singleton. Non-monotone expressions can
    -- change their truth value, so only verification can accept it.
    let current := single (known.contains ·)
    let holds := fun c => if compound then Model.covers c && current.expr c 0 else simple c
    let extra := xs.flatMap fun
      | .subClassOf _ a b => if holds a then className b else []
      | .equivalentClasses _ cs => if cs.any holds then cs.flatMap className else []
      | _ => []
    (known ++ extra).eraseDups
  let known := grow (grow (grow facts))
  single (known.contains ·)

private def singleton (cfg : Limits) (xs : List Axiom) (goal : Option (List Axiom))
    (dims : List (EntityKind × WfIri)) : Option (Witness xs goal) :=
  let trial := fun m : Model 0 => verify xs goal cfg.maxAssignments m
  trial (single fun _ => false) <|> trial (single fun _ => true) <|>
    if dims.length ≤ cfg.bitBudget then
      (List.range (2 ^ dims.length)).findSome? fun bits =>
        trial (single fun key => ((dims.idxOf? key).map bits.testBit).getD false)
    else
      (dims.take cfg.bitBudget).findSome? fun k =>
        trial (single (· == k)) <|> trial (single (· != k))

private def individuals : Axiom → List Individual
  | .classAssertion _ _ i | .dataPropertyAssertion _ _ i _
  | .negativeDataPropertyAssertion _ _ i _ => [i]
  | .sameIndividual _ is | .differentIndividuals _ is => is
  | .objectPropertyAssertion _ _ i j | .negativeObjectPropertyAssertion _ _ i j => [i,j]
  | _ => []

private def same : Individual → Individual → Bool
  | .named i,.named j => i == j
  | .anon i,.anon j => i == j
  | _,_ => false

private def names (n : Nat) (is : List Individual) : Individual → Point n :=
  fun a => Fin.ofNat (n+1) (is.findIdx (same a))

private def asserted (n : Nat) (xs : List Axiom) (who : Individual → Point n) :
    Model n where
  named i := who (.named i)
  anonymous a := who (.anon a)
  classesAt c x := xs.any fun
    | .classAssertion _ (.cls d) i => d == c && who i == x
    | _ => false
  edges p x y := xs.any fun
    | .objectPropertyAssertion _ (.prop q) i j => q == p && who i == x && who j == y
    | .objectPropertyAssertion _ (.inverse q) i j => q == p && who i == y && who j == x
    | _ => false
  dataAt d x := xs.any fun
    | .dataPropertyAssertion _ e i _ => d == e && who i == x
    | _ => false

private def distinctNames (is : List Individual) : List Individual :=
  is.foldr (fun x acc => if acc.any (same x) then acc else x :: acc) []

private def several (cfg : Limits) (xs : List Axiom) (goal : Option (List Axiom))
    (is : List Individual) (n : Nat) : Option (Witness xs goal) :=
  let m := asserted n xs (names n is)
  let trial := fun t : Model n => verify xs goal cfg.maxAssignments t
  trial m <|>
    trial { m with edges := fun _ x y => x == y } <|>
    trial { m with edges := fun _ _ _ => true } <|>
    trial { m with classesAt := fun _ _ => true } <|>
    trial { m with classesAt := fun _ _ => true, edges := fun _ _ _ => true }

end Search

/-- Try a small range of interpretations. Candidate selection does not
impose a unique name assumption on the interpretation relation.
The hard limits are 64 levels of class syntax and 128 links per chain.
On two to four objects at most six levels may enumerate successors
(up to 4^6 paths per nested occurrence). These bounds affect only this
producer. They impose no restrictions on `verify` or on Direct Semantics. -/
def search (cfg : Limits) (xs : List Axiom) (goal : Option (List Axiom)) :
    Option (Witness xs goal) :=
  let all := xs ++ goal.getD []
  if all.length > cfg.maxAxioms || !(all.all (Search.within 64 128)) then none
  else
    let dims := ((all.flatMap Search.symbols).filter Search.dimension).eraseDups
    Search.singleton cfg xs goal dims <|>
      verify xs goal cfg.maxAssignments (Search.seeded xs false) <|>
      verify xs goal cfg.maxAssignments (Search.seeded xs true) <|>
      if all.all (Search.within (min cfg.maxDepth 6) cfg.maxChainLength) then
        let is := Search.distinctNames (all.flatMap Search.individuals)
        ([1,2,3] : List Nat).findSome? (Search.several cfg xs goal is)
      else none

#print axioms Witness.consistent
#print axioms Witness.negative
#print axioms search

end L4Factoidal.OWL.Finite
