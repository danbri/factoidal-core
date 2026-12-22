/-
One bounded proposal for OWL 2 Direct Semantics models with existential
restrictions. Several demands can share an object satisfying a stronger
conjunction. Extensions, cardinalities and exclusions are then checked
on every point by Finite.verify against the entire original axiom set.
-/
import L4Factoidal.OWL.FiniteSearch

namespace L4Factoidal.OWL.Finite
open L4Factoidal.RDF Struct

namespace FillerProposal

def maxObjects : Nat := 24
def maxAxioms : Nat := 512
def maxTerms : Nat := 256

private def parts : ClassExpr → List ClassExpr
  | .intersection cs => cs
  | c => [c]

private def name : ClassExpr → Option WfIri
  | .cls c => some c
  | _ => none

private def seed : Axiom → List ClassExpr
  | .classAssertion _ c _ => parts c
  | _ => []

private def expand (heads : List WfIri) : Axiom → List ClassExpr
  | .subClassOf _ (.cls c) d => if heads.contains c then parts d else []
  | .equivalentClasses _ cs =>
    if cs.any (fun c => (name c).any heads.contains) then cs.flatMap parts else []
  | _ => []

private structure Demand where
  property : WfIri
  inverse : Bool
  labels : List WfIri

private def demand : ClassExpr → Option Demand
  | .someValuesFrom p c => do
    let labels ← (parts c).mapM name
    let labels := (labels.filter (· != DS.thing)).eraseDups
    match p with
    | .prop q => return ⟨q,false,labels⟩
    | .inverse q => return ⟨q,true,labels⟩
  | _ => none

/-- The candidate shares a witness only in the same direction on the
same property. Use containment of label sets, independent of order. -/
private def covers (a b : Demand) : Bool :=
  a.property == b.property && a.inverse == b.inverse && b.labels.all a.labels.contains

private def maximal (ds : List Demand) : List Demand :=
  let distinct := ds.eraseDupsBy fun a b => covers a b && covers b a
  distinct.filter fun a => !distinct.any fun b => covers b a && !covers a b

/-- Point zero interprets all individual names and anonymous labels.
The other points need no individual name. -/
private def candidate (src : List WfIri) (ds : List Demand) : Model ds.length where
  classesAt c x :=
    match x.val with
    | 0 => src.contains c
    | i+1 => ds[i]?.any (·.labels.contains c)
  edges p x y :=
    match x.val,y.val with
    | 0,i+1 => ds[i]?.any fun d => !d.inverse && d.property == p
    | i+1,0 => ds[i]?.any fun d => d.inverse && d.property == p
    | _,_ => false

end FillerProposal

open FillerProposal in
/-- Try one proposal with one object per maximal positive filler and
one source. Limits apply to this producer alone. Failure is inconclusive. -/
def proposeFillers (cfg : Limits) (xs : List Axiom) : Option (Witness xs none) := do
  guard (cfg.maxProposalSteps > 0 && cfg.maxDepth > 0 && xs.length ≤ min cfg.maxAxioms maxAxioms)
  let start := xs.flatMap seed
  guard (!start.isEmpty)
  let heads := (start.filterMap name).eraseDups
  let requirements := start ++ xs.flatMap (expand heads)
  let cap := min cfg.maxProposalTerms maxTerms
  guard (requirements.length ≤ cap)
  let ds := requirements.filterMap demand
  guard (!ds.isEmpty && (ds.map (fun d => 1 + d.labels.length)).sum ≤ cap)
  let leaves := maximal ds
  guard (leaves.length + 1 ≤ maxObjects && xs.all (Search.within 1 0))
  verify xs none cfg.maxAssignments (candidate (requirements.filterMap name) leaves)

#print axioms proposeFillers

end L4Factoidal.OWL.Finite
