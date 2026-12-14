import L4Factoidal.OWL.MappingReach

/-! The reachability client distinguishes positive imports from the
reflexive import closure. The certification of membership is independent
of the order in which the worklist processes requests. -/
namespace L4Factoidal.OWL.Mapping.Reach.Tests
open L4Factoidal.RDF Struct.Imports

private def a : WfIri := ⟨"urn:doc:A",rfl⟩
private def b : WfIri := ⟨"urn:doc:B",rfl⟩
private def c : WfIri := ⟨"urn:doc:C",rfl⟩
private def d : WfIri := ⟨"urn:doc:D",rfl⟩
private def other : WfIri := ⟨"urn:doc:E",rfl⟩

-- Duplicate edges and a diamond at D. B, C, D are cyclic and E is unreachable.
private def graph (x : WfIri) : List WfIri :=
  if x == a then [b,c,b]
  else if x == b then [d,d]
  else if x == c then [d]
  else if x == d then [c,b]
  else [a]

private def same (xs ys : List WfIri) : Bool :=
  xs.length == ys.length && ys.all (fun i => xs.contains i)

private def check (edges : WfIri → List WfIri) (fuel : Nat) (root : WfIri)
    (expected imported : List WfIri) : Bool :=
  match closure edges fuel root with
  | none => false
  | some xs => same xs.val expected && same (positive edges xs.val) imported

#guard check graph 4 a [a,b,c,d] [b,c,d]
#guard check (fun x => (graph x).reverse) 4 a [a,b,c,d] [b,c,d]
#guard check graph 3 b [b,c,d] [b,c,d]
#guard check graph 5 other [other,a,b,c,d] [a,b,c,d]
#guard check (fun _ => []) 1 a [a] []
#guard check (fun x => [x,x]) 1 a [a] [a]

-- Never accept a partial closure.
#guard (closure graph 3 a).isNone
#guard (closure graph 2 b).isNone
#guard (closure graph 4 other).isNone
#guard (closure (fun _ => []) 0 a).isNone

-- Use the result's certificate directly to move between list membership
-- and the abstract imports relation, including a path back to its start.
example (xs : {ys : List WfIri // ∀ i, i ∈ ys ↔ Closure (fun x y => y ∈ graph x) b i}) :
    b ∈ positive graph xs.val := by
  apply (positive_iff xs.property b).mpr
  exact ⟨d,.step .self (by decide),by decide⟩

example : ¬ Closure (fun x y => y ∈ graph x) a other := by
  have done : (closure graph 4 a).isSome := by decide
  let xs := (closure graph 4 a).get done
  exact fun h => absurd ((xs.property other).mpr h) (by decide +revert)

end L4Factoidal.OWL.Mapping.Reach.Tests
