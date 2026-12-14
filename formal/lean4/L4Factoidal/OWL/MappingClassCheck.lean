/-
Candidate class constructors for OWL 2 Mapping to RDF Graphs,
Tables 13 and 15. The caller checks occurrence and consumes all
the triples. Each proposal includes a derivation of its exact shape.
-/
import L4Factoidal.OWL.MappingMatch
import L4Factoidal.OWL.MappingSequenceCheck

namespace L4Factoidal.OWL.Mapping.Match
open L4Factoidal.RDF Struct

private def joined {a : Assignments} {b : BNodeId} (p : WfIri) (h : Term)
    (ts : List Triple) (c : ClassExpr)
    (ok : ClassRule a b c (classEdges b p h ∪ GraphDen.ofList ts)) : ClassMatch a b :=
  ⟨c, [typeTriple (.bnode b) owlClass, ⟨.bnode b, p, h⟩] ++ ts, by
    rw [GraphDen.ofList_append, ofList_cons, ofList_one]
    exact ok⟩

private def booleanClass (a : Assignments) (xs : List Triple) (b : BNodeId)
    (union : Bool) : Option (ClassMatch a b) := do
  let head ← first xs (.bnode b) (if union then owlUnionOf else owlIntersectionOf)
  match ← subjects xs head with
  | ⟨[], ts⟩ =>
    if union then return joined owlUnionOf head ts.val _ (.unionNil ts.property)
    else return joined owlIntersectionOf head ts.val _ (.intersectionNil ts.property)
  | ⟨[y], ts⟩ =>
    match hc : a.CE y with
    | none => none
    | some c =>
      if union then return joined owlUnionOf head ts.val c (.unionSingle (y := y) ts.property hc)
      else return joined owlIntersectionOf head ts.val c (.intersectionSingle (y := y) ts.property hc)
  | ⟨x :: y :: ys, ts⟩ =>
    let cs ← assign a.CE (x :: y :: ys)
    if union then
      return joined owlUnionOf head ts.val _
        (.union (ys := x :: y :: ys) ts.property (by simp) cs.property)
    else
      return joined owlIntersectionOf head ts.val _
        (.intersection (ys := x :: y :: ys) ts.property (by simp) cs.property)

private def enumeration (a : Assignments) (xs : List Triple) (b : BNodeId) :
    Option (ClassMatch a b) := do
  let h ← first xs (.bnode b) owlOneOf
  match ← iris xs h with
  | ⟨[], ts⟩ => return joined owlOneOf h ts.val _ (.oneOfNil ts.property)
  | ⟨i :: is, ts⟩ =>
    return joined owlOneOf h ts.val _ (.oneOf (is := i :: is) ts.property (by simp))

private def complement (a : Assignments) (xs : List Triple) (b : BNodeId) :
    Option (ClassMatch a b) := do
  let y ← subject xs (.bnode b) owlComplementOf
  match h : a.CE y with
  | none => none
  | some c =>
    return ⟨.complement c,
      [typeTriple (.bnode b) owlClass, ⟨.bnode b, owlComplementOf, y.toTerm⟩], by
        rw [ofList_cons, ofList_one]
        exact .complement h⟩

def classExpr (a : Assignments) (xs : List Triple) (b : BNodeId) : Option (ClassMatch a b) :=
  complement a xs b <|> booleanClass a xs b false <|> booleanClass a xs b true <|>
    enumeration a xs b

end L4Factoidal.OWL.Mapping.Match
