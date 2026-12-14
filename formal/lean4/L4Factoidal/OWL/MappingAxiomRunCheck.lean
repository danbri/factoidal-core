/-
Finite client of OWL 2 Mapping to RDF Graphs §3.2.5. An axiom
step consumes its main triple, side graph and annotation frame
together. The next step sees only the set difference.
-/
import L4Factoidal.OWL.MappingAnnotationChoice
import L4Factoidal.OWL.MappingAxiomCheck
import L4Factoidal.OWL.MappingBinaryCheck
import L4Factoidal.OWL.MappingLegacyCheck
import L4Factoidal.OWL.MappingLegacyRunCheck

namespace L4Factoidal.OWL.Mapping.Match
open L4Factoidal.RDF Struct Struct.Structural

private structure Body (a : Assignments) (t : Triple) where
  ax : Axiom
  side : List Triple
  rule : Axioms.Table16 a ⟨t,ax⟩ (.ofList side)

private def bodyAt (a : Assignments) (xs : List Triple) (t : Triple) :
    Option (Body a t) := do
  match compound a xs t with
  | some ⟨b,ts⟩ => return ⟨b,ts.val,.inr ts.property⟩
  | none =>
    let b ← Axioms.checkedBinary a t
    return ⟨b.val,[],.inl ⟨b.property, GraphDen.ext fun _ => by simp⟩⟩

private structure Step (a : Assignments) (s : ANN.Rows) (xs : List Triple) where
  m : Axioms.Pattern
  ax : Axiom
  next : Axioms.Next a s.den.ann (.ofList xs) m
  result : axiomId ax = m.result s.den.ann
  remaining : Remainder xs m.triples

private def axiomAt (a : Assignments) (s : ANN.Rows) (xs : List Triple) (t : Triple) :
    Option (Step a s xs) := do
  let body ← bodyAt a xs t
  let m : Axioms.Pattern := ⟨⟨t,body.ax⟩,.ofList body.side,none⟩
  let c ← choose s xs m
  let n : Axioms.Pattern := {m with source := c.source}
  let r ← take xs (t :: (body.side ++ c.extra))
  have eq : GraphDen.ofList (t :: (body.side ++ c.extra)) = n.triples := by
    rw [ofList_cons, GraphDen.ofList_append, c.eq]
    rfl
  let rem : Remainder xs n.triples := ⟨r.rest, eq ▸ r.present, by rw [← eq]; exact r.residual,
    r.smaller⟩
  have next : Axioms.Next a s.den.ann (.ofList xs) n :=
    ⟨⟨body.rule,c.via,rem.present⟩, c.priority.imp_right fun ok => quiet_sound ok a⟩
  return ⟨n,decorate (Axioms.picked s c.source) body.ax,next,by
    rw [axiomId_decorate,Axioms.picked_eq]
    rfl,rem⟩

structure Extraction (a : Assignments) (s : ANN.Rows) (xs : List Triple) where
  ordinary : List Axiom
  legacy : List Axiom
  rest : List Triple
  run : Axioms.Run a s.den.ann (.ofList xs) (images axiomId ordinary) (.ofList rest)
  last : Axioms.LegacyRun a (.ofList rest) (images axiomId legacy)

/-- Stop ordinary parsing only under a proof of exhaustion. A leftover
that cannot be consumed by the compatibility rules blocks success. -/
def extract (a : Assignments) (s : ANN.Rows) (xs : List Triple) :
    Option (Extraction a s xs) := do
  if done : legacyOnly a xs then
    let last ← runLegacy a xs
    return ⟨[], last.val, xs, by rw [images_nil]; exact .done (legacyOnly_sound done),last.property⟩
  else
    let some step := xs.findSome? (axiomAt a s xs) | none
    let tail ← extract a s step.remaining.rest
    return ⟨step.ax :: tail.ordinary,tail.legacy,tail.rest,by
      rw [images_cons,step.result]
      apply Axioms.Run.step step.next
      rw [step.remaining.residual]
      exact tail.run,tail.last⟩
termination_by xs.length
decreasing_by exact step.remaining.smaller

#print axioms extract

end L4Factoidal.OWL.Mapping.Match
