/-
Controls for Table 3. Keep the graph consumed by a match separate
from the ordered sequence and the graph presented to the reader.
-/
import L4Factoidal.OWL.MappingSequenceCheck

namespace L4Factoidal.OWL.Mapping.Match.SequenceTests
open L4Factoidal.RDF

private def stop : Term := .iri rdfNil
private def a : Term := .bnode "a"
private def b : Term := .bnode "b"
private def item := Literal.string "item"

private def cell (x : BNodeId) (y next : Term) : List Triple :=
  [⟨.bnode x, rdfFirst, y⟩, ⟨.bnode x, rdfRest, next⟩]

private def path := cell "a" (.iri owlThing) b ++ cell "b" (.iri owlNothing) (.bnode "c") ++
  cell "c" (.iri owlThing) stop
private def input := ⟨.bnode "b", rdfType, .iri rdfList⟩ :: (path.reverse ++ path)

-- Duplicate edges are immaterial. Repeated members survive and
-- an extra rdf:type statement stays outside the footprint.
#guard (sequence input stop).map (fun r => (r.1, r.2.val)) = some ([], [])
#guard (iris input a).map (fun r => (r.1, r.2.val)) = some ([owlThing, owlNothing, owlThing], path)
#guard (subjects input b).map (·.1) = some [.iri owlNothing, .iri owlThing]
#guard (literals input a).isNone

theorem repeatedPresentation (xs : List Triple) (h : Term) :
    sequence (xs.reverse ++ xs) h = sequence xs h := by
  apply sequence_congr
  exact GraphDen.ext fun _ => by simp

theorem consumed : Sequence a [.iri owlThing, .iri owlNothing, .iri owlThing] (.ofList path) := by
  have ok : (sequence input a).map (fun r => (r.1, r.2.val)) =
      some ([.iri owlThing, .iri owlNothing, .iri owlThing], path) := by decide +kernel
  obtain ⟨r, _, e⟩ := Option.map_eq_some_iff.mp ok
  rw [← (Prod.mk.inj e).1, ← (Prod.mk.inj e).2]
  exact r.2.property

private def mixed := cell "a" (.iri owlThing) b ++ cell "b" (.bnode "x") stop
private def words := cell "a" (.literal item) b ++ cell "b" (.literal item) stop
private def quoted := cell "a" (.tripleTerm (.bnode "x") rdfType (.iri owlThing)) stop

#guard (subjects mixed a).map (fun r => (r.1, r.2.val)) = some ([.iri owlThing, .bnode "x"], mixed)
#guard (iris mixed a).isNone
#guard (literals words a).map (fun r => (r.1, r.2.val)) = some ([item, item], words)
#guard (subjects words a).isNone
#guard (iris words a).isNone
#guard (subjects quoted a).isNone
#guard (iris quoted a).isNone
#guard (literals quoted a).isNone

-- A dangling alternative rest also prevents a closed read.
#guard (sequence (⟨.bnode "a", rdfRest, .bnode "missing"⟩ :: path) a).isNone
#guard (sequence (⟨.bnode "b", rdfFirst, .iri owlThing⟩ :: path) a).isNone
#guard (sequence (cell "a" (.iri owlThing) a) a).isNone
#guard (sequence (cell "a" (.iri owlThing) b) a).isNone

private def number : Subject → Option Nat
  | .iri _ => some 1
  | .bnode "x" => some 2
  | _ => none

#guard (assign number []).map Subtype.val = some []
#guard (assign number [.bnode "x", .iri owlThing, .bnode "x"]).map Subtype.val = some [2, 1, 2]
#guard (assign number [.bnode "x", .bnode "z", .iri owlThing]).isNone

#print axioms repeatedPresentation
#print axioms consumed

end L4Factoidal.OWL.Mapping.Match.SequenceTests
