/-
Small controls over Table 3. No RDF parser, ontology classifier, or
test-case identifiers participate in these checks.
-/
import L4Factoidal.OWL.MappingListCheck

namespace L4Factoidal.OWL.Mapping.ListTests
open L4Factoidal.RDF ListCheck

private def stop : Term := .iri rdfNil
private def a : Term := .bnode "a"
private def b : Term := .bnode "b"
private def z : Term := .bnode "z"
private def item : Term := .literal (Literal.string "item")

private def cell (x : BNodeId) (y next : Term) : List Triple :=
  [⟨.bnode x, rdfFirst, y⟩, ⟨.bnode x, rdfRest, next⟩]

-- Nil takes no triples. A singleton uses exactly one cell. An IRI
-- other than rdf:nil cannot stand in for a blank list variable.
#guard check [] [stop, stop]
#guard read [] stop = some .empty
#guard read (cell "a" item stop) a = some ⟨["a"], [item]⟩
#guard !check [] [a]
#guard !check [] [.iri rdfList]
#guard !check [] [item]

-- The order is given by rest edges, not triple enumeration. The
-- repeated first value must survive the conversion to a sequence.
private def path := cell "a" item b ++ cell "b" (.iri rdfType) z ++ cell "z" item stop

#guard read path.reverse a = some ⟨["a", "b", "z"], [item, .iri rdfType, item]⟩
#guard check (path.reverse ++ path) [a, stop, a]
#guard check (⟨.bnode "b", rdfType, .iri rdfList⟩ :: path) [a]

theorem ordered : ListPattern (GraphDen.ofList path) a
    ⟨["a", "b", "z"], [item, .iri rdfType, item]⟩ :=
  (read_iff.mp (by decide +kernel : read path a = some
    ⟨["a", "b", "z"], [item, .iri rdfType, item]⟩)).1

-- Cycles, missing links, forks, and alternate first values.
#guard !check (cell "a" item a) [a]
#guard !check (cell "a" item b ++ cell "b" item z ++ cell "z" item b) [a]
#guard !check (cell "a" item b) [a]
#guard !check [⟨.bnode "a", rdfRest, stop⟩] [a]
#guard !check [⟨.bnode "a", rdfFirst, item⟩] [a]
#guard !check (cell "a" item b ++ cell "a" item stop ++ cell "b" item stop) [a]
#guard !check (cell "a" item stop ++ cell "a" (.iri rdfList) stop) [a]

-- A complete match exists here, but the extra rest edge cannot be
-- consumed by the same binding. Closure is checked separately.
private def dangling := cell "a" item stop ++ [⟨.bnode "a", rdfRest, z⟩]
example : ListPattern (GraphDen.ofList dangling) a ⟨["a"], [item]⟩ :=
  .cons (next := stop) (tail := .empty)
    (by rw [GraphDen.mem_ofList]; decide +kernel)
    (by rw [GraphDen.mem_ofList]; decide +kernel) .nil (by decide +kernel)
#guard !check dangling [a]

-- Shared suffix, explicit suffix root, and a crossing through a
-- member position. The common list terminator is always allowed.
private def shared := cell "a" item z ++ cell "b" item z ++ cell "z" item stop
#guard !check shared [a, b]
#guard !check path [a, b]
#guard !check (cell "a" b stop ++ cell "b" item stop) [a, b]
#guard !check (cell "a" b stop ++ cell "b" item stop) [b, a]
#guard check (cell "a" z stop ++ cell "b" z stop) [a, b]

-- A scoped check is silent about any lists outside this request.
#guard check shared [a]
#guard check (path ++ cell "unused" item (.bnode "unused")) [a]

#print axioms ordered
end L4Factoidal.OWL.Mapping.ListTests
