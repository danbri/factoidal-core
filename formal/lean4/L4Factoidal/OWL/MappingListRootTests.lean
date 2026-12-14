/-
Controls for automatic Table 3 root selection. These test list structure
independently of arity, expression grammar or declaration checking.
-/
import L4Factoidal.OWL.MappingListRoots

namespace L4Factoidal.OWL.Mapping.ListRootTests
open L4Factoidal.RDF ListCheck

private def a : Term := .bnode "a"
private def b : Term := .bnode "b"
private def z : Term := .bnode "z"
private def stop : Term := .iri rdfNil
private def item : Term := .iri ⟨"urn:test:member", rfl⟩
private def literal : Term := .literal (Literal.string "a")
private def ref (s : BNodeId) (p : WfIri) (h : Term) : Triple := ⟨.bnode s, p, h⟩
private def cell (x : BNodeId) (next : Term) : List Triple :=
  [ref x rdfFirst item, ref x rdfRest next]

private def selectors := [owlIntersectionOf, owlUnionOf, owlOneOf,
  owlWithRestrictions, owlOnProperties, owlMembers, owlDistinctMembers,
  owlDisjointUnionOf, owlPropertyChainAxiom, owlHasKey]

private def path := cell "a" b ++ cell "b" stop
private def key := ref "owner" owlHasKey a

-- A path with a repeated item supplies a complete pattern. Check both
-- detection of each predicate and rejection of a missing tail.
#guard selectors.all fun p =>
  heads [ref "owner" p a] == [a] &&
  checkGraph (ref "owner" p a :: path) &&
  !checkGraph [ref "owner" p a]
#guard checkGraph [⟨.iri owlClass, owlOneOf, stop⟩]
#guard !checkGraph [ref "owner" owlUnionOf item]
#guard !checkGraph [ref "owner" owlWithRestrictions literal]
#guard !checkGraph [ref "owner" owlMembers (.tripleTerm (.bnode "x") rdfFirst item)]
#guard checkGraph []
#guard checkGraph [ref "owner" rdfsLabel literal]

-- Repeating a triple is harmless. Different main triples sharing
-- a nonempty main node are distinct occurrences, even with a common
-- subject or predicate. No node is consumed by the empty list.
#guard checkGraph (key :: key :: (path.reverse ++ path))
#guard !checkGraph (key :: ref "other" owlHasKey a :: path)
#guard !checkGraph (key :: ref "owner" owlOneOf a :: path)
#guard !checkGraph (key :: ref "other" owlMembers b :: path)
#guard checkGraph [ref "owner" owlUnionOf stop, ref "other" owlIntersectionOf stop]
#guard checkGraph (key :: ref "reification" owlAnnotatedTarget a :: path)
#guard checkGraph (key :: ref "a" rdfType (.iri rdfList) :: path)

-- Separate heads may belong to distinct list occurrences of the same
-- predicate. Sharing a tail or a blank cell across bindings fails.
#guard checkGraph (key :: ref "owner" owlHasKey z :: path ++ cell "z" stop)
#guard !checkGraph (key :: ref "owner" owlHasKey z :: path ++ cell "z" b)
#guard !checkGraph (key :: ref "owner" owlMembers z :: path ++
  [ref "z" rdfFirst b, ref "z" rdfRest stop])
#guard !checkGraph (key :: cell "a" a)
#guard !checkGraph (key :: ref "b" rdfFirst literal :: path)
#guard !checkGraph (key :: ref "b" rdfRest a :: path)

-- Graph-wide exhaustion and scoped checking differ on unused slots.
#guard check (path ++ cell "z" stop) [a]
#guard !checkGraph (key :: path ++ cell "z" stop)
#guard !checkGraph [ref "z" rdfFirst item]
#guard !checkGraph [ref "z" rdfRest stop]
#guard !checkGraph [⟨.iri rdfNil, rdfRest, stop⟩]

theorem repeated_triples : GraphLists (GraphDen.ofList (key :: key :: path)) :=
  checkGraph_sound (by decide +kernel)

#print axioms repeated_triples
end L4Factoidal.OWL.Mapping.ListRootTests
