/-
Controls for the property-list model. A negative guard tests failure
of a candidate assignment. Only the positive consistency judgement
below asserts the existence of a joint interpretation.
-/
import L4Factoidal.OWL.RdfBased.PropertyListModel
import L4Factoidal.OWL.RdfBased.UniversalPaths

namespace L4Factoidal.OWL.RdfBased.PropertyListCheck.Tests
open L4Factoidal.RDF RL
open VocabularyTables (owlTopObjectProperty owlOntology)

-- The same two positions give a universal path, a key only for small
-- classes and a failure of disjointness. These consequences do not use
-- the sample interpretation or a syntactic list representation.
example {i : RDF.Interp} {q : i.idom}
    (typed : icext i q (i.iIri RDFS.rdfProperty)) (full : ∀ x y, i.iext q x y)
    (c : i.idom) :
    (∀ a b, PropertyPath i [q,q] a b) ∧
    (KeyCondition i c [q,q] ↔ ∀ a b, icext i a c → icext i b c → a = b) ∧
    ¬ RelationTables.DisjointProperties i [q,q] := by
  have rep : Repeats q [q,q] := by intro x; simp
  exact ⟨PropertyList.path (i := i) (rep.all.mpr full) (by simp),
    PropertyList.key_iff (i := i) (rep.all.mpr full) c,
    fun dj => List.cons_ne_nil _ _ (List.cons.inj
      ((PropertyList.disjoint_iff rep typed ⟨c,c,full _ _⟩).mp dj)).2⟩

private def p : WfIri := ⟨"urn:p",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩
private def r : WfIri := ⟨"urn:r",rfl⟩
private def a : WfIri := ⟨"urn:a",rfl⟩
private def b : WfIri := ⟨"urn:b",rfl⟩
private def c : WfIri := ⟨"urn:c",rfl⟩

private def chain (sup left right : WfIri) : List Triple :=
  [⟨.iri sup,owlPropertyChainAxiom,.bnode "h"⟩,
   ⟨.bnode "h",rdfFirst,.iri left⟩,⟨.bnode "h",rdfRest,.bnode "t"⟩,
   ⟨.bnode "t",rdfFirst,.iri right⟩,⟨.bnode "t",rdfRest,.iri rdfNil⟩]

private def edges : List Triple := [⟨.iri a,p,.iri b⟩,⟨.iri b,q,.iri c⟩]
private def vocabulary : List Triple :=
  [⟨.bnode "o",rdfType,.iri owlOntology⟩,⟨.iri p,rdfType,.iri owlObjectProperty⟩,
   ⟨.iri q,rdfType,.iri owlObjectProperty⟩,⟨.iri r,rdfType,.iri owlObjectProperty⟩]

-- A repeated property occupies two positions. The same assignment
-- must also satisfy asserted edges for each of its occurrences.
#guard check (chain p p p)
#guard check (chain r p q ++ edges)
#guard check (chain p p q ++ vocabulary ++ edges)
#guard check (chain r p q ++ vocabulary ++ edges)
#guard check ((chain r p q).reverse ++ edges ++ chain r p q)
#guard (plan (chain p p p)).blanks "h" == owlDatatypeProperty
#guard (plan (chain p p p)).blanks "t" == RDFS.rdfsContainerMembershipProperty
#guard (plan (chain p p p)).names p == owlTopObjectProperty
#guard check (chain r p q ++ [⟨.bnode "t",rdfType,.iri RDFS.rdfList⟩])
#guard check [⟨.iri p,owlPropertyChainAxiom,.bnode "s"⟩,
  ⟨.bnode "s",rdfFirst,.iri q⟩,⟨.bnode "s",rdfRest,.iri rdfNil⟩]

-- A list cell can be an ordinary IRI, shared across chains.
#guard check [⟨.iri p,owlPropertyChainAxiom,.iri a⟩,⟨.iri q,owlPropertyChainAxiom,.iri a⟩,
  ⟨.iri a,rdfFirst,.iri p⟩,⟨.iri a,rdfRest,.iri b⟩,⟨.iri b,rdfFirst,.iri q⟩,
  ⟨.iri b,rdfRest,.iri rdfNil⟩]

-- The ground check includes protected names, malformed cycles,
-- incompatibilities with the proposed aliases and every other triple.
#guard !check []
#guard !check edges
#guard !check [⟨.iri p,owlPropertyChainAxiom,.iri rdfNil⟩]
#guard !check (chain owlBottomObjectProperty p q)
#guard !check (chain p rdfNil q)
#guard !check (chain p p q ++ [⟨.iri p,owlDifferentFrom,.iri q⟩])
#guard !check (chain r p q ++ [⟨.bnode "h",rdfRest,.bnode "h"⟩])
#guard !check (chain r p q ++ [⟨.bnode "t",rdfRest,.bnode "h"⟩])
#guard !check (chain r p q ++ [⟨.bnode "t",rdfFirst,.iri owlBottomObjectProperty⟩])
#guard !check (chain r p q ++ [⟨.iri a,p,.literal (Literal.string "value")⟩])
#guard !check (chain r p q ++ [⟨.iri a,p,.tripleTerm (.iri b) p (.iri c)⟩])
#guard !check (chain r p ⟨"urn:bad name",rfl⟩)

/-- Consistency example.
Says: a chain and its two premise edges have a model under the given options.
Does not say: the three property names must denote different relations. -/
theorem with_edges {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (tag : String → Prop) (reading : Spec2004.Reading) (multiple : Bool) :
    Rdf2004.Consistent (JointDatatypes.rdf o AliasJoint.admitted tag reading) multiple
      (· = SharedRestrictionCheck.graph2004 (chain r p q ++ edges) (by decide +kernel)) :=
  consistent xml tag reading multiple _ (by decide +kernel)

#print axioms with_edges
end L4Factoidal.OWL.RdfBased.PropertyListCheck.Tests
