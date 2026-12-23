import L4Factoidal.OWL.RdfBased.ClassListConsistency

/-! Controls for one assignment of resources to seven collection cells.
A failed assignment makes no claim of inconsistency. -/
namespace L4Factoidal.OWL.RdfBased.ClassListCheck.Tests
open L4Factoidal.RDF RL
open VocabularyTables (owlDisjointUnionOf owlOntology)

private def a : WfIri := ⟨"urn:a",rfl⟩
private def b : WfIri := ⟨"urn:b",rfl⟩
private def x : WfIri := ⟨"urn:x",rfl⟩
private def y : WfIri := ⟨"urn:y",rfl⟩
private def first (s : String) (u : WfIri) : Triple := ⟨.bnode s,rdfFirst,.iri u⟩
private def next (s t : String) : Triple := ⟨.bnode s,rdfRest,.bnode t⟩
private def last (s : String) : Triple := ⟨.bnode s,rdfRest,.iri rdfNil⟩
private def pair : List Triple :=
  [⟨.iri a,owlIntersectionOf,.bnode "h"⟩,first "h" x,next "h" "t",first "t" y,last "t"]

-- Cells depend on distance to nil, even with a shared tail,
-- a second collection, or an embedded expression.
#guard check facts
#guard check pair
#guard check (pair.reverse ++ pair)
#guard (plan pair).blanks "h" == owlReflexiveProperty
#guard (plan pair).blanks "t" == owlIrreflexiveProperty
#guard (plan pair).names x == owlThing
#guard check (⟨.iri b,owlUnionOf,.bnode "t"⟩ :: pair)
#guard check (⟨.iri b,owlDisjointUnionOf,.bnode "t"⟩ :: pair)
#guard !check (⟨.iri b,owlDisjointUnionOf,.bnode "h"⟩ :: pair)
private def nested := [⟨.iri x,owlUnionOf,.iri b⟩,⟨.iri b,rdfFirst,.iri y⟩,
  ⟨.iri b,rdfRest,.bnode "t"⟩,⟨.iri b,rdfType,.iri RDFS.rdfList⟩] ++ pair
#guard check (⟨.iri a,rdfsSubClassOf,.iri x⟩ :: nested)
#guard !check (⟨.iri a,rdfsSubClassOf,.iri b⟩ :: nested)

-- Disjointness allows a class to be empty. The assignment must
-- also respect any other assertions made about that same class.
private def splitClasses :=
  [⟨.iri a,owlDisjointWith,.iri b⟩,⟨.iri b,rdfType,.iri owlClass⟩,
   ⟨.bnode "z",owlComplementOf,.iri a⟩,⟨.bnode "z",rdfType,.iri owlClass⟩] ++ pair
#guard check splitClasses
#guard check (splitClasses.reverse ++ splitClasses)
#guard (plan splitClasses).names b == owlNothing
#guard (plan splitClasses).blanks "z" == owlNothing
#guard !check (⟨.iri x,rdfType,.iri b⟩ :: splitClasses)
#guard !check (⟨.iri a,owlDisjointWith,.iri a⟩ :: pair)
#guard !check (⟨.iri owlThing,owlComplementOf,.iri a⟩ :: pair)

-- Separate blank list heads can both denote the same singleton.
-- The two expressions are disjoint when their classes are empty.
private def disjointSingletons : List Triple :=
  [⟨.bnode "o",rdfType,.iri owlOntology⟩,
   ⟨.bnode "a",rdfType,.iri owlClass⟩,⟨.bnode "b",rdfType,.iri owlClass⟩,
   ⟨.bnode "a",owlIntersectionOf,.bnode "i"⟩,first "i" a,last "i",
   ⟨.bnode "b",owlIntersectionOf,.bnode "j"⟩,first "j" b,last "j",
   ⟨.iri a,rdfType,.iri owlClass⟩,⟨.iri b,rdfType,.iri owlClass⟩,
   ⟨.bnode "a",owlDisjointWith,.bnode "b"⟩]
#guard check disjointSingletons
#guard check (disjointSingletons.reverse ++ disjointSingletons)
#guard (plan disjointSingletons).names a == owlNothing
#guard (plan disjointSingletons).blanks "a" == owlNothing
#guard (plan disjointSingletons).blanks "i" == owlTransitiveProperty
#guard (plan disjointSingletons).blanks "j" == owlTransitiveProperty
#guard !check (⟨.iri x,rdfType,.iri a⟩ :: disjointSingletons)
#guard !check (⟨.bnode "i",rdfFirst,.iri owlThing⟩ :: disjointSingletons)
#guard !check (⟨.iri a,owlDifferentFrom,.iri b⟩ :: disjointSingletons)
#guard check [⟨.iri owlNothing,owlUnionOf,.bnode "h"⟩,first "h" owlNothing,last "h"]
#guard !check [⟨.iri owlNothing,owlIntersectionOf,.iri rdfNil⟩,first "h" owlNothing]

private def six := [first "a" a,next "a" "b",first "b" b,next "b" "c",
  first "c" a,next "c" "d",first "d" b,next "d" "h"] ++ pair
#guard check six.reverse
#guard (plan six).blanks "a" == owlFunctionalProperty
#guard (plan six).blanks "b" == owlInverseFunctionalProperty
#guard (plan six).blanks "c" == owlSymmetricProperty
#guard (plan six).blanks "d" == owlAsymmetricProperty
#guard !check ([first "z" x,next "z" "a"] ++ six)

-- The missing rest of an isolated cell can be supplied by the model.
-- All asserted edges must hold under the same assignment.
#guard check [first "urn:a" a]
#guard check [first "urn:a" a,⟨.iri a,rdfType,.iri owlOntology⟩]
#guard !check [first "h" x,next "h" "h"]
#guard !check (next "t" "h" :: pair)
#guard !check (last "h" :: pair)
#guard !check (⟨.bnode "h",rdfFirst,.bnode "t"⟩ :: pair)

-- No rdf:first or an incompatible protected name, syntax or term.
#guard !check []
#guard !check [last "t"]
#guard !check [⟨.iri rdfNil,rdfFirst,.iri x⟩]
#guard !check [first "h" rdfNil]
#guard !check [first "h" ⟨"urn:with space",rfl⟩]
#guard !check [⟨.bnode "h",rdfFirst,.literal (Literal.string "value")⟩]
#guard !check [⟨.bnode "h",rdfFirst,.tripleTerm (.iri x) a (.iri y)⟩]

theorem same_graph (xs : List Triple) :
    plan (xs.reverse ++ xs) = plan xs ∧ check (xs.reverse ++ xs) = check xs :=
  ⟨plan_congr (fun _ => by simp),check_congr (fun _ => by simp)⟩

theorem assignment {i : RDF.Interp}
    (sound : GraphDen.HoldsAll i (AliasSearch.blanks i (plan pair)) (.ofList facts)) :
    GraphDen.HoldsAll (Rename.rename i (plan pair).change)
      (AliasSearch.blanks i (plan pair)) (.ofList pair) :=
  holds sound (by decide +kernel)

/-- A two-position intersection has a model for either tuple setting
and both RDF 2004 readings, with the same datatype assumptions. -/
theorem pair_consistent {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (tag : String → Prop) (r : Spec2004.Reading) (multiple : Bool) :
    Rdf2004.Consistent (JointDatatypes.rdf o AliasJoint.admitted tag r) multiple
      (· = SharedRestrictionCheck.graph2004 pair (by decide +kernel)) :=
  consistent xml tag r multiple _ (by decide +kernel)

/-- Consistency example.
Says: disjoint singleton intersections admit a model in either tuple mode.
Does not say: all disjoint classes must have empty extension. -/
theorem disjoint_consistent {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (tag : String → Prop) (r : Spec2004.Reading) (multiple : Bool) :
    Rdf2004.Consistent (JointDatatypes.rdf o AliasJoint.admitted tag r) multiple
      (· = SharedRestrictionCheck.graph2004 disjointSingletons (by decide +kernel)) :=
  consistent xml tag r multiple _ (by decide +kernel)

#print axioms disjoint_consistent
#print axioms pair_consistent
#print axioms same_graph
#print axioms assignment
end L4Factoidal.OWL.RdfBased.ClassListCheck.Tests
