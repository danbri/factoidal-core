/-
Tests of the interpretation with collection edges but no nonempty
sequence. OWL 2 RDF-Based Semantics (2012), §5, conventions on
sequences, and RDF Semantics (2004), §3.3.3.
-/
import L4Factoidal.OWL.RdfBased.OpenListModel

namespace L4Factoidal.OWL.RdfBased.OpenListCheck.Tests
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck

private def first : Triple := ⟨.iri rdfNil,rdfFirst,.bnode "x"⟩
private def rest : Triple := ⟨.iri rdfNil,rdfRest,.bnode "x"⟩
private def cycle : List Triple :=
  [⟨.bnode "h",rdfType,.iri RDFS.rdfList⟩,⟨.bnode "h",rdfFirst,.iri owlThing⟩,
   ⟨.bnode "h",rdfRest,.bnode "h"⟩]
private def functional (q : WfIri) : List Triple :=
  [⟨.iri q,rdfType,.iri owlFunctionalProperty⟩]

#guard collection [first]
#guard collection [rest]
#guard collection [first,rest]
#guard collection cycle
#guard collection (cycle.reverse ++ cycle)
#guard !collection []
#guard !collection [⟨.iri rdfNil,rdfRest,.iri rdfNil⟩]
#guard !collection [first,⟨.bnode "x",rdfRest,.iri rdfNil⟩]
#guard !collection [⟨.iri rdfNil,rdfFirst,.literal (Literal.string "x")⟩]
#guard !collection [⟨.iri rdfNil,rdfFirst,.iri owlNothing⟩]
#guard !collection [⟨.iri rdfNil,rdfRest,.iri ⟨"urn:not valid",rfl⟩⟩]
#guard OpenListCounter.check (functional rdfFirst)
#guard OpenListCounter.check (functional rdfRest)
#guard !OpenListCounter.check (functional owlSameAs)
#guard !OpenListCounter.check [⟨.bnode "q",rdfType,.iri owlFunctionalProperty⟩]

variable {o : JointDatatypes.Options} (pair : Model.Expanded.XmlPair o) (r : Reading)
    (multiple : Bool) (tag : String → Prop)
local notation "D" => JointDatatypes.rdf o AliasJoint.admitted tag r

include pair in
theorem both_edges :
    Rdf2004.Consistent D multiple (· = graph2004 [first,rest] (by decide +kernel)) :=
  consistent pair tag r multiple _ (by decide +kernel)

include pair in
theorem cyclic :
    Rdf2004.Consistent D multiple (· = graph2004 cycle (by decide +kernel)) :=
  consistent pair tag r multiple _ (by decide +kernel)

include pair in
theorem first_not_forced :
    ¬ Rdf2004.Entails D multiple (· = graph2004 [] (by decide +kernel))
      (· = graph2004 (functional rdfFirst) (by decide +kernel)) :=
  nonentailment pair tag r multiple _ _ (by decide +kernel) (by decide +kernel)

include pair in
theorem rest_not_forced :
    ¬ Rdf2004.Entails D multiple (· = graph2004 [] (by decide +kernel))
      (· = graph2004 (functional rdfRest) (by decide +kernel)) :=
  nonentailment pair tag r multiple _ _ (by decide +kernel) (by decide +kernel)

#print axioms both_edges
#print axioms cyclic
#print axioms first_not_forced
#print axioms rest_not_forced
end L4Factoidal.OWL.RdfBased.OpenListCheck.Tests
