/-
Table 5.7 controls. Syntactic list well-formedness, branching,
shared cells and datatype membership are independent checks.
-/
import L4Factoidal.OWL.RdfBased.JointRestrictionCheck

namespace L4Factoidal.OWL.RdfBased.JointRestrictionCheck.Tests
open L4Factoidal.RDF Spec2004 RL VocabularyTables

private def base : Triple := ⟨.bnode "r",owlOnDatatype,.iri xsdString⟩
private def decl : Triple := ⟨.bnode "r",owlWithRestrictions,.bnode "a"⟩
private def item : Triple := ⟨.bnode "a",rdfFirst,.literal (Literal.string "x")⟩
private def rest : Triple := ⟨.bnode "a",rdfRest,.iri rdfNil⟩
private def cycle : Triple := ⟨.bnode "a",rdfRest,.bnode "a"⟩
private def chain : List Triple :=
  [base,decl,item,⟨.bnode "a",rdfRest,.bnode "b"⟩,
   ⟨.bnode "b",rdfFirst,.bnode "bound"⟩,⟨.bnode "b",rdfRest,.iri rdfNil⟩]

#guard check [base,decl,item,rest]
#guard check [base,decl,item,cycle,rest]
#guard check chain
#guard check (chain.reverse ++ chain)
#guard !check [base,decl,item,cycle]
#guard !check [base,decl,rest]
#guard !check [base,{decl with o := .iri rdfNil},item,rest]
#guard !check [base,{decl with s := .bnode "another"},item,rest]
#guard !check [{base with o := .iri ⟨"urn:other",rfl⟩},decl,item,rest]
#guard !check [base,decl,item,rest,⟨.bnode "b",⟨"urn:bad space",rfl⟩,.bnode "c"⟩]

theorem clash (o : JointDatatypes.Options) (iri : WfIri → Prop) (tag : String → Prop)
    (r : Reading) (multiple : Bool) {g : Graph2004} {pg : g.Projectable}
    (eq : g.project pg = .ofList chain) :
    ¬ Rdf2004.Consistent (JointDatatypes.rdf o iri tag r) multiple (· = g) :=
  (sound o iri tag r multiple (xs := chain) (by decide +kernel)).2 _ _ eq

#print axioms clash
end L4Factoidal.OWL.RdfBased.JointRestrictionCheck.Tests
