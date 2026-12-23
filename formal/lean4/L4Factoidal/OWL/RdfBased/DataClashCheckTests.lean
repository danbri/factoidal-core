/-
Controls for Tables 5.9 and 5.15 on set presentations. Failure of the
checker makes no assertion of consistency or of value inequality.
-/
import L4Factoidal.OWL.RdfBased.DataClashCheck

namespace L4Factoidal.OWL.RdfBased.DataClashCheck.Tests
open L4Factoidal.RDF Spec2004 RL

private def x : Subject := .iri ⟨"urn:x",rfl⟩
private def y : Subject := .bnode "y"
private def z : Subject := .bnode "z"
private def p : WfIri := ⟨"urn:p",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩
private def text (s : String) := Term.literal (Literal.string s)
private def five : Term := .literal ⟨⟨"5",xsdInteger,none,none⟩,rfl⟩
private def source : Triple := ⟨z,owlSourceIndividual,x.toTerm⟩
private def property : Triple := ⟨z,owlAssertionProperty,.iri p⟩
private def target (t : Term) : Triple := ⟨z,owlTargetValue,t⟩
private def edge (t : Term) : Triple := ⟨x,p,t⟩
private def negative (t : Term) := [source,property,target t,edge t]

-- All three edges identify a common witness, with no rdf:type premise.
#guard check (negative (text "data"))
#guard check (negative five)
#guard check ((negative five).reverse ++ negative five)
#guard check [source,property,⟨z,owlTargetIndividual,y.toTerm⟩,edge y.toTerm,⟨x,q,text "other"⟩]
#guard !check [source,property,target five]
#guard !check [source,property,edge five]
#guard !check [source,target five,edge five]
#guard !check [property,target five,edge five]
#guard !check [source,{property with s := y},target five,edge five]
#guard !check [source,property,target five,edge (text "5")]
#guard !check [source,property,target five,⟨x,q,five⟩]
#guard !check [source,property,target five,⟨y,p,five⟩]
#guard !check (negative (text "\x00"))

private def apart : Triple := ⟨.iri p,owlPropertyDisjointWith,.iri q⟩
private def shared : List Triple := [apart,edge (text "a"),⟨x,q,text "a"⟩]

-- Both coordinates must match. The declaration direction is immaterial.
#guard check shared
#guard check (shared.reverse ++ shared)
#guard check [⟨.iri q,owlPropertyDisjointWith,.iri p⟩,edge five,⟨x,q,five⟩]
#guard check [⟨.iri p,owlPropertyDisjointWith,.iri p⟩,edge five]
#guard !check [apart,edge five,⟨y,q,five⟩]
#guard !check [apart,edge five,⟨x,q,text "5"⟩]
#guard !check [apart,edge five,edge five]
#guard !check [edge five,⟨x,q,five⟩]

-- The shared representation can identify a bare and an explicitly
-- typed string. An unrelated unprojectable triple precludes a certificate.
#guard !AliasProjection.supported shared
#guard !check (⟨y,p,.tripleTerm x p five⟩ :: shared)
#guard !check (⟨y,⟨"urn:bad space",rfl⟩,five⟩ :: shared)

theorem strings (o : JointDatatypes.Options) (iri : WfIri → Prop)
    (tag : String → Prop) (r : Reading) (multiple : Bool)
    {g : Graph2004} {pg : g.Projectable} (eq : g.project pg = .ofList shared) :
    ¬ Rdf2004.Consistent (JointDatatypes.rdf o iri tag r) multiple (· = g) :=
  (sound o iri tag r multiple (xs := shared) (by decide +kernel)).2 _ _ eq

theorem integer (o : JointDatatypes.Options) (iri : WfIri → Prop)
    (tag : String → Prop) (r : Reading) (multiple : Bool)
    {g : Graph2004} {pg : g.Projectable} (eq : g.project pg = .ofList (negative five)) :
    ¬ Rdf2004.Consistent (JointDatatypes.rdf o iri tag r) multiple (· = g) :=
  (sound o iri tag r multiple (xs := negative five) (by decide +kernel)).2 _ _ eq

private def func : Triple := ⟨.iri p,rdfType,.iri owlFunctionalProperty⟩
private def multi := [edge (text "Peter"),edge (text "Kichwa-Tembo")]
private def both := func :: multi

#guard functional both
#guard functional (both.reverse ++ both)
#guard !functional multi
#guard !functional [func,edge (text "Peter"),edge (text "Peter")]
#guard !functional [func,edge (text "Peter"),⟨y,p,text "Kichwa-Tembo"⟩]
#guard !functional [func,edge (text "Peter"),⟨x,q,text "Kichwa-Tembo"⟩]
#guard !functional [func,edge (text "Peter"),edge (text "\x00")]
#guard !functional [func,edge five,edge (.literal ⟨⟨"05",xsdInteger,none,none⟩,rfl⟩)]
#guard !functional (⟨.iri p,rdfType,.iri owlInverseFunctionalProperty⟩ :: multi)

theorem functional_strings (o : JointDatatypes.Options) (iri : WfIri → Prop)
    (tag : String → Prop) (r : Reading) (multiple : Bool)
    {g : Graph2004} {pg : g.Projectable} (eq : g.project pg = .ofList both) :
    ¬ Rdf2004.Consistent (JointDatatypes.rdf o iri tag r) multiple (· = g) :=
  (functional_sound o iri tag r multiple (xs := both) (by decide +kernel)).2 _ _ eq

#print axioms functional_strings
#print axioms strings
#print axioms integer
end L4Factoidal.OWL.RdfBased.DataClashCheck.Tests
