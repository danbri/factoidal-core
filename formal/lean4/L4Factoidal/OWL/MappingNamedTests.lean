/-
A graph-to-ontology proof and finite controls on the certified fragment.
Duplicate triples and order of triples are presentation details.
-/
import L4Factoidal.OWL.MappingNamedCheck

namespace L4Factoidal.OWL.Mapping.NamedCheck.Tests
open L4Factoidal.RDF Struct Struct.Structural

private def i : WfIri := ⟨"urn:map:ontology",rfl⟩
private def c : WfIri := ⟨"urn:map:class",rfl⟩
private def x : WfIri := ⟨"urn:map:individual",rfl⟩
private def p : WfIri := ⟨"urn:map:p",rfl⟩
private def header := typeTriple (.iri i) owlOntology
private def decl := typeTriple (.iri c) owlClass
private def fact := typeTriple (.iri x) c
private def edge : Triple := ⟨.iri x, p, .iri i⟩
private def ann : Triple := ⟨.iri i,rdfsLabel,.iri x⟩
private def deep : List Triple :=
  [header, ann, ⟨.bnode "w",rdfsComment,.iri i⟩] ++ frameList owlAnnotation "w" ann
private def annotated : List Triple :=
  [header, decl, fact, ⟨.bnode "w",rdfsComment,.iri i⟩] ++ frameList owlAxiom "w" fact

private def counts (xs : List Triple) : Option (Nat × Nat) :=
  (read xs).map fun o => (o.annotations.length, o.axioms.length)

#guard counts [header] == some (0,0)
#guard counts [header, header, fact, decl, fact, decl] == some (0,2)
#guard counts [decl, header, fact] == some (0,2)
#guard counts [header, ann, ann] == some (1,1)
#guard counts [header, typeTriple (.iri p) owlObjectProperty, edge] == some (0,2)
#guard counts [header, typeTriple (.iri p) owlAnnotationProperty, edge] == some (0,2)
#guard counts deep == some (1,1)
#guard counts (deep.reverse ++ deep) == some (1,1)
#guard match read deep with
  | some {annotations := [.mk [.mk [] a _] b _], axioms := [.annotationAssertion [_] _ _ _], ..} =>
    a == rdfsComment && b == rdfsLabel
  | _ => false

-- Each failure is outside the certified fragment or has invalid input.
-- The general reader can still have a result, e.g. the reified class assertion.
#guard (read []).isNone
#guard (read [decl,fact]).isNone
#guard (read [header,fact]).isNone
#guard (read [header,edge]).isNone
#guard (read [header,decl,typeTriple (.iri c) rdfsDatatype]).isNone
#guard (read [header,⟨.iri i,owlImports,.iri c⟩]).isNone
#guard (read [header,⟨.bnode "u",owlSameAs,.iri c⟩]).isNone
#guard (read [header,⟨.iri i,rdfsLabel,.tripleTerm (.iri i) p (.iri c)⟩]).isNone
#guard (read annotated).isNone

/-- No assumption about an evaluator or an external oracle. The
two presentations denote the same graph and have a common output.
This proves existence, without claiming uniqueness of all parses. -/
theorem class_membership (f : WfIri → Option GraphDen) :
    ∃ o, Maps f (.ofList [header,decl,fact]) (ofDeclarations []) o ∧
      Maps f (.ofList [fact,decl,fact,header]) (ofDeclarations []) o ∧
      o.axioms (axiomId (.classAssertion [] (.cls c) (.named x))) := by
  let doc : Ontology := { iri := some i, axioms := [.declaration [] .cls c,
      .classAssertion [] (.cls c) (.named x)] }
  have equal : GraphDen.ofList [fact,decl,fact,header] = .ofList [header,decl,fact] := by
    apply GraphDen.ext
    intro t
    simp only [GraphDen.mem_ofList,List.mem_cons,List.not_mem_nil]
    grind
  rw [equal]
  have derived := read_sound (g := [header,decl,fact]) (o := doc) (by rfl) f
  exact ⟨_,derived,derived,_,by simp [doc],rfl⟩

#print axioms class_membership
end L4Factoidal.OWL.Mapping.NamedCheck.Tests
