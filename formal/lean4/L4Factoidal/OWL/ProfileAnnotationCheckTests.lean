/-
Executable controls for the per-source OWL 2 profile annotation checks.
The triples give the EL, QL and RL results in that order.
-/
import L4Factoidal.OWL.ProfileAnnotationCheck

namespace L4Factoidal.OWL.Profiles.AnnotationCheckTests
open L4Factoidal.RDF Struct

private def verdict (o : Ontology) := (elAnnotations o, qlAnnotations o, rlAnnotations o)
private def prop : WfIri := ⟨"urn:note", rfl⟩
private def name : WfIri := ⟨"urn:subject", rfl⟩
private def ordinary := AnnValue.iri name
private def flag := AnnValue.lit ⟨⟨"true", xsdBoolean, none, none⟩, rfl⟩
private def ratio := AnnValue.lit ⟨⟨"1/3", ⟨nsOwl ++ "rational", rfl⟩, none, none⟩, rfl⟩
private def tagged := AnnValue.lit ⟨⟨"name", rdfLangString, some "en", none⟩, rfl⟩
private def directed := AnnValue.lit ⟨⟨"name", rdfDirLangString, some "en", some .ltr⟩, rfl⟩
private def ann (v : AnnValue) := Annotation.mk [] prop v
private def onAxiom (a : Axiom) : Ontology := { axioms := [a] }
private def assertion (s : Individual) (v : AnnValue) :=
  onAxiom (.annotationAssertion [] prop s v)
private def nest : Nat → Annotation → Annotation
  | 0, a => a
  | n+1, a => .mk [ann ordinary, nest n a] prop ordinary

#guard verdict {} == (true,true,true)
#guard verdict { annotations := [ann flag] } == (false,false,true)
#guard verdict { annotations := [ann ratio] } == (true,true,false)
#guard verdict { annotations := [ann tagged] } == (true,true,true)
#guard verdict { annotations := [ann directed] } == (false,false,false)
#guard verdict { annotations := [ann (.anon "a")] } == (false,false,true)
#guard verdict { annotations := [nest 40 (ann ratio)] } == (true,true,false)
#guard verdict { annotations := [nest 40 (ann (.anon "a"))] } == (false,false,true)

-- AnnotationAssertion has a subject and value as well as its outer
-- annotations. An IRI alone does not impose a datatype condition.
#guard verdict (assertion (.named name) flag) == (false,false,true)
#guard verdict (assertion (.named name) ratio) == (true,true,false)
#guard verdict (assertion (.named name) (.anon "a")) == (false,false,true)
#guard verdict (assertion (.anon "a") ordinary) == (false,false,true)
#guard verdict (assertion (.named xsdBoolean) (.iri xsdBoolean)) == (true,true,true)
#guard verdict (assertion (.named name) directed) == (false,false,false)
#guard verdict (onAxiom (.annotationAssertion [ann ratio] prop (.named name) flag)) ==
  (false,false,false)
#guard verdict (onAxiom (.annotationPropertyRange [ann tagged] prop xsdBoolean)) ==
  (true,true,true)

-- Any axiom may carry its own recursively annotated values.
#guard verdict (onAxiom (.declaration [nest 4 (ann flag)] .cls name)) == (false,false,true)
#guard verdict (onAxiom (.subClassOf [nest 5 (ann ratio)] (.cls name) (.cls name))) ==
  (true,true,false)
#guard verdict (onAxiom (.classAssertion [ann ordinary, ann directed] (.cls name) (.named name))) ==
  (false,false,false)
#guard verdict { annotations := [ann ordinary, ann flag, ann flag]
                 axioms := [.declaration [ann ratio] .cls name] } == (false,false,false)

-- Two presentations with identical structural contents always agree.
theorem congr {x y : Ontology}
    (same : Structural.ontologyId x.written = Structural.ontologyId y.written) :
    (elAnnotations x, qlAnnotations x, rlAnnotations x) =
      (elAnnotations y, qlAnnotations y, rlAnnotations y) := by
  have dt (dts : List String) :
      Annotations (· ∈ dts) x.written ↔ Annotations (· ∈ dts) y.written :=
    AnnotationRules.congr _ _ same
  have named : NamedAnnotations x.written ↔ NamedAnnotations y.written :=
    AnnotationRules.congr _ _ same
  have el : elAnnotations x = elAnnotations y := by
    apply Bool.eq_iff_iff.mpr
    rw [elAnnotations_iff, elAnnotations_iff, EL.Annotations, EL.Annotations, dt, named]
  have rl : rlAnnotations x = rlAnnotations y := by
    apply Bool.eq_iff_iff.mpr
    rw [rlAnnotations_iff, rlAnnotations_iff, RL.Annotations, RL.Annotations, dt]
  have ql : qlAnnotations x = qlAnnotations y := el
  rw [el, ql, rl]

#print axioms congr

end L4Factoidal.OWL.Profiles.AnnotationCheckTests
