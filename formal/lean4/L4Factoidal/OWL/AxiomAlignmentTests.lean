import L4Factoidal.OWL.AxiomAlignment

/-! Controls for comparisons of OWL 2 axiom sets under Direct Semantics. -/
namespace L4Factoidal.OWL.AxiomAlignment.Tests
open L4Factoidal.RDF Struct

private def u : WfIri := ⟨"urn:u",rfl⟩
private def v : WfIri := ⟨"urn:v",rfl⟩
private def p := ObjPropExpr.prop u
private def q := ObjPropExpr.prop v
private def a := ClassExpr.cls u
private def b := ClassExpr.cls v
private def sub := Axiom.subClassOf [] a b
private def tag := Annotation.mk [] u (.iri v)
private def decl := Axiom.declaration [] .cls u
private def claim := Axiom.annotationAssertion [] u (.named u) (.iri v)
private def annotated := Axiom.subClassOf [tag,tag] a b

-- The comparison does not claim identity of the two documents.
#guard check {iri := some u, axioms := [decl,sub,sub]}
    {iri := some v, annotations := [tag], axioms := [sub,decl]} == .sameAxioms
#guard check {axioms := [.equivalentClasses [] [a,b]]}
    {axioms := [.equivalentClasses [] [b,a,a]]} == .sameAxioms
#guard check {axioms := [annotated]}
    {axioms := [.subClassOf [tag] a b]} == .sameAxioms

-- These pairs agree only after applying the DS projection.
#guard check {axioms := [sub]} {axioms := [decl,claim,annotated]} == .sameLogical
#guard check {axioms := [sub,annotated]} {axioms := [sub]} == .sameLogical
#guard check {axioms := [decl,claim]} {} == .sameLogical
#guard check {} {axioms := [claim]} == .sameLogical
#guard check {axioms := [annotated]} {axioms := [sub]} == .sameLogical

-- Consequence in just one direction does not suffice.
#guard check {axioms := [decl,claim]} {axioms := [annotated]} == .unproved
#guard check {axioms := [sub]} {axioms := [.subClassOf [] b a]} == .unproved
#guard check {axioms := [.subObjectPropertyOf [] (.chain [p,q]) p]}
    {axioms := [.subObjectPropertyOf [] (.chain [q,p]) p]} == .unproved
#guard check {axioms := [.objectPropertyAssertion [] p (.named u) (.named v)]}
    {axioms := [.negativeObjectPropertyAssertion [] p (.named u) (.named v)]} == .unproved
#guard check {axioms := [.classAssertion [] a (.named u)]}
    {axioms := [.classAssertion [] a (.anon "urn:u")]} == .unproved

-- Even alpha-equivalent documents need a separate renaming proof.
#guard check {axioms := [.classAssertion [] a (.anon "x")]}
    {axioms := [.classAssertion [] a (.anon "y")]} == .unproved
#guard check {imports := [u]} {} == .unresolvedImports
#guard check {} {imports := [v]} == .unresolvedImports
#guard check {imports := [u]} {imports := [u]} == .unresolvedImports
#guard !(Result.unproved.accepts || Result.unresolvedImports.accepts)
#guard Result.sameLogical.accepts && Result.sameAxioms.accepts

end L4Factoidal.OWL.AxiomAlignment.Tests
