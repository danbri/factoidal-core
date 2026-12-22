import L4Factoidal.OWL.EdgeClash

/-! Controls for existential restrictions supported by an asserted edge.
A successful check proves inconsistency. Failure leaves the case open. -/
namespace L4Factoidal.OWL.EdgeClash.Tests
open L4Factoidal.RDF Struct

private def u : WfIri := ⟨"urn:u",rfl⟩
private def v : WfIri := ⟨"urn:v",rfl⟩
private def p := ObjPropExpr.prop u
private def q := ObjPropExpr.prop v
private def r := ObjPropExpr.prop ⟨"urn:r",rfl⟩
private def invP := ObjPropExpr.inverse u
private def invQ := ObjPropExpr.inverse v
private def x := Individual.named ⟨"urn:x",rfl⟩
private def y := Individual.named ⟨"urn:y",rfl⟩
private def z := Individual.named ⟨"urn:z",rfl⟩
private def b := Individual.anon "b"
private def a := ClassExpr.cls ⟨"urn:A",rfl⟩
private def c := ClassExpr.cls ⟨"urn:C",rfl⟩
private def d := ClassExpr.cls ⟨"urn:D",rfl⟩
private def top := ClassExpr.cls DS.thing
private def ex := ClassExpr.someValuesFrom
private def edge := Axiom.objectPropertyAssertion []
private def sub := Axiom.subClassOf []
private def equiv := Axiom.equivalentClasses []
private def inv := Axiom.inverseObjectProperties []
private def has := Axiom.classAssertion []
private def deny (t : ClassExpr) := has (.complement t)
private def link := edge p x y
private def rule := equiv [a,ex q top]
private def base := [inv q p,link,rule,deny a y]
private def note := Annotation.mk [] u (.iri v)

-- The target of the given edge is the subject of its inverse.
#guard check base
#guard check (base.reverse ++ base)
#guard check [inv p q,link,rule,deny a y]
#guard check [inv p q,link,sub (ex q top) a,deny a y]
#guard check [inv p q,link,.equivalentClasses [note] [ex q top,d,a],deny a y]
#guard !check [link,rule,deny a y]
#guard !check [inv q r,link,rule,deny a y]
#guard !check [inv q p,edge p y x,rule,deny a y]
#guard !check [inv q p,link,rule,deny a x]
#guard !check [inv q p,link,sub a (ex q top),deny a y]
#guard !check [inv q p,link,rule,deny c y]
#guard !check [inv q p,rule,deny a y]

-- ObjectInverseOf changes orientation even without an inverse axiom.
-- Two changes of orientation cancel. Self edges require no inequality.
#guard check [link,deny (ex p top) x]
#guard check [link,deny (ex invP top) y]
#guard check [edge invP y x,sub (ex p top) a,deny a x]
#guard check [edge p x x,deny (ex invP top) x]
#guard check [inv p q,link,deny (ex invQ top) x]
#guard check [inv invP q,link,rule,deny a x]
#guard !check [link,deny (ex invP top) x]
#guard !check [inv p q,link,deny (ex invQ top) y]
#guard !check [inv invP q,link,rule,deny a y]

-- The qualifying assertion belongs to the same target under the same
-- anonymous assignment. Its class is compared by structural identity.
private def onC := sub (ex p c) a
#guard check [link,has c y,onC,deny a x]
#guard check [edge p b y,has c y,onC,deny a b]
#guard check [edge p x b,has c b,onC,deny a x]
#guard check [link,inv q p,has c x,equiv [a,ex q c],deny a y]
#guard check [link,has (.intersection [d,c,c]) y,sub (ex p (.intersection [c,d])) a,deny a x]
#guard !check [link,onC,deny a x]
#guard !check [link,has c x,onC,deny a x]
#guard !check [link,has c z,onC,deny a x]
#guard !check [link,has d y,onC,deny a x]
#guard !check [edge p x b,has c (.anon "other"),onC,deny a x]
#guard !check [edge p x (.anon "urn:y"),has c y,onC,deny a x]
#guard !check [link,has c y,onC,deny a z]

end L4Factoidal.OWL.EdgeClash.Tests
