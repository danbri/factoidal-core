import L4Factoidal.OWL.InverseTransferClash

/-! Controls for dependencies on inverse axioms, transitivity and
uniqueness. A false result means only that the search did not refute
the ontology. The data controls use two classes defined by incompatible
bounds, with no appeal to the spelling of either class. -/
namespace L4Factoidal.OWL.InverseTransferClash.Tests
open L4Factoidal.RDF Struct

private def u := ClassExpr.cls ⟨"urn:U",rfl⟩
private def a := ClassExpr.cls ⟨"urn:A",rfl⟩
private def b := ClassExpr.cls ⟨"urn:B",rfl⟩
private def c := ClassExpr.cls ⟨"urn:C",rfl⟩
private def d := ClassExpr.cls ⟨"urn:D",rfl⟩
private def aux := ClassExpr.cls ⟨"urn:Aux",rfl⟩
private def e := ClassExpr.cls ⟨"urn:E",rfl⟩
private def g := ClassExpr.cls ⟨"urn:G",rfl⟩
private def h := ClassExpr.cls ⟨"urn:H",rfl⟩
private def j := ClassExpr.cls ⟨"urn:J",rfl⟩
private def k := ClassExpr.cls ⟨"urn:K",rfl⟩
private def r := ObjPropExpr.prop ⟨"urn:r",rfl⟩
private def ir := ObjPropExpr.prop ⟨"urn:ir",rfl⟩
private def p := ObjPropExpr.prop ⟨"urn:p",rfl⟩
private def ip := ObjPropExpr.prop ⟨"urn:ip",rfl⟩
private def s := ObjPropExpr.prop ⟨"urn:s",rfl⟩
private def is' := ObjPropExpr.prop ⟨"urn:is",rfl⟩
private def f := ObjPropExpr.prop ⟨"urn:f",rfl⟩
private def fi := ObjPropExpr.prop ⟨"urn:fi",rfl⟩
private def key : WfIri := ⟨"urn:key",rfl⟩
private def top := ClassExpr.cls DS.thing
private def via := ClassExpr.allValuesFrom
private def need := ClassExpr.someValuesFrom
private def meet := ClassExpr.intersection
private def neg := ClassExpr.complement
private def sub := Axiom.subClassOf []
private def eqv (x y : ClassExpr) := Axiom.equivalentClasses [] [x,y]
private def root := Axiom.classAssertion [] u (.anon "root")
private def inv := Axiom.inverseObjectProperties []
private def trans := Axiom.objectPropertyCharacteristic [] .transitive
private def func := Axiom.objectPropertyCharacteristic [] .functional
private def oneF := sub top (.maxCard 1 f none)
private def below (x y : ObjPropExpr) := Axiom.subObjectPropertyOf [] (.single x) y
private def counts := [eqv a (.dataMaxCard 0 key none),eqv b (.dataMinCard 1 key none)]

-- A chain of three witnesses sends a restriction back along all three
-- edges. The middle property need not be transitive.
private def links := [inv ir r,inv ip p,inv is' s]
private def chain := [root,sub u a,sub u (need s (meet [need r top,need p top,
  via r c,via p (need r top),via p (need p top),via p (via r c)])),
  eqv c (via ir (via ip (via is' (neg a))))]
private def namedChain := [root,sub u a,sub u (need s aux),
  eqv aux (meet [need r top,need p top,via r c,via p e,via p g,via p h]),
  eqv e (need r top),eqv g (need p top),eqv h (via r c),eqv c (via ir k),
  eqv k (via ip j),eqv j (via is' b)] ++ counts
#guard check (chain ++ links ++ [trans p])
#guard check (namedChain ++ links ++ [trans p])
#guard check (chain ++ links)
#guard !check (chain ++ [inv ip p,inv is' s,trans p])
#guard !check (namedChain ++ [inv ir r,inv is' s,trans p])

-- Inverting an inclusion, then taking a second inverse step, brings
-- two restrictions to the same object by uniqueness of its predecessor's
-- f-successor. Either local cardinality or functionality is sufficient.
private def sources := [root,inv fi f,inv ir r,
  eqv u (meet [neg a,need fi d,via ir (need fi d)]),eqv d (meet [a,need f (neg a)])]
private def namedSources := [root,inv fi f,inv ir r,
  eqv u (meet [b,need fi d,via ir e]),eqv e (need fi d),eqv d (meet [a,need f b])] ++ counts
private def inclusion := [below f r,trans r]
#guard check (sources ++ inclusion ++ [oneF])
#guard check (sources ++ inclusion ++ [func f])
#guard check (namedSources ++ inclusion ++ [oneF])
#guard check (namedSources ++ inclusion ++ [func f])
#guard check (sources ++ [below f r,oneF])
#guard !check (sources ++ inclusion)
#guard !check (sources ++ [below r f,func f,trans r])
#guard !check (namedSources ++ inclusion ++ [func fi])

-- Here the end of a two-edge path constrains the start precisely
-- because r is transitive. An unrelated unique successor is irrelevant.
private def path (q : ObjPropExpr) :=
  eqv u (meet [a,need r (need r (meet [a,via q (neg a)]))])
private def namedPath := [eqv u (meet [a,need r e]),eqv e (need r aux),
  eqv aux (meet [a,via ir b])]
private def route := [root,inv fi f,inv ir r,trans r]
#guard check (route ++ [path ir,oneF])
#guard check (route ++ [path ir,func f])
#guard check (route ++ namedPath ++ counts ++ [oneF])
#guard check (route ++ namedPath ++ counts ++ [func f])
#guard check [root,inv r ir,trans ir,path ir]
#guard checkAt [trans r,path r.converse] [u]
#guard !check [root,inv ir r,trans f,path ir]
#guard !check [root,inv fi f,trans r,path ir]
#guard !check [inv ir r,trans r,path ir]
#guard !check (route ++ namedPath ++ [eqv a (.dataMaxCard 0 key none),
  eqv b (.dataMinCard 1 ⟨"urn:unrelated",rfl⟩ none)])

-- Existential and universal restrictions along the inverse require
-- different proofs. The universal applies to the original source, where
-- uniqueness must be used after the new existential is discovered.
private def back (viaF : ObjPropExpr → ClassExpr → ClassExpr) :=
  eqv u (need f (meet [a,viaF fi (need f (neg a))]))
private def namedBack (viaF : ObjPropExpr → ClassExpr → ClassExpr) :=
  [eqv u (need f aux),eqv aux (meet [a,viaF fi e]),eqv e (need f b)] ++ counts
#guard check (route ++ [back need,oneF])
#guard check (route ++ [back via,func f])
#guard check (route ++ namedBack need ++ [oneF])
#guard check (route ++ namedBack via ++ [func f])
#guard check [root,inv f fi,back need,func f]
#guard check [root,inv f fi,back via,func f]
#guard !check (route ++ [back need])
#guard !check (route ++ [back via,func r])
#guard !check [root,inv ir r,back need,func f]
#guard !check (route ++ [back need,sub top (.maxCard 1 f (some a))])

end L4Factoidal.OWL.InverseTransferClash.Tests
