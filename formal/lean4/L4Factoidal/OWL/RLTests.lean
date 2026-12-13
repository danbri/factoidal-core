/-
L4Factoidal.OWL.RLTests — `#guard` checks for the OWL 2 RL/RDF closure
and clash detector. They run at build time, so a green `lake build` is
also a green test run.

WHAT THESE ARE NOT. They are not a conformance score. There is no
manifest reader and no RDF/XML parser on the Lean side, so the W3C OWL
2 test corpus (which is RDF/XML throughout, manifests included) is not
read here — see `Harness/OwlProbe.lean` for the measured statement
about that corpus, and iron rule #6 for why hand-written fixtures never
substitute for it.

WHAT THEY DO CHECK, and why each check is paired. Every family below
asserts BOTH something the closure DERIVES and something it does NOT —
the `measuring-inference` discipline: a closure test that only asserts
presence passes just as happily when the rule never fired and the
triple was in the input, and a closure that derived EVERYTHING would
pass every positive check ever written. The negative half is what makes
the positive half evidence.

Fuel: the checks pass a small explicit fuel rather than `closureFix`.
`closureFuelBound` is a worst-case bound (cubic in the graph size) and
spending it inside a kernel-reduced `#guard` is pointless work; the
fixtures here saturate in two or three rounds, and the idempotence
checks pin that.
-/
import L4Factoidal.OWL.RLTheorems
import L4Factoidal.OWL.RLClosureIndexed

namespace L4Factoidal.OWL.RL

open L4Factoidal.RDF

/-! ## Fixture vocabulary -/

private def cA : WfIri := ⟨"http://ex/A", rfl⟩
private def cB : WfIri := ⟨"http://ex/B", rfl⟩
private def cC : WfIri := ⟨"http://ex/C", rfl⟩
private def cD : WfIri := ⟨"http://ex/D", rfl⟩
private def pP : WfIri := ⟨"http://ex/p", rfl⟩
private def pQ : WfIri := ⟨"http://ex/q", rfl⟩
private def pR : WfIri := ⟨"http://ex/r", rfl⟩
private def iX : WfIri := ⟨"http://ex/x", rfl⟩
private def iY : WfIri := ⟨"http://ex/y", rfl⟩
private def iZ : WfIri := ⟨"http://ex/z", rfl⟩
private def iW : WfIri := ⟨"http://ex/w", rfl⟩
private def lc1 : WfIri := ⟨"http://ex/l1", rfl⟩
private def lc2 : WfIri := ⟨"http://ex/l2", rfl⟩

/-- A subject in IRI form. -/
private def S (i : WfIri) : Subject := Subject.iri i
/-- A term in IRI form. -/
private def O (i : WfIri) : Term := Term.iri i

/-- Does the closure of `g` at this fuel hold `t`? -/
private def derives (g : Graph) (fuel : Nat) (t : Triple) : Bool :=
  memB (closure g fuel) t

/-! ## Table 4, family 1 — equality

eq-ref makes every subject, predicate and object of the input
`owl:sameAs` itself; eq-sym, eq-trans and the three eq-rep-* rows then
move facts along a sameAs edge. -/

private def gEq : Graph :=
  [⟨S iX, owlSameAs, O iY⟩,
   ⟨S iX, pP, O iZ⟩]

-- eq-ref: reflexive sameAs on a subject, a predicate and an object.
#guard derives gEq 2 ⟨S iX, owlSameAs, O iX⟩
#guard derives gEq 2 ⟨S pP, owlSameAs, O pP⟩
#guard derives gEq 2 ⟨S iZ, owlSameAs, O iZ⟩
-- eq-sym.
#guard derives gEq 2 ⟨S iY, owlSameAs, O iX⟩
-- eq-trans (through the eq-ref reflexive edge on y).
#guard derives gEq 3 ⟨S iX, owlSameAs, O iY⟩
-- eq-rep-s: the p-edge moves from x to y.
#guard derives gEq 2 ⟨S iY, pP, O iZ⟩
-- eq-rep-o: an edge INTO x also reaches y.
#guard derives (⟨S iW, pQ, O iX⟩ :: gEq) 2 ⟨S iW, pQ, O iY⟩
-- eq-rep-p: a sameAs between two PROPERTY IRIs re-asserts under the
-- second name.
#guard derives [⟨S pP, owlSameAs, O pQ⟩, ⟨S iX, pP, O iZ⟩] 2
  ⟨S iX, pQ, O iZ⟩
-- NEGATIVE: sameAs does not invent an edge that never existed.
#guard !derives gEq 3 ⟨S iY, pQ, O iZ⟩
-- NEGATIVE: nothing relates two unrelated individuals.
#guard !derives gEq 3 ⟨S iZ, owlSameAs, O iY⟩

/-! ## Table 4, family 2 — property axioms -/

-- prp-trp: transitivity closes a two-step chain, and only that.
private def gTrp : Graph :=
  [⟨S pP, rdfType, O owlTransitiveProperty⟩,
   ⟨S iX, pP, O iY⟩,
   ⟨S iY, pP, O iZ⟩]

#guard derives gTrp 2 ⟨S iX, pP, O iZ⟩
#guard !derives gTrp 3 ⟨S iZ, pP, O iX⟩
#guard !derives gTrp 3 ⟨S iX, pQ, O iZ⟩

-- prp-symp.
private def gSymp : Graph :=
  [⟨S pP, rdfType, O owlSymmetricProperty⟩, ⟨S iX, pP, O iY⟩]

#guard derives gSymp 2 ⟨S iY, pP, O iX⟩
#guard !derives gSymp 3 ⟨S iY, pQ, O iX⟩

-- prp-inv1 / prp-inv2.
private def gInv : Graph :=
  [⟨S pP, owlInverseOf, O pQ⟩, ⟨S iX, pP, O iY⟩, ⟨S iZ, pQ, O iW⟩]

#guard derives gInv 2 ⟨S iY, pQ, O iX⟩
#guard derives gInv 2 ⟨S iW, pP, O iZ⟩
#guard !derives gInv 3 ⟨S iX, pQ, O iY⟩

-- prp-fp: a functional property makes two objects of one subject the
-- same; two objects of DIFFERENT subjects stay distinct.
private def gFp : Graph :=
  [⟨S pP, rdfType, O owlFunctionalProperty⟩,
   ⟨S iX, pP, O iY⟩,
   ⟨S iX, pP, O iZ⟩,
   ⟨S iW, pP, O cD⟩]

#guard derives gFp 2 ⟨S iY, owlSameAs, O iZ⟩
#guard !derives gFp 2 ⟨S iY, owlSameAs, O cD⟩

-- prp-ifp: an inverse-functional property makes two subjects sharing an
-- object the same.
private def gIfp : Graph :=
  [⟨S pP, rdfType, O owlInverseFunctionalProperty⟩,
   ⟨S iX, pP, O iZ⟩,
   ⟨S iY, pP, O iZ⟩,
   ⟨S iW, pP, O cD⟩]

#guard derives gIfp 2 ⟨S iX, owlSameAs, O iY⟩
#guard !derives gIfp 2 ⟨S iX, owlSameAs, O iW⟩

-- prp-dom / prp-rng.
private def gDomRng : Graph :=
  [⟨S pP, rdfsDomain, O cA⟩, ⟨S pP, rdfsRange, O cB⟩, ⟨S iX, pP, O iY⟩]

#guard derives gDomRng 2 ⟨S iX, rdfType, O cA⟩
#guard derives gDomRng 2 ⟨S iY, rdfType, O cB⟩
#guard !derives gDomRng 2 ⟨S iX, rdfType, O cB⟩

-- prp-spo1 and its Table 8 sibling scm-spo (transitivity of the
-- property hierarchy).
private def gSpo : Graph :=
  [⟨S pP, rdfsSubPropertyOf, O pQ⟩,
   ⟨S pQ, rdfsSubPropertyOf, O pR⟩,
   ⟨S iX, pP, O iY⟩]

#guard derives gSpo 2 ⟨S iX, pQ, O iY⟩
#guard derives gSpo 2 ⟨S pP, rdfsSubPropertyOf, O pR⟩
#guard derives gSpo 3 ⟨S iX, pR, O iY⟩
#guard !derives gSpo 3 ⟨S pR, rdfsSubPropertyOf, O pP⟩

-- prp-eqp1 / prp-eqp2.
private def gEqp : Graph :=
  [⟨S pP, owlEquivalentProperty, O pQ⟩, ⟨S iX, pP, O iY⟩,
   ⟨S iZ, pQ, O iW⟩]

#guard derives gEqp 2 ⟨S iX, pQ, O iY⟩
#guard derives gEqp 2 ⟨S iZ, pP, O iW⟩
#guard !derives gEqp 2 ⟨S iX, pR, O iY⟩

/-! ## Table 5 — classes, including the collection-valued rows -/

-- cls-int1 over a THREE-member list: an individual typed into all three
-- members gets typed into the intersection; one that misses a member
-- does not.
private def lst3 : Graph :=
  [⟨.bnode "l1", rdfFirst, O cA⟩, ⟨.bnode "l1", rdfRest, .bnode "l2"⟩,
   ⟨.bnode "l2", rdfFirst, O cB⟩, ⟨.bnode "l2", rdfRest, .bnode "l3"⟩,
   ⟨.bnode "l3", rdfFirst, O cC⟩, ⟨.bnode "l3", rdfRest, O rdfNil⟩]

private def gInt : Graph :=
  ⟨S cD, owlIntersectionOf, .bnode "l1"⟩ ::
  ⟨S iX, rdfType, O cA⟩ :: ⟨S iX, rdfType, O cB⟩ ::
  ⟨S iX, rdfType, O cC⟩ ::
  ⟨S iY, rdfType, O cA⟩ :: ⟨S iY, rdfType, O cB⟩ :: lst3

#guard derives gInt 2 ⟨S iX, rdfType, O cD⟩
#guard !derives gInt 2 ⟨S iY, rdfType, O cD⟩
-- cls-int2 and scm-int run the other way: membership of the
-- intersection gives membership of every member.
#guard derives gInt 2 ⟨S cD, rdfsSubClassOf, O cA⟩
#guard derives gInt 2 ⟨S cD, rdfsSubClassOf, O cC⟩
#guard !derives gInt 2 ⟨S cD, rdfsSubClassOf, O pP⟩

-- cls-uni and scm-uni over a two-member union.
private def lst2 : Graph :=
  [⟨.bnode "u1", rdfFirst, O cA⟩, ⟨.bnode "u1", rdfRest, .bnode "u2"⟩,
   ⟨.bnode "u2", rdfFirst, O cB⟩, ⟨.bnode "u2", rdfRest, O rdfNil⟩]

private def gUni : Graph :=
  ⟨S cD, owlUnionOf, .bnode "u1"⟩ :: ⟨S iX, rdfType, O cB⟩ :: lst2

#guard derives gUni 2 ⟨S iX, rdfType, O cD⟩
#guard derives gUni 2 ⟨S cA, rdfsSubClassOf, O cD⟩
#guard derives gUni 2 ⟨S cB, rdfsSubClassOf, O cD⟩
#guard !derives gUni 2 ⟨S cD, rdfsSubClassOf, O cA⟩
#guard !derives gUni 2 ⟨S iX, rdfType, O cC⟩

-- OWL 2 Profiles §4.3, cls-oo: both positions require a LIST that
-- ends at rdf:nil. Keep the same rdf:first edges in every fixture.
private def gOoPrefix : Graph :=
  [⟨S cD, owlOneOf, O lc1⟩, ⟨S lc1, rdfFirst, O iX⟩,
   ⟨S lc1, rdfRest, O lc2⟩, ⟨S lc2, rdfFirst, O iY⟩]
private def gOo : Graph := ⟨S lc2, rdfRest, O rdfNil⟩ :: gOoPrefix
private def gOoCycle : Graph := ⟨S lc2, rdfRest, O lc1⟩ :: gOoPrefix

#guard derives gOo 2 ⟨S iX, rdfType, O cD⟩
#guard derives gOo 2 ⟨S iY, rdfType, O cD⟩
#guard !derives gOo 2 ⟨S iZ, rdfType, O cD⟩
#guard !derives gOoPrefix 2 ⟨S iX, rdfType, O cD⟩
#guard !derives gOoPrefix 2 ⟨S iY, rdfType, O cD⟩
#guard !derives gOoCycle 2 ⟨S iX, rdfType, O cD⟩
#guard !derives gOoCycle 2 ⟨S iY, rdfType, O cD⟩

-- cls-svf1: an x with a p-edge to a member of the qualifying class is
-- a member of the someValuesFrom restriction.
private def gSvf : Graph :=
  [⟨.bnode "R", owlSomeValuesFrom, O cB⟩,
   ⟨.bnode "R", owlOnProperty, O pP⟩,
   ⟨S iX, pP, O iY⟩, ⟨S iY, rdfType, O cB⟩,
   ⟨S iZ, pP, O iW⟩]

#guard derives gSvf 2 ⟨S iX, rdfType, .bnode "R"⟩
#guard !derives gSvf 2 ⟨S iZ, rdfType, .bnode "R"⟩

-- cls-avf: every p-value of a member of an allValuesFrom restriction
-- is typed into the qualifying class.
private def gAvf : Graph :=
  [⟨.bnode "R", owlAllValuesFrom, O cB⟩,
   ⟨.bnode "R", owlOnProperty, O pP⟩,
   ⟨S iX, rdfType, .bnode "R"⟩,
   ⟨S iX, pP, O iY⟩,
   ⟨S iZ, pP, O iW⟩]

#guard derives gAvf 2 ⟨S iY, rdfType, O cB⟩
#guard !derives gAvf 2 ⟨S iW, rdfType, O cB⟩

-- cls-hv1 / cls-hv2.
private def gHv : Graph :=
  [⟨.bnode "R", owlHasValue, O iY⟩,
   ⟨.bnode "R", owlOnProperty, O pP⟩,
   ⟨S iX, rdfType, .bnode "R"⟩,
   ⟨S iZ, pP, O iY⟩]

#guard derives gHv 2 ⟨S iX, pP, O iY⟩
#guard derives gHv 2 ⟨S iZ, rdfType, .bnode "R"⟩
#guard !derives gHv 2 ⟨S iX, pP, O iW⟩

-- cls-hs1 / cls-hs2: a self-restriction on pP types its members into a
-- pP-loop, and a pP-loop types its subject into the restriction.
private def gHs : Graph :=
  [⟨.bnode "R", owlHasSelf, .literal litTrueBoolean⟩,
   ⟨.bnode "R", owlOnProperty, O pP⟩,
   ⟨S iX, rdfType, .bnode "R"⟩,
   ⟨S iZ, pP, O iZ⟩,
   ⟨S iY, pP, O iW⟩]

#guard derives gHs 2 ⟨S iX, pP, O iX⟩
#guard derives gHs 2 ⟨S iZ, rdfType, .bnode "R"⟩
#guard !derives gHs 2 ⟨S iY, rdfType, .bnode "R"⟩

-- OWL 2 Profiles §4.3, cls-maxqc3 and cls-maxqc4. The typed fixture gives
-- two successors matching types. A third has no asserted type.
private def gMaxqc (c : Term) (n : WfLiteral := litNni1) : Graph :=
  [⟨.bnode "R", owlMaxQualifiedCardinality, .literal n⟩,
   ⟨.bnode "R", owlOnProperty, O pP⟩,
   ⟨.bnode "R", owlOnClass, c⟩,
   ⟨S iX, rdfType, .bnode "R"⟩,
   ⟨S iX, pP, O iY⟩,
   ⟨S iX, pP, O iZ⟩,
   ⟨S iX, pP, O iW⟩]

private def gMaxqcTyped (c : Term) : Graph :=
  gMaxqc c ++ [⟨S iY, rdfType, c⟩, ⟨S iZ, rdfType, c⟩]

#guard derives (gMaxqcTyped (O cA)) 1 ⟨S iY, owlSameAs, O iZ⟩
#guard derives (gMaxqcTyped (.bnode "C")) 1 ⟨S iZ, owlSameAs, O iY⟩
#guard !derives (gMaxqcTyped (O cA)) 1 ⟨S iY, owlSameAs, O iW⟩
#guard !derives (gMaxqc (O cA) ++ [⟨S iY, rdfType, O cA⟩, ⟨S iZ, rdfType, O cB⟩])
  1 ⟨S iY, owlSameAs, O iZ⟩
#guard !derives (gMaxqc (O cA) litNni0 ++ [⟨S iY, rdfType, O cA⟩, ⟨S iZ, rdfType, O cA⟩])
  1 ⟨S iY, owlSameAs, O iZ⟩
-- owl:Thing qualifies both objects without an explicit rdf:type triple.
#guard derives (gMaxqc (O owlThing)) 1 ⟨S iY, owlSameAs, O iW⟩
#guard !derives (gMaxqc (O owlThing) litNni0) 1 ⟨S iY, owlSameAs, O iW⟩

-- In cls-maxqc4, the right object may be a literal, but cls-maxqc3
-- requires both values to occur as subjects of matching type triples.
#guard derives (gMaxqc (O owlThing) ++ [⟨S iX, pP, .literal litNni0⟩])
  1 ⟨S iY, owlSameAs, .literal litNni0⟩
#guard !derives (gMaxqcTyped (O cA) ++ [⟨S iX, pP, .literal litNni0⟩])
  1 ⟨S iY, owlSameAs, .literal litNni0⟩

-- A type inferred after the first round must wake up the old restriction.
private def gMaxqcLate : Graph :=
  gMaxqc (O cA) ++ [⟨S iY, rdfType, O cA⟩, ⟨S iZ, rdfType, O cB⟩,
                   ⟨S cB, rdfsSubClassOf, O cA⟩]

#guard !derives gMaxqcLate 1 ⟨S iY, owlSameAs, O iZ⟩
#guard derives gMaxqcLate 2 ⟨S iY, owlSameAs, O iZ⟩
#guard indexedClosure gMaxqcLate 2 == closure gMaxqcLate 2
#guard indexedClosureSN gMaxqcLate 2 == closure gMaxqcLate 2
#guard indexedClosureSN (gMaxqc (O owlThing)) 1 == closure (gMaxqc (O owlThing)) 1

/-! ## Table 6 and Table 8 — class axioms and schema vocabulary -/

-- cax-sco, plus scm-sco (transitivity of the class hierarchy).
private def gSco : Graph :=
  [⟨S cA, rdfsSubClassOf, O cB⟩,
   ⟨S cB, rdfsSubClassOf, O cC⟩,
   ⟨S iX, rdfType, O cA⟩]

#guard derives gSco 2 ⟨S iX, rdfType, O cB⟩
#guard derives gSco 2 ⟨S cA, rdfsSubClassOf, O cC⟩
#guard derives gSco 3 ⟨S iX, rdfType, O cC⟩
#guard !derives gSco 3 ⟨S cC, rdfsSubClassOf, O cA⟩
#guard !derives gSco 3 ⟨S iX, rdfType, O cD⟩

-- cax-eqc1 / cax-eqc2, and scm-eqc1 turning equivalence into two
-- subClassOf edges.
private def gEqc : Graph :=
  [⟨S cA, owlEquivalentClass, O cB⟩,
   ⟨S iX, rdfType, O cA⟩, ⟨S iY, rdfType, O cB⟩]

#guard derives gEqc 2 ⟨S iX, rdfType, O cB⟩
#guard derives gEqc 2 ⟨S iY, rdfType, O cA⟩
#guard derives gEqc 2 ⟨S cA, rdfsSubClassOf, O cB⟩
#guard derives gEqc 2 ⟨S cB, rdfsSubClassOf, O cA⟩
#guard !derives gEqc 2 ⟨S iX, rdfType, O cC⟩

-- scm-eqc2 runs the other way: mutual subClassOf gives
-- equivalentClass.
#guard derives [⟨S cA, rdfsSubClassOf, O cB⟩, ⟨S cB, rdfsSubClassOf, O cA⟩] 2
  ⟨S cA, owlEquivalentClass, O cB⟩
#guard !derives [⟨S cA, rdfsSubClassOf, O cB⟩] 2
  ⟨S cA, owlEquivalentClass, O cB⟩

-- scm-cls: a named class is its own subclass and equivalent, is under
-- owl:Thing, and is over owl:Nothing.
private def gCls : Graph := [⟨S cA, rdfType, O owlClass⟩]

#guard derives gCls 2 ⟨S cA, rdfsSubClassOf, O cA⟩
#guard derives gCls 2 ⟨S cA, owlEquivalentClass, O cA⟩
#guard derives gCls 2 ⟨S cA, rdfsSubClassOf, O owlThing⟩
#guard derives gCls 2 ⟨S owlNothing, rdfsSubClassOf, O cA⟩
#guard !derives gCls 2 ⟨S cA, rdfsSubClassOf, O owlNothing⟩

-- cls-thing / cls-nothing1 are premise-free rows: they hold of the
-- EMPTY graph, and nothing else does.
#guard derives [] 2 ⟨S owlThing, rdfType, O owlClass⟩
#guard derives [] 2 ⟨S owlNothing, rdfType, O owlClass⟩
#guard !derives [] 2 ⟨S cA, rdfType, O owlClass⟩

-- scm-dom1 / scm-dom2 / scm-rng1 / scm-rng2.
private def gDomProp : Graph :=
  [⟨S pQ, rdfsDomain, O cA⟩, ⟨S cA, rdfsSubClassOf, O cB⟩,
   ⟨S pP, rdfsSubPropertyOf, O pQ⟩]

#guard derives gDomProp 2 ⟨S pQ, rdfsDomain, O cB⟩
#guard derives gDomProp 2 ⟨S pP, rdfsDomain, O cA⟩
#guard !derives gDomProp 3 ⟨S pQ, rdfsDomain, O cC⟩

private def gRngProp : Graph :=
  [⟨S pQ, rdfsRange, O cA⟩, ⟨S cA, rdfsSubClassOf, O cB⟩,
   ⟨S pP, rdfsSubPropertyOf, O pQ⟩]

#guard derives gRngProp 2 ⟨S pQ, rdfsRange, O cB⟩
#guard derives gRngProp 2 ⟨S pP, rdfsRange, O cA⟩
#guard !derives gRngProp 3 ⟨S pQ, rdfsRange, O cC⟩

/-! ## Clash rows

`inconsistent g fuel` closes first and then looks for a no-consequent
row, which is what makes the disjointness clashes visible at all: the
`rdf:type` premises usually arrive by cax-sco. -/

-- cax-dw: two disjoint classes with a shared instance.
private def gDw : Graph :=
  [⟨S cA, owlDisjointWith, O cB⟩,
   ⟨S iX, rdfType, O cA⟩, ⟨S iX, rdfType, O cB⟩]

#guard detectClash gDw
#guard inconsistent gDw 2
-- and the same declaration with the instance in only one class is
-- consistent.
#guard !inconsistent
  [⟨S cA, owlDisjointWith, O cB⟩, ⟨S iX, rdfType, O cA⟩] 2

-- cax-dw reached only after cax-sco has run.
#guard inconsistent
  [⟨S cA, owlDisjointWith, O cB⟩, ⟨S cC, rdfsSubClassOf, O cB⟩,
   ⟨S iX, rdfType, O cA⟩, ⟨S iX, rdfType, O cC⟩] 2

-- prp-irp: an irreflexive property with a self-loop.
#guard detectClash
  [⟨S pP, rdfType, O owlIrreflexiveProperty⟩, ⟨S iX, pP, O iX⟩]
#guard !detectClash
  [⟨S pP, rdfType, O owlIrreflexiveProperty⟩, ⟨S iX, pP, O iY⟩]

-- prp-asyp: an asymmetric property with both directions asserted.
#guard detectClash
  [⟨S pP, rdfType, O owlAsymmetricProperty⟩,
   ⟨S iX, pP, O iY⟩, ⟨S iY, pP, O iX⟩]
#guard !detectClash
  [⟨S pP, rdfType, O owlAsymmetricProperty⟩, ⟨S iX, pP, O iY⟩]

-- eq-diff1: the same pair both same and different.
#guard detectClash
  [⟨S iX, owlSameAs, O iY⟩, ⟨S iX, owlDifferentFrom, O iY⟩]
#guard !detectClash [⟨S iX, owlDifferentFrom, O iY⟩]

-- prp-pdw: disjoint properties sharing a subject-object pair.
#guard detectClash
  [⟨S pP, owlPropertyDisjointWith, O pQ⟩,
   ⟨S iX, pP, O iY⟩, ⟨S iX, pQ, O iY⟩]
#guard !detectClash
  [⟨S pP, owlPropertyDisjointWith, O pQ⟩,
   ⟨S iX, pP, O iY⟩, ⟨S iX, pQ, O iZ⟩]

-- cls-nothing2 and cls-com.
#guard detectClash [⟨S iX, rdfType, O owlNothing⟩]
#guard detectClash
  [⟨S cA, owlComplementOf, O cB⟩,
   ⟨S iX, rdfType, O cA⟩, ⟨S iX, rdfType, O cB⟩]

-- eq-diff2: an owl:AllDifferent members list with two of its members
-- related by owl:sameAs. The list is spelled out cell by cell, because
-- the row reads it through the same fuel-bounded walk cax-adc uses.
private def gDiff2 : Graph :=
  [⟨S iW, rdfType, O owlAllDifferent⟩, ⟨S iW, owlMembers, O lc1⟩,
   ⟨S lc1, rdfFirst, O iX⟩, ⟨S lc1, rdfRest, O lc2⟩,
   ⟨S lc2, rdfFirst, O iY⟩, ⟨S lc2, rdfRest, O rdfNil⟩,
   ⟨S iX, owlSameAs, O iY⟩]

#guard detectClash gDiff2
-- The same list without the owl:sameAs edge is not a clash, and stays
-- consistent through the closure (eq-ref's reflexive owl:sameAs
-- triples do not relate the two values at these positions).
private def gDiff2Ok : Graph :=
  [⟨S iW, rdfType, O owlAllDifferent⟩, ⟨S iW, owlMembers, O lc1⟩,
   ⟨S lc1, rdfFirst, O iX⟩, ⟨S lc1, rdfRest, O lc2⟩,
   ⟨S lc2, rdfFirst, O iY⟩, ⟨S lc2, rdfRest, O rdfNil⟩]

#guard !detectClash gDiff2Ok
#guard !inconsistent gDiff2Ok 2

-- Two co-referring rdf:first values on ONE cell are one position of
-- the table's LIST premise, not two, so the row does not fire. This is
-- the shape eq-rep-o produces after closure, and firing on it reported
-- the Wine ontology (WebOnt-miscellaneous-001/002/011) inconsistent.
#guard !detectClash
  [⟨S iW, rdfType, O owlAllDifferent⟩, ⟨S iW, owlMembers, O lc1⟩,
   ⟨S lc1, rdfFirst, O iX⟩, ⟨S lc1, rdfFirst, O iY⟩,
   ⟨S lc1, rdfRest, O rdfNil⟩,
   ⟨S iX, owlSameAs, O iY⟩]

-- eq-diff3: the same through owl:distinctMembers.
private def gDiff3 : Graph :=
  [⟨S iW, rdfType, O owlAllDifferent⟩, ⟨S iW, owlDistinctMembers, O lc1⟩,
   ⟨S lc1, rdfFirst, O iX⟩, ⟨S lc1, rdfRest, O lc2⟩,
   ⟨S lc2, rdfFirst, O iY⟩, ⟨S lc2, rdfRest, O rdfNil⟩,
   ⟨S iX, owlSameAs, O iY⟩]

#guard detectClash gDiff3
-- owl:members and owl:distinctMembers are not interchangeable: the
-- eq-diff2 collection property does not satisfy eq-diff3's premise,
-- and the sameAs pair here is not in the owl:members list at all.
#guard !detectClash
  [⟨S iW, rdfType, O owlAllDifferent⟩, ⟨S iW, owlDistinctMembers, O lc1⟩,
   ⟨S lc1, rdfFirst, O iX⟩, ⟨S lc1, rdfRest, O rdfNil⟩,
   ⟨S iY, owlSameAs, O iZ⟩]

-- prp-adp: two members of an owl:AllDisjointProperties list sharing a
-- subject-object pair.
private def gAdp : Graph :=
  [⟨S iW, rdfType, O owlAllDisjointProperties⟩, ⟨S iW, owlMembers, O lc1⟩,
   ⟨S lc1, rdfFirst, O pP⟩, ⟨S lc1, rdfRest, O lc2⟩,
   ⟨S lc2, rdfFirst, O pQ⟩, ⟨S lc2, rdfRest, O rdfNil⟩,
   ⟨S iX, pP, O iY⟩, ⟨S iX, pQ, O iY⟩]

#guard detectClash gAdp
-- Different objects: the two properties are disjoint but share no pair.
#guard !detectClash
  [⟨S iW, rdfType, O owlAllDisjointProperties⟩, ⟨S iW, owlMembers, O lc1⟩,
   ⟨S lc1, rdfFirst, O pP⟩, ⟨S lc1, rdfRest, O lc2⟩,
   ⟨S lc2, rdfFirst, O pQ⟩, ⟨S lc2, rdfRest, O rdfNil⟩,
   ⟨S iX, pP, O iY⟩, ⟨S iX, pQ, O iZ⟩]

/-! Tables 4, 5 and 7 require i < j in one complete LIST reading.
A repeated member in two positions counts. A dangling list and two
alternative branches cannot supply such a witness. -/
private def adcD : Triple := ⟨S iW, rdfType, O owlAllDisjointClasses⟩
private def pairList (clause link x y : WfIri) : Graph :=
  [⟨S iW, rdfType, O clause⟩, ⟨S iW, link, O lc1⟩,
   ⟨S lc1, rdfFirst, O x⟩, ⟨S lc1, rdfRest, O lc2⟩, ⟨S lc2, rdfFirst, O y⟩]
private def nilEnd : Graph := [⟨S lc2, rdfRest, O rdfNil⟩]
private def typedAB : Graph := [⟨S iX, rdfType, O cA⟩, ⟨S iX, rdfType, O cB⟩]
private def dangling := pairList owlAllDisjointClasses owlMembers cA cB ++ typedAB
private def fork : Graph :=
  [adcD, ⟨S iW, owlMembers, O lc1⟩, ⟨S lc1, rdfFirst, O cC⟩,
   ⟨S lc1, rdfRest, O lc2⟩, ⟨S lc1, rdfRest, O iZ⟩,
   ⟨S lc2, rdfFirst, O cA⟩, ⟨S lc2, rdfRest, O rdfNil⟩,
   ⟨S iZ, rdfFirst, O cB⟩, ⟨S iZ, rdfRest, O rdfNil⟩] ++ typedAB
private def repeats := pairList owlAllDisjointClasses owlMembers cA cA ++ nilEnd ++ typedAB
#guard !detectClash dangling
#guard !detectClash fork
#guard !memB (caxAdcToDwFor fork adcD) ⟨S cA, owlDisjointWith, O cB⟩
#guard !memB (caxAdcToDwFor dangling adcD) ⟨S cA, owlDisjointWith, O cB⟩
#guard detectClash repeats
#guard detectClash (pairList owlAllDifferent owlMembers iX iX ++ nilEnd ++ [⟨S iX, owlSameAs, O iX⟩])
#guard detectClash (pairList owlAllDifferent owlDistinctMembers iX iX ++ nilEnd ++ [⟨S iX, owlSameAs, O iX⟩])
#guard detectClash (pairList owlAllDisjointProperties owlMembers pP pP ++ nilEnd ++ [⟨S iX, pP, O iY⟩])
#guard detectClash (dangling ++ nilEnd)
#guard memB (caxAdcToDwFor (dangling ++ nilEnd) adcD) ⟨S cA, owlDisjointWith, O cB⟩
#guard memB (caxAdcToDwFor (dangling ++ nilEnd) adcD) ⟨S cB, owlDisjointWith, O cA⟩
#guard memB (caxAdcToDwFor repeats adcD) ⟨S cA, owlDisjointWith, O cA⟩
#guard !detectClash (fork.reverse ++ fork)
#guard !detectClashI (Index.ofGraph fork)
#guard !detectClashI (Index.ofGraph dangling)
#guard detectClashI (Index.ofGraph repeats)

-- The class and individual positions do not require named resources.
private def anonymousPair : Graph :=
  [⟨S iW, owlMembers, O lc1⟩, ⟨S lc1, rdfFirst, .bnode "a"⟩,
   ⟨S lc1, rdfRest, O lc2⟩, ⟨S lc2, rdfFirst, .bnode "b"⟩] ++ nilEnd
#guard detectClash ([adcD, ⟨S iX, rdfType, .bnode "a"⟩,
  ⟨S iX, rdfType, .bnode "b"⟩] ++ anonymousPair)
#guard detectClash ([⟨S iW, rdfType, O owlAllDifferent⟩,
  ⟨.bnode "a", owlSameAs, .bnode "b"⟩] ++ anonymousPair)

-- A graph with no clash row satisfied is consistent, closure and all.
#guard !inconsistent gSco 3
#guard !inconsistent gInt 2
#guard !detectClash []

/-! ## Idempotence

Running the loop past saturation changes nothing. `closure g n` at a
fuel the fixture has already saturated under equals `closure g (n+k)`
for every k — the length test in `closure` is what makes that hold, and
`RLTheorems.step_eq_of_length_eq` is why the test is exact. -/

#guard closure gSco 4 == closure gSco 5
#guard closure gSco 4 == closure gSco 8
#guard closure gTrp 4 == closure gTrp 6
#guard closure gEq 4 == closure gEq 6
#guard closure gUni 4 == closure gUni 6
#guard (closure gSco 4).length == (step (closure gSco 4)).length

/-! ## The indexed engine computes the same list

`RLClosureIndexed.indexedClosure_eq` proves `indexedClosure g fuel =
closure g fuel` for every graph and fuel; these guards evaluate both
engines on the fixtures above and compare the LISTS (order included),
so a build also exercises the compiled `Std.HashMap` path the proof
reasons about abstractly. The clash verdict is compared the same way.

Since 2026-10-10 `RLClosureIndexed` registers `closure` and `closureFix` as
`csimp` replacements, so the compiler emits `indexedClosure` for the name
`closure` in this module. The guards below therefore compare against
`closureScan`, the scanning loop restated here (it differs from `closure` in
its name only; `closureScan_eq` proves it), so that they keep comparing two
different engines. -/

/-- `closure` under another name, so that `csimp` does not rewrite it. -/
private def closureScan (g : Graph) : Nat → Graph
  | 0     => g
  | n + 1 =>
      let g' := step g
      if g'.length = g.length then g else closureScan g' n

private theorem closureScan_eq (fuel : Nat) : ∀ g : Graph, closureScan g fuel = closure g fuel := by
  induction fuel with
  | zero => intro g; rfl
  | succ n ih =>
      intro g
      simp only [closureScan, closure]
      split
      · rfl
      · exact ih _

-- OWL 2 Profiles §4.3. A partial list cannot justify an intersection
-- or union conclusion. Include the two declarations and both candidate
-- type premises in the same graph, with different declaration subjects.
private def classListPrefix : Graph :=
  [⟨S cD, owlIntersectionOf, O lc1⟩, ⟨S cC, owlUnionOf, O lc1⟩,
   ⟨S iX, rdfType, O cD⟩, ⟨S iY, rdfType, O cB⟩,
   ⟨S lc1, rdfFirst, O cA⟩, ⟨S lc1, rdfRest, O lc2⟩, ⟨S lc2, rdfFirst, O cB⟩]

private def classListCycle : Graph := ⟨S lc2, rdfRest, O lc1⟩ :: classListPrefix
private def classListEnd : Graph := ⟨S lc2, rdfRest, O rdfNil⟩ :: classListPrefix

private def classResults : Graph :=
  [⟨S iX, rdfType, O cA⟩, ⟨S iY, rdfType, O cC⟩,
   ⟨S cD, rdfsSubClassOf, O cB⟩, ⟨S cA, rdfsSubClassOf, O cC⟩]

private def classResultsHold (g : Graph) (expected : Bool) : Bool :=
  let sat := closureScan g 1
  classResults.all fun t => memB sat t == expected

#guard classResultsHold classListEnd true
#guard classResultsHold classListPrefix false
#guard classResultsHold classListCycle false

-- One complete branch [A] and one incomplete branch [A,B,...]. The
-- incomplete branch must not gain a witness from the other branch.
private def classListFork : Graph := ⟨S lc1, rdfRest, O rdfNil⟩ :: classListPrefix

#guard derives classListFork 1 ⟨S iX, rdfType, O cA⟩
#guard derives classListFork 1 ⟨S cA, rdfsSubClassOf, O cC⟩
#guard !derives classListFork 1 ⟨S iX, rdfType, O cB⟩
#guard !derives classListFork 1 ⟨S iY, rdfType, O cC⟩
#guard !derives classListFork 1 ⟨S cD, rdfsSubClassOf, O cB⟩
#guard !derives classListFork 1 ⟨S cB, rdfsSubClassOf, O cC⟩

-- The same set presented in a different order, with a repeated arc.
#guard classResultsHold (⟨S lc2, rdfRest, O rdfNil⟩ :: classListEnd.reverse) true

#guard [classListEnd, classListPrefix, classListCycle, classListFork].all fun g =>
  indexedClosure g 1 == closureScan g 1 && indexedClosureSN g 1 == closureScan g 1

#guard indexedClosure gEq 4 == closureScan gEq 4
#guard indexedClosure gTrp 4 == closureScan gTrp 4
#guard indexedClosure gSymp 3 == closureScan gSymp 3
#guard indexedClosure gInv 3 == closureScan gInv 3
#guard indexedClosure gFp 3 == closureScan gFp 3
#guard indexedClosure gIfp 3 == closureScan gIfp 3
#guard indexedClosure gDomRng 3 == closureScan gDomRng 3
#guard indexedClosure gSpo 3 == closureScan gSpo 3
#guard indexedClosure gEqp 3 == closureScan gEqp 3
#guard indexedClosure gInt 3 == closureScan gInt 3
#guard indexedClosure gUni 3 == closureScan gUni 3
#guard indexedClosure gOo 2 == closureScan gOo 2
#guard indexedClosure gOoPrefix 2 == closureScan gOoPrefix 2
#guard indexedClosure gOoCycle 2 == closureScan gOoCycle 2
#guard indexedClosure gSvf 3 == closureScan gSvf 3
#guard indexedClosure gAvf 3 == closureScan gAvf 3
#guard indexedClosure gHv 3 == closureScan gHv 3
#guard indexedClosure gSco 4 == closureScan gSco 4
#guard indexedClosure gEqc 3 == closureScan gEqc 3
#guard indexedClosure gCls 3 == closureScan gCls 3
#guard indexedClosure gDomProp 3 == closureScan gDomProp 3
#guard indexedClosure gRngProp 3 == closureScan gRngProp 3
#guard indexedClosure gDw 3 == closureScan gDw 3
#guard indexedClosure [] 3 == closureScan [] 3
-- A duplicate in the input survives in both (the index pictures the
-- list, duplicates and all).
#guard indexedClosure (gSco ++ gSco) 4 == closureScan (gSco ++ gSco) 4
-- Teeth: the two engines are compared on inputs the rows fire on, so an
-- engine that returned its input, or one that returned the empty graph, fails.
#guard (closureScan gSco 4).length > gSco.length
#guard (indexedClosure gSco 4).length > gSco.length
#guard indexedClosure gSco 4 != gSco
#guard indexedClosure gEq 4 != gEq
#guard (indexedClosure gSco 4).length == (closureScan gSco 4).length
#guard indexedClosure gSco 4 != ([] : Graph)
#guard detectClashI (closureI (Index.ofGraph gDw) 3) == inconsistent gDw 3
#guard detectClashI (closureI (Index.ofGraph gSco) 3) == inconsistent gSco 3
#guard detectClashI (Index.ofGraph
  [⟨S iX, owlSameAs, O iY⟩, ⟨S iX, owlDifferentFrom, O iY⟩]) == true

/-! ## The semi-naive engine computes the same list

`RLClosureIndexed.indexedClosureSN_eq` proves `indexedClosureSN g fuel =
closure g fuel` for every graph and fuel
(https://github.com/danbri/factoidal/issues/756 item 2). These guards run
the compiled semi-naive loop on the fixtures above and on three fixtures
whose second round needs a delta term at an OLD driving triple, and compare
the lists with the scanning loop.

Teeth: `closureNoOld` is the semi-naive loop with the old driving triples
dropped (only the delta drives rows). On the three fixtures below it misses
a triple that only an old driving triple with a new premise derives, so a
semi-naive loop without its delta terms at old driving triples fails these
guards. -/

-- prp-symp at an old `owl:SymmetricProperty` typing; the edge on `p` is
-- new in round 2 (prp-spo1 from `q`).
private def gSympLate : Graph :=
  [⟨S pP, rdfType, O owlSymmetricProperty⟩, ⟨S pQ, rdfsSubPropertyOf, O pP⟩,
   ⟨S iX, pQ, O iY⟩]

-- prp-spo2 at an old chain axiom `p = q ∘ r`; the `r` edge is new in
-- round 2 (prp-spo1 from `s`).
private def pS : WfIri := ⟨"http://ex/s", rfl⟩
private def gChainLate : Graph :=
  [⟨S pP, owlPropertyChainAxiom, .bnode "c1"⟩,
   ⟨.bnode "c1", rdfFirst, O pQ⟩, ⟨.bnode "c1", rdfRest, .bnode "c2"⟩,
   ⟨.bnode "c2", rdfFirst, O pR⟩, ⟨.bnode "c2", rdfRest, O rdfNil⟩,
   ⟨S iX, pQ, O iY⟩, ⟨S iY, pS, O iZ⟩, ⟨S pS, rdfsSubPropertyOf, O pR⟩]

-- cls-int1 at an old intersection `D = A ⊓ B ⊓ C`; `x : C` is new in
-- round 2 (cax-sco from `W ⊑ C`).
private def cW : WfIri := ⟨"http://ex/W", rfl⟩
private def gIntLate : Graph :=
  ⟨S cD, owlIntersectionOf, .bnode "l1"⟩ ::
  ⟨S iX, rdfType, O cA⟩ :: ⟨S iX, rdfType, O cB⟩ :: ⟨S iX, rdfType, O cW⟩ ::
  ⟨S cW, rdfsSubClassOf, O cC⟩ :: lst3

/-- The semi-naive loop with no term at an old driving triple. -/
private def closureNoOld (i : Index) (lo : Nat) : Nat → Index
  | 0     => i
  | n + 1 =>
      let s := Store.ofIndex i
      let i' := i.insertAll (axiomTriples ++ (s.graph.drop lo).flatMap (conclusionsFromS s))
      if i'.all.size = i.all.size then i else closureNoOld i' i.all.size n

private def noOld (g : Graph) (fuel : Nat) : Graph := (closureNoOld (Index.ofGraph g) 0 fuel).toGraph

#guard indexedClosureSN gEq 4 == closureScan gEq 4
#guard indexedClosureSN gTrp 4 == closureScan gTrp 4
#guard indexedClosureSN gSymp 3 == closureScan gSymp 3
#guard indexedClosureSN gInv 3 == closureScan gInv 3
#guard indexedClosureSN gFp 3 == closureScan gFp 3
#guard indexedClosureSN gIfp 3 == closureScan gIfp 3
#guard indexedClosureSN gDomRng 3 == closureScan gDomRng 3
#guard indexedClosureSN gSpo 3 == closureScan gSpo 3
#guard indexedClosureSN gEqp 3 == closureScan gEqp 3
#guard indexedClosureSN gInt 3 == closureScan gInt 3
#guard indexedClosureSN gUni 3 == closureScan gUni 3
#guard indexedClosureSN gOo 2 == closureScan gOo 2
#guard indexedClosureSN gOoPrefix 2 == closureScan gOoPrefix 2
#guard indexedClosureSN gOoCycle 2 == closureScan gOoCycle 2
#guard indexedClosureSN gSvf 3 == closureScan gSvf 3
#guard indexedClosureSN gAvf 3 == closureScan gAvf 3
#guard indexedClosureSN gHv 3 == closureScan gHv 3
#guard indexedClosureSN gSco 4 == closureScan gSco 4
#guard indexedClosureSN gEqc 3 == closureScan gEqc 3
#guard indexedClosureSN gCls 3 == closureScan gCls 3
#guard indexedClosureSN gDomProp 3 == closureScan gDomProp 3
#guard indexedClosureSN gRngProp 3 == closureScan gRngProp 3
#guard indexedClosureSN gDw 3 == closureScan gDw 3
#guard indexedClosureSN [] 3 == closureScan [] 3
#guard indexedClosureSN (gSco ++ gSco) 4 == closureScan (gSco ++ gSco) 4
#guard indexedClosureSN gSympLate 6 == closureScan gSympLate 6
#guard indexedClosureSN gChainLate 6 == closureScan gChainLate 6
#guard indexedClosureSN gIntLate 6 == closureScan gIntLate 6
-- Each late fixture takes at least two rounds and derives its triple.
#guard memB (closureScan gSympLate 6) ⟨S iY, pP, O iX⟩
#guard !memB (closureScan gSympLate 1) ⟨S iY, pP, O iX⟩
#guard memB (closureScan gChainLate 6) ⟨S iX, pP, O iZ⟩
#guard !memB (closureScan gChainLate 1) ⟨S iX, pP, O iZ⟩
#guard memB (closureScan gIntLate 6) ⟨S iX, rdfType, O cD⟩
#guard !memB (closureScan gIntLate 1) ⟨S iX, rdfType, O cD⟩
-- Teeth: without the terms at old driving triples, each is missed.
#guard !memB (noOld gSympLate 6) ⟨S iY, pP, O iX⟩
#guard !memB (noOld gChainLate 6) ⟨S iX, pP, O iZ⟩
#guard !memB (noOld gIntLate 6) ⟨S iX, rdfType, O cD⟩
-- The semi-naive round emits fewer conclusions than the naive round once
-- the delta is a strict part of the input (the second round of gSco).
#guard
  let i1 := stepI (Index.ofGraph gSco)
  let n0 := gSco.length
  let sD := Store.ofIndex (Index.ofGraph (i1.toGraph.drop n0))
  (stepConclusionsSN (Store.ofIndex i1) sD n0).length <
    (stepConclusionsS (Store.ofIndex i1)).length

/-! ## The three sound extension rows

Each family asserts BOTH a graph the row fires on AND the nearest graph
it must NOT fire on, per the `measuring-inference` discipline: a clash
row that fires on everything passes every positive check ever written.
The negative half is what makes the positive half evidence. -/

private def bnodeR : Subject := Subject.bnode "r"

private def litStr (v : String) : Term :=
  Term.literal ⟨{ lexicalForm := v, datatype := xsdString,
                  langTag := none, direction := none }, rfl⟩

private def litInt (v : String) : Term :=
  Term.literal ⟨{ lexicalForm := v, datatype := xsdInteger,
                  langTag := none, direction := none }, rfl⟩

-- dt-range: an xsd:integer range with an xsd:string value.
#guard detectClashExt
  [⟨S pP, rdfsRange, O xsdInteger⟩, ⟨S iX, pP, litStr "aString"⟩]
-- ... and not when the value is in the range's family.
#guard !detectClashExt
  [⟨S pP, rdfsRange, O xsdInteger⟩, ⟨S iX, pP, litInt "3"⟩]
-- ... and never inside the numeric tower, whose members OVERLAP: the
-- F* check would clash this pair, `xsdValueSpacesDisjoint` does not.
#guard !detectClashExt
  [⟨S pP, rdfsRange, O xsdNonNegativeInteger⟩,
   ⟨S iX, pP, Term.literal ⟨{ lexicalForm := "5", datatype := xsdIntIri,
                              langTag := none, direction := none }, rfl⟩⟩]
-- ... and not on the range declaration alone (no edge to violate it).
#guard !detectClashExt [⟨S pP, rdfsRange, O xsdInteger⟩]

-- bottom-prop: someValuesFrom on owl:bottomObjectProperty, with a
-- member of the restriction.
#guard detectClashExt
  [⟨bnodeR, owlOnProperty, O owlBottomObjectProperty⟩,
   ⟨bnodeR, owlSomeValuesFrom, O owlThing⟩,
   ⟨S iX, rdfType, bnodeR.toTerm⟩]
-- ... and not without a member.
#guard !detectClashExt
  [⟨bnodeR, owlOnProperty, O owlBottomObjectProperty⟩,
   ⟨bnodeR, owlSomeValuesFrom, O owlThing⟩]
-- ... and not on an ordinary property.
#guard !detectClashExt
  [⟨bnodeR, owlOnProperty, O pP⟩,
   ⟨bnodeR, owlSomeValuesFrom, O owlThing⟩,
   ⟨S iX, rdfType, bnodeR.toTerm⟩]
-- ... and not when the restriction puts NO existential obligation on
-- its members (allValuesFrom is satisfied vacuously).
#guard !detectClashExt
  [⟨bnodeR, owlOnProperty, O owlBottomObjectProperty⟩,
   ⟨bnodeR, owlAllValuesFrom, O owlThing⟩,
   ⟨S iX, rdfType, bnodeR.toTerm⟩]
-- ... and not at cardinality 0, which asserts no edge exists.
#guard !detectClashExt
  [⟨bnodeR, owlOnProperty, O owlBottomObjectProperty⟩,
   ⟨bnodeR, owlMinCardinality, Term.literal litNni0⟩,
   ⟨S iX, rdfType, bnodeR.toTerm⟩]
-- ... and it does fire at cardinality 1.
#guard detectClashExt
  [⟨bnodeR, owlOnProperty, O owlBottomDataProperty⟩,
   ⟨bnodeR, owlMinCardinality, Term.literal litNni1⟩,
   ⟨S iX, rdfType, bnodeR.toTerm⟩]

-- cls-svf-bot: someValuesFrom owl:Nothing, with a member.
#guard detectClashExt
  [⟨bnodeR, owlOnProperty, O pP⟩,
   ⟨bnodeR, owlSomeValuesFrom, O owlNothing⟩,
   ⟨S iX, rdfType, bnodeR.toTerm⟩]
-- ... and not without a member.
#guard !detectClashExt
  [⟨bnodeR, owlOnProperty, O pP⟩,
   ⟨bnodeR, owlSomeValuesFrom, O owlNothing⟩]
-- ... and not with a non-empty filler.
#guard !detectClashExt
  [⟨bnodeR, owlOnProperty, O pP⟩,
   ⟨bnodeR, owlSomeValuesFrom, O cA⟩,
   ⟨S iX, rdfType, bnodeR.toTerm⟩]

-- thing-nothing: owl:Thing equivalent to owl:Nothing, either direction.
#guard detectClashExt
  [⟨S owlThing, owlEquivalentClass, O owlNothing⟩]
#guard detectClashExt
  [⟨S owlNothing, owlEquivalentClass, O owlThing⟩]
-- ... and NOT on owl:Nothing rdfs:subClassOf owl:Thing, which the
-- closure emits for every class and which is a theorem, not a clash.
#guard !detectClashExt
  [⟨S owlNothing, rdfsSubClassOf, O owlThing⟩,
   ⟨S owlThing, rdfsSubClassOf, O owlThing⟩]
-- ... and not on an ordinary equivalence with either constant.
#guard !detectClashExt [⟨S cA, owlEquivalentClass, O owlNothing⟩]
#guard !detectClashExt [⟨S owlThing, owlEquivalentClass, O cA⟩]

-- The table decision is UNCHANGED by all three: none of these graphs
-- is an OWL 2 RL Table 8 clash.
#guard !detectClash
  [⟨S pP, rdfsRange, O xsdInteger⟩, ⟨S iX, pP, litStr "aString"⟩]
#guard !detectClash
  [⟨bnodeR, owlOnProperty, O owlBottomObjectProperty⟩,
   ⟨bnodeR, owlSomeValuesFrom, O owlThing⟩,
   ⟨S iX, rdfType, bnodeR.toTerm⟩]
#guard !detectClash
  [⟨bnodeR, owlOnProperty, O pP⟩,
   ⟨bnodeR, owlSomeValuesFrom, O owlNothing⟩,
   ⟨S iX, rdfType, bnodeR.toTerm⟩]
#guard !detectClash [⟨S owlThing, owlEquivalentClass, O owlNothing⟩]

-- `inconsistentPlus` closes first and then asks: the bottom-property
-- row needs cax-sco to have put the member into the restriction.
#guard inconsistentPlus
  [⟨bnodeR, owlOnProperty, O owlBottomObjectProperty⟩,
   ⟨bnodeR, owlSomeValuesFrom, O owlThing⟩,
   ⟨S cA, rdfsSubClassOf, bnodeR.toTerm⟩,
   ⟨S iX, rdfType, O cA⟩] 3
-- ... and the same graph without the subclass edge, whose member never
-- reaches the restriction, is not decided inconsistent.
#guard !inconsistentPlus
  [⟨bnodeR, owlOnProperty, O owlBottomObjectProperty⟩,
   ⟨bnodeR, owlSomeValuesFrom, O owlThing⟩,
   ⟨S iX, rdfType, O cA⟩] 3
-- The table-only decision does not see either.
#guard !inconsistent
  [⟨bnodeR, owlOnProperty, O owlBottomObjectProperty⟩,
   ⟨bnodeR, owlSomeValuesFrom, O owlThing⟩,
   ⟨S cA, rdfsSubClassOf, bnodeR.toTerm⟩,
   ⟨S iX, rdfType, O cA⟩] 3

-- The store and index mirrors agree with the list decision.
#guard detectClashPlusI (Index.ofGraph
  [⟨bnodeR, owlOnProperty, O pP⟩,
   ⟨bnodeR, owlSomeValuesFrom, O owlNothing⟩,
   ⟨S iX, rdfType, bnodeR.toTerm⟩]) == true
#guard detectClashPlusI (Index.ofGraph gDw) == detectClashPlus gDw
#guard detectClashPlusI (Index.ofGraph gSco) == detectClashPlus gSco

end L4Factoidal.OWL.RL
