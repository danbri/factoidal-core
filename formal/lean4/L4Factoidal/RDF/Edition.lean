/-
RDF 1.1 Semantics §§8–9, 25 February 2014.
https://www.w3.org/TR/2014/REC-rdf11-mt-20140225/
RDF 1.2 Semantics §§8–9, Candidate Recommendation Draft, 10 December 2026.
https://www.w3.org/TR/2026/CRD-rdf12-semantics-20261210/

Edition selection for the executable entailment path. Select the
axioms *before* inference, since even a query mentioning no reserved
vocabulary may observe a consequence of an extra axiom. Explicit uses
of later vocabulary in earlier graphs are ordinary RDF assertions.
-/
import L4Factoidal.RDF.Entailment
import L4Factoidal.RDF.Rdf11Terms

namespace L4Factoidal.RDF
open L4Factoidal.RDFS

inductive Edition where
  | v11 | v12
  deriving DecidableEq, Repr

namespace Edition

/-- RDF and RDFS interpretations require the language and string
datatypes for their edition. For simple and D keep the caller's map. -/
def datatypes (ed : Edition) (r : Regime) (D : List WfIri) : List WfIri :=
  match r with
  | .simple | .d => D
  | .rdf | .rdfs | .rdfsPlus =>
    let base := withMinimalD D
    if ed == .v12 && !base.contains rdfDirLangString then base ++ [rdfDirLangString]
    else base

/-- Filter only the fixed part of the table. The variable rows are
generated independently for the actual vocabulary and datatype map. -/
def rdfSeeds11 (cmps : List WfIri) : Graph :=
  (RDFS.rdfAxiomaticTriples []).filter (fun t => t.s != .iri rdfReifies) ++
  cmps.map (fun c => iriTriple c rdfType rdfProperty)

def schemaSeeds11 : Graph :=
  rdfsAxiomaticTriplesFixed.filter fun t =>
    t.s != .iri rdfReifies && t.s != .iri rdfsProposition

def rdfsSeeds11 (D cmps : List WfIri) : Graph :=
  rdfSeeds11 cmps ++ schemaSeeds11 ++ rdfsContainerAxioms cmps ++ datatypeAxioms D

def rdfClosure11 (cmps : List WfIri) (g : Graph) : Graph :=
  let seeded := addAll g (rdfSeeds11 cmps)
  addAll seeded (seeded.flatMap rdfD2For)

def rdfsClosure11 (D cmps : List WfIri) (g : Graph) : Graph :=
  let seeded := addAll g (rdfsSeeds11 D cmps)
  fullClosureLoop seeded (fullClosureFuelBound seeded)

/-- Closure without fresh blank nodes, also used for query evaluation.
The caller supplies the datatype list returned by `datatypes`.
RDFS-Plus is an extension with the selected edition's RDFS rules. -/
def closure (ed : Edition) (r : Regime) (D cmps : List WfIri) (g : Graph) : Graph :=
  match ed, r with
  | .v11, .rdf => rdfClosure11 cmps g
  | .v11, .rdfs => rdfsClosure11 D cmps g
  | .v11, .rdfsPlus => owlSameAsClosure (rdfsClosure11 D cmps g)
  | _, _ => r.closure D cmps g

/-- The RDF 1.1 RDF and RDFS regimes both use rdfD1. In particular,
the RDFS 1.2 existential rdfs14a has no RDF 1.1 counterpart. -/
def generalize (ed : Edition) (r : Regime) (D : List WfIri) (g : Graph) : Graph :=
  match ed, r with
  | .v11, .rdfs | .v11, .rdfsPlus => Regime.rdf.generalize D g
  | _, _ => r.generalize D g

/-- RDF 1.1 Semantics §7.1 requires XML 1.0 Char for xsd:string.
Test the literals of the premise with the effective datatype list.
The RDF 1.2 XML 1.1 condition belongs to the shared detector. -/
def stringClash11 (ed : Edition) (r : Regime) (D : List WfIri) (g : Graph) : Bool :=
  ed == .v11 && r != .simple && D.contains xsdString &&
    g.any (fun t => t.o.mentionedLiterals.any (fun l =>
      l.datatype == xsdString && !l.lexicalForm.toList.all L4Factoidal.XML.isXmlChar))

private def admits (ed : Edition) (g : Graph) : Bool :=
  ed == .v12 || g.isRdf11

private def subjectNames : Subject → List WfIri
  | .iri x => [x]
  | .bnode _ => []

private def termNames : Term → List WfIri
  | .iri x => [x]
  | .bnode _ => []
  | .literal l => [l.val.datatype]
  | .tripleTerm s p o => subjectNames s ++ p :: termNames o

/-- RDFS §9. An IRI denotes a resource even when it occurs only in the
conclusion (see also RDF 1.2 Semantics Appendix A). Draw a finite sample
of this infinite family for entailment only. RDF alone gives no such
meaning to rdfs:Resource. No new blank-node labels are needed. -/
def resourceSeeds (h : Graph) : Graph :=
  let names := h.flatMap fun t => subjectNames t.s ++ t.p :: termNames t.o
  names.map fun x => iriTriple x rdfType rdfsResource

def premise (r : Regime) (g h : Graph) : Graph :=
  match r with
  | .rdfs | .rdfsPlus => addAll g (resourceSeeds h)
  | _ => g

/-- A negative answer is distinct from a graph outside the selected syntax.
The existential search and inconsistency detectors retain their existing
fragment and completeness limits. -/
def entails? (ed : Edition) (r : Regime) (D : List WfIri) (g h : Graph) : Option Bool :=
  if ed.admits g && ed.admits h then
    let ds := ed.datatypes r D
    let seeded := premise r g h
    let c := ed.closure r ds (RDFS.cmpSlice (seeded ++ h)) (ed.generalize r ds seeded)
    some (ed.stringClash11 r ds g || r.inconsistent ds c ||
      entailsWith (r.literalEq ds) (r.bindable ds) c h)
  else none

def inconsistent? (ed : Edition) (r : Regime) (D : List WfIri) (g : Graph) : Option Bool :=
  if ed.admits g then
    let ds := ed.datatypes r D
    let c := ed.closure r ds (RDFS.cmpSlice g) (ed.generalize r ds g)
    some (ed.stringClash11 r ds g || r.inconsistent ds c)
  else none

theorem admitted11 (r : Regime) (D : List WfIri) (g h : Graph) :
    (entails? .v11 r D g h).isSome = true ↔ g.isRdf11 = true ∧ h.isRdf11 = true := by
  simp [entails?, admits]

private theorem stringClash12 (r : Regime) (D : List WfIri) (g : Graph) :
    stringClash11 .v12 r D g = false := by
  simp [stringClash11]

/-- RDF 1.2 uses the existing engine with the effective datatype list
 and, for RDFS, the finite sample of resource typings. -/
theorem entails12 (r : Regime) (D : List WfIri) (g h : Graph) :
    entails? .v12 r D g h = some (regimeEntails r (datatypes .v12 r D) (premise r g h) h) := by
  simp only [entails?, stringClash12, Bool.false_or]
  cases r <;> rfl

theorem inconsistent12 (r : Regime) (D : List WfIri) (g : Graph) :
    inconsistent? .v12 r D g = some (regimeInconsistent r (datatypes .v12 r D) g) := by
  simp only [inconsistent?, stringClash12, Bool.false_or]
  cases r <;> rfl

#print axioms admitted11
#print axioms entails12
#print axioms inconsistent12

end Edition
end L4Factoidal.RDF
