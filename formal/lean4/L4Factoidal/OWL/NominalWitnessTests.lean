/-
OWL 2 Direct Semantics. The pinned WebOnt-description-logic-909
premise has no requirement that the class called finite be inhabited.
The fixture replay checks these axioms against the actual RDF/XML.
-/
import L4Factoidal.OWL.NominalWitness
import L4Factoidal.OWL.InverseBound

namespace L4Factoidal.OWL.NominalWitness.Tests
open L4Factoidal.RDF Struct

private def base := "http://www.w3.org/2002/03owlt/description-logic/inconsistent909#"

private def iri (s : String) : WfIri :=
  ⟨base ++ s, by
    have h : ':' ∈ base.toList := by decide
    have hn : base ≠ "" := by decide
    simp [isIri, h, hn]⟩

def onlyD := iri "only-d"
def sole := Individual.named (iri "d")
def finite := iri "finite"
def sizeN := iri "cardinality-N"
def product := iri "cardinality-N-times-M"
def f := ObjPropExpr.prop (iri "f-K-to-1")
def fi := ObjPropExpr.prop (iri "invF-1-to-K")
def pi := ObjPropExpr.prop (iri "invP-1-to-N")

private def role (name inv : String) (domain range : WfIri) : List Axiom :=
  let p := ObjPropExpr.prop (iri name)
  [.declaration [] .objectProperty (iri name),
   .declaration [] .objectProperty (iri inv),
   .objectPropertyCharacteristic [] .functional p,
   .inverseObjectProperties [] p (.prop (iri inv)),
   .objectPropertyDomain [] p (.cls domain),
   .objectPropertyRange [] p (.cls range)]

private def equiv (a b : ClassExpr) : Axiom := .equivalentClasses [] [a,b]

/-- One occurrence per declaration. The XML repeats the product class.
Retain the nested equivalence between two anonymous restrictions. -/
def premise : List Axiom :=
  let five := ClassExpr.exactCard 5 (.prop (iri "invR-N-times-M-to-1")) none
  role "p-N-to-1" "invP-1-to-N" sizeN finite ++
  role "q-M-to-1" "invQ-1-to-M" product sizeN ++
  role "r-N-times-M-to-1" "invR-N-times-M-to-1" product finite ++
  role "f-K-to-1" "invF-1-to-K" finite onlyD ++
  [onlyD, finite, sizeN, product].map (.declaration [] .cls ·) ++
  [.classAssertion [] (.cls DS.thing) sole,
   equiv (.cls onlyD) (.oneOf [sole]),
   equiv (.cls onlyD) (.maxCard 1000000000 fi none),
   equiv (.cls finite) (.exactCard 2 pi none),
   equiv (.cls finite) five,
   equiv five (.someValuesFrom f (.cls onlyD)),
   equiv (.cls sizeN) (.someValuesFrom (.prop (iri "p-N-to-1")) (.cls finite)),
   equiv (.cls sizeN) (.exactCard 3 (.prop (iri "invQ-1-to-M")) none),
   equiv (.cls product) (.someValuesFrom (.prop (iri "q-M-to-1")) (.cls sizeN)),
   equiv (.cls product) (.someValuesFrom (.prop (iri "r-N-times-M-to-1")) (.cls finite))]

variable {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)

theorem consistent : DS.Satisfiable v (fun a => a ∈ premise) :=
  sound v [onlyD] (by decide +kernel)

/-- Every model of this axiom set has exactly one object. No assumption
about the cardinality of the data domain or the available names is needed. -/
theorem singleton {Obj Data : Type} (I : DS.Interpretation v Obj Data)
    (h : I.Model (fun a => a ∈ premise)) : Subsingleton Obj := by
  apply I.model_inverseBound_singleton h
    (p := f) (q := fi) (c := .cls onlyD) (d := sole)
    (α := []) (β := []) (γ := []) (δ := []) (k := 1000000000) (filler := none)
  all_goals simp [premise, role, equiv, f, fi]

/-- Stronger than observing an empty class in one proposed model.
Any instance of finite would require two distinct objects, but the
nominal and inverse maximum force every object to denote d. -/
theorem finite_uninhabited :
    ¬ DS.ClassSatisfiable v (fun a => a ∈ premise) (.cls finite) := by
  apply DS.inverseBound_class_unsatisfiable v
    (p := f) (q := fi) (c := .cls onlyD) (d := sole)
    (α := []) (β := []) (γ := []) (δ := []) (ε := [])
    (k := 1000000000) (filler := none) (n := 2) (r := pi) (filter := none)
  all_goals simp [premise, role, equiv, f, fi, pi]

#guard premise.length == 38
#guard check [onlyD] premise
#guard check [onlyD] (premise.reverse ++ premise)
#guard !check [] premise
#guard !check [onlyD, finite] premise
#guard !check [onlyD] (.classAssertion [] (.cls finite) sole :: premise)
#guard !check [onlyD] [.classAssertion [] (.exactCard 2 pi none) sole]
#guard !check [onlyD] [.objectPropertyDomain [] (.prop DS.topObject) (.cls finite)]
#guard !check [DS.nothing] [.classAssertion [] (.cls DS.nothing) sole]
#guard !check [onlyD] [.differentIndividuals [] [sole, .anon "other"]]

#print axioms singleton
#print axioms consistent
#print axioms finite_uninhabited

end L4Factoidal.OWL.NominalWitness.Tests
