/-
Atomic Direct Semantics over sets of RDF triples, with a common blank-node
scope. RDF 1.1 Concepts §3, OWL 2 Mapping to RDF Graphs Tables 7, 13 and 16,
OWL 2 Direct Semantics §1, Tables 4, 5, 6 and 10, and §2.5.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

The logical reading below has the scope of AtomicDirect, including its
relaxations for object restrictions. Declarations and annotations have
no logical effect. Admission is a separate requirement on every definite
answer. A satisfiable set of logical clauses alone cannot certify that an
arbitrary input is a supported OWL ontology.
-/
import L4Factoidal.RDF.GraphDenotation
import L4Factoidal.OWL.DirectSpec

/- This module describes the project's restricted RDF mapping.
The ontology semantics lives in DirectSpec and does not import the
mapping. In particular, this reading allows a restriction without a type
triple or object property declaration. It does not define OWL 2 DL
document membership. See https://github.com/danbri/factoidal/issues/761. -/
namespace L4Factoidal.OWL.AtomicDirect

open L4Factoidal.RDF

def rdfType : WfIri := ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#type", rfl⟩
def equivalentClass : WfIri := ⟨"http://www.w3.org/2002/07/owl#equivalentClass", rfl⟩
def subClassOf : WfIri := ⟨"http://www.w3.org/2000/01/rdf-schema#subClassOf", rfl⟩
def domain : WfIri := ⟨"http://www.w3.org/2000/01/rdf-schema#domain", rfl⟩
def range : WfIri := ⟨"http://www.w3.org/2000/01/rdf-schema#range", rfl⟩
def owlClass : WfIri := ⟨"http://www.w3.org/2002/07/owl#Class", rfl⟩
def owlThing : WfIri := ⟨"http://www.w3.org/2002/07/owl#Thing", rfl⟩
def owlNothing : WfIri := ⟨"http://www.w3.org/2002/07/owl#Nothing", rfl⟩
def owlOntology : WfIri := ⟨"http://www.w3.org/2002/07/owl#Ontology", rfl⟩
def owlNamedIndividual : WfIri := ⟨"http://www.w3.org/2002/07/owl#NamedIndividual", rfl⟩
def owlAnnotationProperty : WfIri := ⟨"http://www.w3.org/2002/07/owl#AnnotationProperty", rfl⟩
def sameAs : WfIri := ⟨"http://www.w3.org/2002/07/owl#sameAs", rfl⟩
def differentFrom : WfIri := ⟨"http://www.w3.org/2002/07/owl#differentFrom", rfl⟩
def owlRestriction : WfIri := ⟨"http://www.w3.org/2002/07/owl#Restriction", rfl⟩
def owlObjectProperty : WfIri := ⟨"http://www.w3.org/2002/07/owl#ObjectProperty", rfl⟩
def onProperty : WfIri := ⟨"http://www.w3.org/2002/07/owl#onProperty", rfl⟩
def someValuesFrom : WfIri := ⟨"http://www.w3.org/2002/07/owl#someValuesFrom", rfl⟩
def owlTransitiveProperty : WfIri := ⟨"http://www.w3.org/2002/07/owl#TransitiveProperty", rfl⟩
def owlAxiom : WfIri := ⟨"http://www.w3.org/2002/07/owl#Axiom", rfl⟩
def annotatedSource : WfIri := ⟨"http://www.w3.org/2002/07/owl#annotatedSource", rfl⟩
def annotatedProperty : WfIri := ⟨"http://www.w3.org/2002/07/owl#annotatedProperty", rfl⟩
def annotatedTarget : WfIri := ⟨"http://www.w3.org/2002/07/owl#annotatedTarget", rfl⟩
def owlVersionIRI : WfIri := ⟨"http://www.w3.org/2002/07/owl#versionIRI", rfl⟩
def subPropertyOf : WfIri := ⟨"http://www.w3.org/2000/01/rdf-schema#subPropertyOf", rfl⟩

def reserved (name : WfIri) : Bool :=
  name.val.startsWith "http://www.w3.org/2002/07/owl#" ||
  name.val.startsWith "http://www.w3.org/1999/02/22-rdf-syntax-ns#" ||
  name.val.startsWith "http://www.w3.org/2000/01/rdf-schema#" ||
  name.val.startsWith "http://www.w3.org/2001/XMLSchema#"

inductive AtomicClass where
  | named (name : String)
  | thing
  | nothing
  deriving Repr, DecidableEq

/-- An independent name-to-class mapping relation; user prefixes have no special meaning. -/
inductive MapsClass : WfIri → AtomicClass → Prop where
  | thing : MapsClass owlThing .thing
  | nothing : MapsClass owlNothing .nothing
  | named (name : WfIri) (ordinary : reserved name = false) : MapsClass name (.named name.val)

inductive Axiom where
  | noEffect
  | subClass (left right : AtomicClass)
  | classAssertion (individual : String) (className : AtomicClass)
  | same (left right : String)
  | different (left right : String)
  /-- `SubClassOf(left ObjectSomeValuesFrom(role filler))`. -/
  | subClassSome (left : AtomicClass) (role : String) (filler : AtomicClass)
  /-- `ClassAssertion(ObjectSomeValuesFrom(role filler) individual)`. -/
  | assertSome (individual : String) (role : String) (filler : AtomicClass)
  /-- `TransitiveObjectProperty(role)`. -/
  | transitive (role : String)
  | equivalent (left right : AtomicClass)
  deriving Repr, DecidableEq

/-- Logical interpretation of structural axioms, independently of their compilation. -/
def classHolds {δ : Type} (interpretation : Interp δ) : AtomicClass → δ → Prop
  | .named name, element => interpretation.concept name element
  | .thing, _ => True
  | .nothing, _ => False

def axiomHolds {δ : Type} (interpretation : Interp δ) (assignment : Ind → δ) : Axiom → Prop
  | .noEffect => True
  | .equivalent left right => ∀ element,
      classHolds interpretation left element ↔ classHolds interpretation right element
  | .subClass left right => ∀ element,
      classHolds interpretation left element → classHolds interpretation right element
  | .classAssertion individual className => classHolds interpretation className (assignment individual)
  | .same left right => assignment left = assignment right
  | .different left right => assignment left ≠ assignment right
  | .subClassSome left role filler => ∀ element,
      classHolds interpretation left element →
        ∃ successor, interpretation.role role element successor ∧
          classHolds interpretation filler successor
  | .assertSome individual role filler =>
      ∃ successor, interpretation.role role (assignment individual) successor ∧
        classHolds interpretation filler successor
  | .transitive role => ∀ x y z,
      interpretation.role role x y → interpretation.role role y z → interpretation.role role x z

/-- OWL 2 Direct Semantics, Table 5. Equality of two class extensions is
equivalent to mutual inclusion, independent of any reasoning algorithm. -/
theorem equivalent_iff {δ : Type} {I : Interp δ} {σ : Ind → δ} {l r : AtomicClass} :
    axiomHolds I σ (.equivalent l r) ↔
      axiomHolds I σ (.subClass l r) ∧ axiomHolds I σ (.subClass r l) :=
  ⟨fun h => ⟨fun x => (h x).mp, fun x => (h x).mpr⟩, fun h x => ⟨h.1 x, h.2 x⟩⟩

def AtomicClass.asConcept : AtomicClass → Concept
  | .named name => .atom name
  | .thing => .top
  | .nothing => .bot

/-- Forget declarations and annotations when forming the set of logical axioms. -/
def Axiom.logical : Axiom → Option Direct.Axiom
  | .noEffect => none
  | .subClass l r => some (.subClass l.asConcept r.asConcept)
  | .equivalent l r => some (.equivalent l.asConcept r.asConcept)
  | .classAssertion i c => some (.classAssertion i c.asConcept)
  | .same i j => some (.same i j)
  | .different i j => some (.different i j)
  | .subClassSome l r c => some (.subClass l.asConcept (.ex r c.asConcept))
  | .assertSome i r c => some (.classAssertion i (.ex r c.asConcept))
  | .transitive r => some (.transitive r)

theorem classHolds_iff_extension {δ : Type} (I : Interp δ) (c : AtomicClass) (x : δ) :
    classHolds I c x ↔ Direct.extension I c.asConcept x := by
  cases c <;> rfl

theorem axiomHolds_iff_direct {δ : Type} (I : Interp δ) (σ : Ind → δ) (a : Axiom) :
    axiomHolds I σ a ↔ ∀ b, a.logical = some b → Direct.holds I σ b := by
  cases a <;> simp [axiomHolds, Axiom.logical, Direct.holds, Direct.extension,
    classHolds_iff_extension]

end L4Factoidal.OWL.AtomicDirect

namespace L4Factoidal.OWL.AtomicGraph

open L4Factoidal.RDF AtomicDirect

/-- Each restriction uses the same node for the two supporting triples.
In an admitted input each of the two properties has a unique value. -/
inductive Logical (g : GraphDen) : Axiom → Prop where
  | equivalent {l r : WfIri} {a b : AtomicClass}
      (edge : ⟨.iri l, equivalentClass, .iri r⟩ ∈ g)
      (left : MapsClass l a) (right : MapsClass r b) : Logical g (.equivalent a b)
  | subClass {l r : WfIri} {a b : AtomicClass}
      (edge : ⟨.iri l, subClassOf, .iri r⟩ ∈ g)
      (left : MapsClass l a) (right : MapsClass r b) : Logical g (.subClass a b)
  | classAssertion {i c : WfIri} {a : AtomicClass}
      (edge : ⟨.iri i, rdfType, .iri c⟩ ∈ g)
      (ordinary : reserved i = false) (mapped : MapsClass c a) :
      Logical g (.classAssertion i.val a)
  | same {i j : WfIri} (edge : ⟨.iri i, sameAs, .iri j⟩ ∈ g)
      (left : reserved i = false) (right : reserved j = false) :
      Logical g (.same i.val j.val)
  | different {i j : WfIri} (edge : ⟨.iri i, differentFrom, .iri j⟩ ∈ g)
      (left : reserved i = false) (right : reserved j = false) :
      Logical g (.different i.val j.val)
  | subClassSome {l p c : WfIri} {x : BNodeId} {a b : AtomicClass}
      (edge : ⟨.iri l, subClassOf, .bnode x⟩ ∈ g)
      (left : MapsClass l a) (ordinary : reserved p = false)
      (property : ⟨.bnode x, onProperty, .iri p⟩ ∈ g)
      (filler : ⟨.bnode x, someValuesFrom, .iri c⟩ ∈ g)
      (right : MapsClass c b) : Logical g (.subClassSome a p.val b)
  | assertSome {i p c : WfIri} {x : BNodeId} {a : AtomicClass}
      (edge : ⟨.iri i, rdfType, .bnode x⟩ ∈ g)
      (individual : reserved i = false) (ordinary : reserved p = false)
      (property : ⟨.bnode x, onProperty, .iri p⟩ ∈ g)
      (filler : ⟨.bnode x, someValuesFrom, .iri c⟩ ∈ g)
      (right : MapsClass c a) : Logical g (.assertSome i.val p.val a)
  | transitive {p : WfIri} (edge : ⟨.iri p, rdfType, .iri owlTransitiveProperty⟩ ∈ g)
      (ordinary : reserved p = false) : Logical g (.transitive p.val)

def Model {δ : Type} (I : Interp δ) (σ : Ind → δ) (g : GraphDen) : Prop :=
  ∀ ax, Logical g ax → axiomHolds I σ ax

def Satisfiable (g : GraphDen) : Prop :=
  ∃ (δ : Type) (I : Interp δ) (σ : Ind → δ), Model I σ g

def Entails (g h : GraphDen) : Prop :=
  ∀ (δ : Type) (I : Interp δ) (σ : Ind → δ), Model I σ g → Model I σ h

/-- The project-specific reading of a set of RDF triples as an ontology.
This construction has no list enumeration, parser or admission check. -/
def ontology (g : GraphDen) : Direct.Ontology :=
  fun b => ∃ a, Logical g a ∧ a.logical = some b

theorem model_iff_direct {δ : Type} (I : Interp δ) (σ : Ind → δ) (g : GraphDen) :
    Model I σ g ↔ Direct.Model I σ (ontology g) := by
  constructor
  · rintro h b ⟨a, ha, hb⟩
    exact (axiomHolds_iff_direct I σ a).mp (h a ha) b hb
  · intro h a ha
    exact (axiomHolds_iff_direct I σ a).mpr fun b hb => h b ⟨a, ha, hb⟩

theorem satisfiable_iff_direct (g : GraphDen) :
    Satisfiable g ↔ Direct.Satisfiable (ontology g) := by
  simp only [Satisfiable, Direct.Satisfiable, model_iff_direct]

theorem entails_iff_direct (g h : GraphDen) :
    Entails g h ↔ Direct.Entails (ontology g) (ontology h) := by
  simp only [Entails, Direct.Entails, model_iff_direct]

#print axioms model_iff_direct
#print axioms satisfiable_iff_direct
#print axioms entails_iff_direct

end L4Factoidal.OWL.AtomicGraph
