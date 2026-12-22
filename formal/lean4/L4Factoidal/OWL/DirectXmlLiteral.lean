/-
OWL 2 Structural Specification (2012), §4.8 cites RDF Concepts (2004),
§5.1. The lexical space there already requires exclusive canonical XML.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#XML_Literals
https://www.w3.org/TR/2004/REC-rdf-concepts-20040210/#section-XMLLiteral

The predicates for XML content, UTF-8 exclusive canonicalisation with
comments and empty InclusiveNamespaces PrefixList, and namespace
conformance under arbitrary embedding are parameters. Checking these
on source documents is a separate obligation.
-/
import L4Factoidal.OWL.DirectModels

namespace L4Factoidal.OWL.DS.XmlLiteral
open L4Factoidal.RDF

structure Syntax where
  selfContainedContent : String → Prop
  exclusiveWithComments : String → Prop
  namespaceSafe : String → Prop

def Syntax.lexical (s : Syntax) (t : String) : Prop :=
  s.selfContainedContent t ∧ s.exclusiveWithComments t ∧ s.namespaceSafe t

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}

/-- A necessary consequence of the specified bijection. Only
denoting forms are compared, in the same map. -/
def Injective (D : DatatypeMap V) : Prop :=
  ∀ {s t a}, D.lexical rdfXMLLiteral s = some a → D.lexical rdfXMLLiteral t = some a → s = t

/-- The lexical and value spaces are separate sorts. The supplied
predicate on values includes Unicode strings and XML Schema values.
There are no normative constraining facets for this datatype. -/
structure Laws (s : Syntax) (other : V → Prop) (D : DatatypeMap V) : Prop where
  name : D.names rdfXMLLiteral
  domain : ∀ t, D.lexicalSpace rdfXMLLiteral t ↔ s.lexical t
  injective : Injective D
  onto : ∀ a, D.space rdfXMLLiteral a → ∃ t, D.lexical rdfXMLLiteral t = some a
  disjoint : ∀ a, D.space rdfXMLLiteral a → ¬ other a
  noFacets : ∀ f a, ¬ D.facetSpace rdfXMLLiteral f a

/-- Values of this component are tagged canonical forms, with a
different summand reserved for other values. -/
inductive Value (s : Syntax) (A : Type) where
  | xml (text : String) (ok : s.lexical text)
  | other (a : A)

noncomputable def fragment (s : Syntax) (A : Type) : DatatypeMap (Value s A) := by
  classical
  exact {
    names := (· = rdfXMLLiteral)
    space := fun d a => d = rdfXMLLiteral ∧ ∃ t h, a = .xml t h
    lexical := fun d t => if h : d = rdfXMLLiteral ∧ s.lexical t then some (.xml t h.2) else none
    facetSpace := fun _ _ _ => False
    facet := fun _ _ _ => False
    excludesLiteral := by decide
    space_name := fun h => h.1
    lexical_mem := by
      intro d t a eq
      split at eq
      · rename_i ok
        cases eq
        exact ⟨ok.1,t,ok.2,rfl⟩
      · contradiction
    facet_name := fun h => h.elim }

theorem fragment_laws (s : Syntax) (A : Type) :
    Laws s (fun a => ∃ x, a = .other x) (fragment s A) where
  name := rfl
  domain := by
    intro t
    by_cases ok : s.lexical t <;> simp [DatatypeMap.lexicalSpace,fragment,ok]
  injective := by
    intro u w a hu hw
    simp only [fragment] at hu hw
    split at hu <;> try contradiction
    split at hw <;> try contradiction
    cases hu
    cases hw
    rfl
  onto := by
    rintro a ⟨_,t,ok,rfl⟩
    exact ⟨t, by simp [fragment,ok]⟩
  disjoint := by rintro _ ⟨_,t,h,rfl⟩ ⟨_,eq⟩; contradiction
  noFacets := fun _ _ h => h

theorem literal_iff (I : Interpretation v Obj Data) (law : Injective D)
    {l r : WfLiteral} (vl : v.literals l) (vr : v.literals r)
    (hl : (literalTerm l).1 = rdfXMLLiteral) (hr : (literalTerm r).1 = rdfXMLLiteral) :
    I.literal l = I.literal r ↔ (literalTerm l).2 = (literalTerm r).2 := by
  obtain ⟨a,ha⟩ := vl
  obtain ⟨b,hb⟩ := vr
  rw [I.literal_of_value ha,I.literal_of_value hb]
  have ma := DatatypeMap.value_mem ha
  have mb := DatatypeMap.value_mem hb
  have dl := DatatypeMap.value_direction (D := D) (l := l) (by simp [ha])
  have dr := DatatypeMap.value_direction (D := D) (l := r) (by simp [hb])
  rw [DatatypeMap.value,if_pos dl,hl] at ha
  rw [DatatypeMap.value,if_pos dr,hr] at hb
  constructor
  · intro eq
    cases I.injective ma mb eq
    exact law ha hb
  · intro eq
    rw [eq] at ha
    exact congrArg I.embed (Option.some.inj (ha.symm.trans hb))

#print axioms fragment_laws
#print axioms literal_iff
end L4Factoidal.OWL.DS.XmlLiteral
