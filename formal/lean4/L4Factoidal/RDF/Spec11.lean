/-
RDF 1.1 Semantics, 25 February 2014, §§7–9.
https://www.w3.org/TR/2014/REC-rdf11-mt-20140225/

A specification over the RDF 1.1 fragment of the shared abstract syntax.
No closure, matcher, datatype detector or fuel. A concrete datatype map
is supplied by the caller. Its lexical maps must implement the designated
datatypes (Concepts §5). Spec11Examples instantiates a small map and
Spec11Refinement relates some of the executable operations to these clauses.

The older RdfConditions and RdfsConditions are rule-specific hypotheses.
Their mixed-edition axiom tables and totalised literal semantics do not
suffice to define entailment recognising D.
-/
import L4Factoidal.RDF.Interpretation
import L4Factoidal.RDF.ContainerMembership
import L4Factoidal.RDF.VocabularyAxioms

namespace L4Factoidal.RDF.Spec11
open L4Factoidal.RDFS

/-- §7. Values share one carrier. Two datatypes may have overlapping
ranges. A language-tagged value uses the whole literal as its key.
The map is external to an interpretation, fixed across all models. -/
structure DatatypeMap where
  Value : Type
  recognises : WfIri → Prop
  /-- Identity of the datatype identified by each recognised IRI.
  Aliases may designate the same datatype. -/
  designation : WfIri → Value
  lexical : WfLiteral → Option Value
  space : WfIri → Value → Prop
  mapsTo : ∀ (l : WfLiteral) v, l.val.direction = none → lexical l = some v → space l.val.datatype v

/-- Concepts §5 does not require lexical-to-value mappings to be onto. -/
abbrev InSpace (D : DatatypeMap) := D.space

/-- §7.1. Embed values into IR without identifying distinct values. An
unrecognised literal keeps its unconstrained denotation. The filler for
an ill-typed literal is unobservable by the truth clause below. -/
structure DModel (D : DatatypeMap) extends Interp where
  embed : D.Value → idom
  injective : ∀ ⦃x y⦄, embed x = embed y → x = y
  identifies : ∀ d, D.recognises d → d ≠ rdfLangString → iIri d = embed (D.designation d)
  denotes : ∀ (l : WfLiteral) v, D.recognises l.val.datatype →
    D.lexical l = some v → iLit l = embed v

def Defined (D : DatatypeMap) : Term → Prop
  | .literal l => D.recognises l.val.datatype → ∃ v, D.lexical l = some v
  | .tripleTerm .. => False
  | _ => True

/-- RDF 1.1 Concepts §3. Subjects and predicates already have their
own sorts. Exclude the two RDF 1.2 additions in object position. -/
def Term11 : Term → Prop
  | .tripleTerm .. => False
  | .literal l => l.val.direction = none
  | _ => True

abbrev Graph11 := {g : GraphDen // ∀ t ∈ g, Term11 t.o}

/-- §§5,7. Undefined terms make their triple false. Quantify the
assignment once per graph. The API domain is the RDF 1.1 syntax. -/
def TrueIn {D : DatatypeMap} (i : DModel D) (g : Graph11) : Prop :=
  ∃ a : BnodeAssignment i.idom, ∀ t ∈ g.val,
    Defined D t.o ∧ TripleHolds i.toInterp a t

def TypeOf {D : DatatypeMap} (i : DModel D) (x : i.idom) (c : WfIri) : Prop :=
  icext i.toInterp x (i.iIri c)

/-- §8. IP is defined by the extension of rdf:Property. An empty
property extension does not imply that a resource is not a property.
The finite property names and the infinite container family are separate. -/
structure Rdf {D : DatatypeMap} (i : DModel D) : Prop where
  string : D.recognises xsdString
  lang : D.recognises rdfLangString
  property : ∀ p x y, i.iext p x y → TypeOf i p rdfProperty
  typing : ∀ d, D.recognises d → ∀ x, TypeOf i x d ↔
    ∃ v, InSpace D d v ∧ i.embed v = x
  properties : ∀ p ∈ [rdfType, rdfSubject, rdfPredicate, rdfObject, rdfFirst, rdfRest, rdfValue],
    TypeOf i (i.iIri p) rdfProperty
  nilList : TypeOf i (i.iIri rdfNil) rdfList
  container : ∀ p, IsRdfMemberIri p → TypeOf i (i.iIri p) rdfProperty

/-- The finite §9 table shared with 1.2, omitting exactly the 1.2
additions about rdf:reifies and rdfs:Proposition. -/
def schemaRows : List Triple :=
  rdfsAxiomaticTriples.filter fun t =>
    t.s != .iri rdfReifies && t.s != .iri rdfsProposition

def schemaAxioms : GraphDen := .ofList schemaRows

/-- §9. IC and IP are class extensions. Only the recognised value
spaces impose biconditionals. Subclass and subproperty impose inclusion. -/
structure Rdfs {D : DatatypeMap} (i : DModel D) : Prop extends Rdf i where
  resource : ∀ x, TypeOf i x rdfsResource
  datatype : ∀ d, D.recognises d → TypeOf i (i.iIri d) rdfsDatatype
  domain : ∀ p c x y, i.iext (i.iIri rdfsDomain) p c → i.iext p x y → icext i.toInterp x c
  range : ∀ p c x y, i.iext (i.iIri rdfsRange) p c → i.iext p x y → icext i.toInterp y c
  subPropRefl : ∀ p, TypeOf i p rdfProperty → i.iext (i.iIri rdfsSubPropertyOf) p p
  subPropTrans : ∀ p q r, i.iext (i.iIri rdfsSubPropertyOf) p q →
    i.iext (i.iIri rdfsSubPropertyOf) q r → i.iext (i.iIri rdfsSubPropertyOf) p r
  subProp : ∀ p q, i.iext (i.iIri rdfsSubPropertyOf) p q →
    TypeOf i p rdfProperty ∧ TypeOf i q rdfProperty ∧ ∀ x y, i.iext p x y → i.iext q x y
  classResource : ∀ c, TypeOf i c rdfsClass →
    i.iext (i.iIri rdfsSubClassOf) c (i.iIri rdfsResource)
  subClassRefl : ∀ c, TypeOf i c rdfsClass → i.iext (i.iIri rdfsSubClassOf) c c
  subClassTrans : ∀ c d e, i.iext (i.iIri rdfsSubClassOf) c d →
    i.iext (i.iIri rdfsSubClassOf) d e → i.iext (i.iIri rdfsSubClassOf) c e
  subClass : ∀ c d, i.iext (i.iIri rdfsSubClassOf) c d →
    TypeOf i c rdfsClass ∧ TypeOf i d rdfsClass ∧
    ∀ x, icext i.toInterp x c → icext i.toInterp x d
  member : ∀ p, TypeOf i p rdfsContainerMembershipProperty →
    i.iext (i.iIri rdfsSubPropertyOf) p (i.iIri rdfsMember)
  literal : ∀ c, TypeOf i c rdfsDatatype →
    i.iext (i.iIri rdfsSubClassOf) c (i.iIri rdfsLiteral)
  finite : ∀ a, GraphDen.HoldsAll i.toInterp a schemaAxioms
  members : ∀ p, IsRdfMemberIri p →
    TypeOf i (i.iIri p) rdfsContainerMembershipProperty ∧
    i.iext (i.iIri rdfsDomain) (i.iIri p) (i.iIri rdfsResource) ∧
    i.iext (i.iIri rdfsRange) (i.iIri p) (i.iIri rdfsResource)

def Entails (D : DatatypeMap) (conditions : DModel D → Prop) (g h : Graph11) : Prop :=
  ∀ i, conditions i → TrueIn i g → TrueIn i h

end L4Factoidal.RDF.Spec11
