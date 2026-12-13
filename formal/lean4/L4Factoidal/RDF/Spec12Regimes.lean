/-
RDF 1.2 Semantics §§7–9, W3C Candidate Recommendation Draft, 10 December 2026.
https://www.w3.org/TR/2026/CRD-rdf12-semantics-20261210/

Conditions on interpretations. These definitions do not depend on a
closure, term matcher, datatype detector or chosen set of container IRIs.
-/
import L4Factoidal.RDF.Spec12Typing
import L4Factoidal.RDF.VocabularyAxioms
import L4Factoidal.RDF.ContainerMembership

namespace L4Factoidal.RDF.Spec12
open L4Factoidal.RDFS

/-- §7. Fix the datatype identities, lexical maps and value spaces across
interpretations. The supplier must give the specified mappings for the
recognised names. They can overlap. In particular language and directional
language values are pairs and triples using canonical language tags. -/
structure DatatypeMap where
  Value : Type
  recognises : WfIri → Prop
  designation : WfIri → Value
  lexical : WfLiteral → Option Value
  space : WfIri → Value → Prop
  mapsTo : ∀ l v, lexical l = some v → space l.val.datatype v

/-- §7.1. A failed recognised lexical mapping leaves IL undefined.
Names for unrecognised datatypes place no constraint on IL here. -/
structure DModel (D : DatatypeMap) extends Model where
  embed : D.Value → Carrier
  inject : ∀ ⦃x y⦄, embed x = embed y → x = y
  resourceValue : ∀ v, IR (embed v)
  identifies : ∀ d, D.recognises d → d ≠ rdfLangString → d ≠ rdfDirLangString →
    IS d = embed (D.designation d)
  denotes : ∀ l : WfLiteral, D.recognises l.val.datatype →
    IL l = (D.lexical l).map embed

variable {D : DatatypeMap}

def TypeOf (i : DModel D) (x : i.Carrier) (c : WfIri) : Prop :=
  i.IEXT (i.IS rdfType) x (i.IS c)

/-- §8. Propertyhood and datatype membership are biconditionals.
The first nine rows and the unbounded container family are separate. -/
structure Rdf (i : DModel D) : Prop where
  string : D.recognises xsdString
  lang : D.recognises rdfLangString
  dirLang : D.recognises rdfDirLangString
  property : ∀ x, i.IP x ↔ TypeOf i x rdfProperty
  typing : ∀ d, D.recognises d → ∀ x, TypeOf i x d ↔
    ∃ v, D.space d v ∧ i.embed v = x
  axioms : ∀ a, ∀ t ∈ GraphDen.ofList rdfAxiomaticTriples, Holds i.toModel a t
  container : ∀ p, IsRdfMemberIri p → TypeOf i (i.IS p) rdfProperty

/-- §9. The prose defines the extension of rdfs:Proposition as *exactly*
IPR. The forward typing rule in the table needs only one direction.
The constraint on recognised language classes uses the supplied language
value spaces in Rdf.typing. -/
structure Rdfs (i : DModel D) : Prop extends Rdf i where
  resource : ∀ x, TypeOf i x rdfsResource ↔ i.IR x
  datatype : ∀ d, D.recognises d → TypeOf i (i.IS d) rdfsDatatype
  domain : ∀ p c x y, i.IEXT (i.IS rdfsDomain) p c → i.IEXT p x y → i.IEXT (i.IS rdfType) x c
  range : ∀ p c x y, i.IEXT (i.IS rdfsRange) p c → i.IEXT p x y → i.IEXT (i.IS rdfType) y c
  subPropRefl : ∀ p, i.IP p → i.IEXT (i.IS rdfsSubPropertyOf) p p
  subPropTrans : ∀ p q r, i.IEXT (i.IS rdfsSubPropertyOf) p q →
    i.IEXT (i.IS rdfsSubPropertyOf) q r → i.IEXT (i.IS rdfsSubPropertyOf) p r
  subProp : ∀ p q, i.IEXT (i.IS rdfsSubPropertyOf) p q →
    i.IP p ∧ i.IP q ∧ ∀ x y, i.IEXT p x y → i.IEXT q x y
  classResource : ∀ c, TypeOf i c rdfsClass →
    i.IEXT (i.IS rdfsSubClassOf) c (i.IS rdfsResource)
  subClassRefl : ∀ c, TypeOf i c rdfsClass → i.IEXT (i.IS rdfsSubClassOf) c c
  subClassTrans : ∀ c d e, i.IEXT (i.IS rdfsSubClassOf) c d →
    i.IEXT (i.IS rdfsSubClassOf) d e → i.IEXT (i.IS rdfsSubClassOf) c e
  subClass : ∀ c d, i.IEXT (i.IS rdfsSubClassOf) c d →
    TypeOf i c rdfsClass ∧ TypeOf i d rdfsClass ∧
    ∀ x, i.IEXT (i.IS rdfType) x c → i.IEXT (i.IS rdfType) x d
  member : ∀ p, TypeOf i p rdfsContainerMembershipProperty →
    i.IEXT (i.IS rdfsSubPropertyOf) p (i.IS rdfsMember)
  literal : ∀ c, TypeOf i c rdfsDatatype →
    i.IEXT (i.IS rdfsSubClassOf) c (i.IS rdfsLiteral)
  propositionType : ∀ x, TypeOf i x rdfsProposition ↔ Proposition i.toModel x
  schema : ∀ a, ∀ t ∈ GraphDen.ofList rdfsAxiomaticTriples, Holds i.toModel a t
  members : ∀ p, IsRdfMemberIri p →
    TypeOf i (i.IS p) rdfsContainerMembershipProperty ∧
    i.IEXT (i.IS rdfsDomain) (i.IS p) (i.IS rdfsResource) ∧
    i.IEXT (i.IS rdfsRange) (i.IS p) (i.IS rdfsResource)

def EntailsUnder (D : DatatypeMap) (cond : DModel D → Prop) (g h : GraphDen) : Prop :=
  ∀ i, cond i → Satisfies i.toModel g → Satisfies i.toModel h

/-- The hypotheses needed to introduce a witness for a literal are
consequences of the separately fixed map and the RDF conditions. -/
theorem Rdf.rdfD1 {i : DModel D} (hi : Rdf i) (l : WfLiteral) (x : i.Carrier)
    (known : D.recognises l.val.datatype) (den : i.IL l = some x) :
    TypeOf i x l.val.datatype := by
  rw [i.denotes l known, Option.map_eq_some_iff] at den
  obtain ⟨v, hv, rfl⟩ := den
  exact (hi.typing _ known _).mpr ⟨v, D.mapsTo l _ hv, rfl⟩

theorem Rdf.typeProperty {i : DModel D} (hi : Rdf i) : i.IP (i.IS rdfType) := by
  have h := hi.axioms (fun _ => ⟨i.witness, i.inhabited⟩)
    ⟨.iri rdfType, rdfType, .iri rdfProperty⟩ List.mem_cons_self
  obtain ⟨_, _, ext⟩ := h
  exact (i.extension ext).2.1

theorem Rdf.witnessTyping {i : DModel D} (hi : Rdf i) {K : WfIri → Prop}
    (known : ∀ d, K d → D.recognises d) : Typing i.toModel K false :=
  ⟨fun l x h => hi.rdfD1 l x (known _ h), hi.typeProperty, fun h => nomatch h⟩

theorem Rdfs.witnessTyping {i : DModel D} (hi : Rdfs i) {K : WfIri → Prop}
    (known : ∀ d, K d → D.recognises d) : Typing i.toModel K true :=
  ⟨fun l x h => hi.toRdf.rdfD1 l x (known _ h), hi.toRdf.typeProperty,
   fun _ v => (hi.propositionType v).mpr⟩

#print axioms Rdf.witnessTyping
#print axioms Rdfs.witnessTyping

end L4Factoidal.RDF.Spec12
