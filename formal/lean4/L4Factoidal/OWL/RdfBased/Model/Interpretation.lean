/-
One assignment of the RDF, RDFS and OWL vocabulary to the resources
of the candidate model for OWL 2 RDF-Based Semantics §5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Several names denote the same resource in this example. In particular,
the datatype names in Table 3.3 use a few representative extensions.
No claim about the externally specified datatype map follows.
-/
import L4Factoidal.OWL.RdfBased.Model.Edges
import L4Factoidal.OWL.RdfBased.Model.MatrixFacts
import L4Factoidal.OWL.RdfBased.SemanticTables

namespace L4Factoidal.OWL.RdfBased.Model
open L4Factoidal.RDF RL VocabularyTables

/-- A base-257 encoding of the UTF-8 bytes with an initial 1. -/
private def keyValue (bs : List UInt8) : Nat :=
  bs.foldl (fun n b => n * 257 + b.toNat) (1 : Nat)

/- Precompute the same keys for literal IRIs during elaboration.
The kernel sees natural number literals in the table. -/
local macro "iriIndex " s:str : term =>
  return Lean.Syntax.mkNumLit (toString (keyValue s.getString.toByteArray.data.toList))

private def indexed : List (Nat × Node) :=
  [
    (iriIndex "http://www.w3.org/2002/07/owl#AllDifferent", cls 4),
    (iriIndex "http://www.w3.org/2002/07/owl#AllDisjointClasses", cls 4),
    (iriIndex "http://www.w3.org/2002/07/owl#AllDisjointProperties", cls 4),
    (iriIndex "http://www.w3.org/2002/07/owl#Annotation", cls 5),
    (iriIndex "http://www.w3.org/2002/07/owl#AnnotationProperty", cls 7),
    (iriIndex "http://www.w3.org/2002/07/owl#assertionProperty", prop 23),
    (iriIndex "http://www.w3.org/2002/07/owl#AsymmetricProperty", cls 12),
    (iriIndex "http://www.w3.org/2002/07/owl#Axiom", cls 5),
    (iriIndex "http://www.w3.org/2002/07/owl#Class", cls 0),
    (iriIndex "http://www.w3.org/2002/07/owl#complementOf", prop 10),
    (iriIndex "http://www.w3.org/2002/07/owl#DataRange", cls 3),
    (iriIndex "http://www.w3.org/2002/07/owl#DatatypeProperty", cls 6),
    (iriIndex "http://www.w3.org/2002/07/owl#DeprecatedClass", cls 5),
    (iriIndex "http://www.w3.org/2002/07/owl#DeprecatedProperty", cls 5),
    (iriIndex "http://www.w3.org/2002/07/owl#differentFrom", prop 12),
    (iriIndex "http://www.w3.org/2002/07/owl#disjointUnionOf", prop 16),
    (iriIndex "http://www.w3.org/2002/07/owl#disjointWith", prop 8),
    (iriIndex "http://www.w3.org/2002/07/owl#distinctMembers", prop 15),
    (iriIndex "http://www.w3.org/2002/07/owl#equivalentClass", prop 6),
    (iriIndex "http://www.w3.org/2002/07/owl#equivalentProperty", prop 5),
    (iriIndex "http://www.w3.org/2002/07/owl#FunctionalProperty", cls 9),
    (iriIndex "http://www.w3.org/2002/07/owl#hasKey", prop 19),
    (iriIndex "http://www.w3.org/2002/07/owl#intersectionOf", prop 17),
    (iriIndex "http://www.w3.org/2002/07/owl#InverseFunctionalProperty", cls 10),
    (iriIndex "http://www.w3.org/2002/07/owl#inverseOf", prop 9),
    (iriIndex "http://www.w3.org/2002/07/owl#IrreflexiveProperty", cls 14),
    (iriIndex "http://www.w3.org/2002/07/owl#members", prop 15),
    (iriIndex "http://www.w3.org/2002/07/owl#NamedIndividual", cls 5),
    (iriIndex "http://www.w3.org/2002/07/owl#NegativePropertyAssertion", cls 4),
    (iriIndex "http://www.w3.org/2002/07/owl#Nothing", cls 5),
    (iriIndex "http://www.w3.org/2002/07/owl#ObjectProperty", cls 1),
    (iriIndex "http://www.w3.org/2002/07/owl#oneOf", prop 16),
    (iriIndex "http://www.w3.org/2002/07/owl#Ontology", cls 5),
    (iriIndex "http://www.w3.org/2002/07/owl#OntologyProperty", cls 7),
    (iriIndex "http://www.w3.org/2002/07/owl#propertyChainAxiom", prop 18),
    (iriIndex "http://www.w3.org/2002/07/owl#propertyDisjointWith", prop 7),
    (iriIndex "http://www.w3.org/2002/07/owl#ReflexiveProperty", cls 13),
    (iriIndex "http://www.w3.org/2002/07/owl#Restriction", cls 5),
    (iriIndex "http://www.w3.org/2002/07/owl#sameAs", prop 11),
    (iriIndex "http://www.w3.org/2002/07/owl#sourceIndividual", prop 20),
    (iriIndex "http://www.w3.org/2002/07/owl#SymmetricProperty", cls 11),
    (iriIndex "http://www.w3.org/2002/07/owl#targetIndividual", prop 21),
    (iriIndex "http://www.w3.org/2002/07/owl#targetValue", prop 22),
    (iriIndex "http://www.w3.org/2002/07/owl#Thing", cls 4),
    (iriIndex "http://www.w3.org/2002/07/owl#topDataProperty", prop 14),
    (iriIndex "http://www.w3.org/2002/07/owl#topObjectProperty", prop 13),
    (iriIndex "http://www.w3.org/2002/07/owl#TransitiveProperty", cls 15),
    (iriIndex "http://www.w3.org/2002/07/owl#unionOf", prop 16),
    (iriIndex "http://www.w3.org/2001/XMLSchema#anyURI", cls 19),
    (iriIndex "http://www.w3.org/2001/XMLSchema#base64Binary", cls 19),
    (iriIndex "http://www.w3.org/2001/XMLSchema#boolean", cls 19),
    (iriIndex "http://www.w3.org/2001/XMLSchema#byte", cls 19),
    (iriIndex "http://www.w3.org/2001/XMLSchema#dateTime", cls 19),
    (iriIndex "http://www.w3.org/2001/XMLSchema#dateTimeStamp", cls 19),
    (iriIndex "http://www.w3.org/2001/XMLSchema#decimal", cls 19),
    (iriIndex "http://www.w3.org/2001/XMLSchema#double", cls 19),
    (iriIndex "http://www.w3.org/2001/XMLSchema#float", cls 19),
    (iriIndex "http://www.w3.org/2001/XMLSchema#hexBinary", cls 19),
    (iriIndex "http://www.w3.org/2001/XMLSchema#int", cls 19),
    (iriIndex "http://www.w3.org/2001/XMLSchema#integer", cls 19),
    (iriIndex "http://www.w3.org/2001/XMLSchema#language", cls 19),
    (iriIndex "http://www.w3.org/2001/XMLSchema#long", cls 19),
    (iriIndex "http://www.w3.org/2001/XMLSchema#Name", cls 19),
    (iriIndex "http://www.w3.org/2001/XMLSchema#NCName", cls 19),
    (iriIndex "http://www.w3.org/2001/XMLSchema#negativeInteger", cls 19),
    (iriIndex "http://www.w3.org/2001/XMLSchema#NMTOKEN", cls 19),
    (iriIndex "http://www.w3.org/2001/XMLSchema#nonNegativeInteger", cls 16),
    (iriIndex "http://www.w3.org/2001/XMLSchema#nonPositiveInteger", cls 19),
    (iriIndex "http://www.w3.org/2001/XMLSchema#normalizedString", cls 19),
    (iriIndex "http://www.w3.org/1999/02/22-rdf-syntax-ns#PlainLiteral", cls 19),
    (iriIndex "http://www.w3.org/2001/XMLSchema#positiveInteger", cls 19),
    (iriIndex "http://www.w3.org/2002/07/owl#rational", cls 19),
    (iriIndex "http://www.w3.org/2002/07/owl#real", cls 19),
    (iriIndex "http://www.w3.org/2001/XMLSchema#short", cls 19),
    (iriIndex "http://www.w3.org/2001/XMLSchema#string", cls 18),
    (iriIndex "http://www.w3.org/2001/XMLSchema#token", cls 19),
    (iriIndex "http://www.w3.org/2001/XMLSchema#unsignedByte", cls 19),
    (iriIndex "http://www.w3.org/2001/XMLSchema#unsignedInt", cls 19),
    (iriIndex "http://www.w3.org/2001/XMLSchema#unsignedLong", cls 19),
    (iriIndex "http://www.w3.org/2001/XMLSchema#unsignedShort", cls 19),
    (iriIndex "http://www.w3.org/1999/02/22-rdf-syntax-ns#XMLLiteral", cls 17),
    (iriIndex "http://www.w3.org/1999/02/22-rdf-syntax-ns#type", prop 0),
    (iriIndex "http://www.w3.org/1999/02/22-rdf-syntax-ns#Property", cls 1),
    (iriIndex "http://www.w3.org/1999/02/22-rdf-syntax-ns#nil", nil),
    (iriIndex "http://www.w3.org/1999/02/22-rdf-syntax-ns#List", cls 8),
    (iriIndex "http://www.w3.org/1999/02/22-rdf-syntax-ns#Statement", cls 5),
    (iriIndex "http://www.w3.org/1999/02/22-rdf-syntax-ns#Seq", cls 5),
    (iriIndex "http://www.w3.org/1999/02/22-rdf-syntax-ns#Bag", cls 5),
    (iriIndex "http://www.w3.org/1999/02/22-rdf-syntax-ns#Alt", cls 5),
    (iriIndex "http://www.w3.org/2000/01/rdf-schema#domain", prop 1),
    (iriIndex "http://www.w3.org/2000/01/rdf-schema#range", prop 2),
    (iriIndex "http://www.w3.org/2000/01/rdf-schema#Resource", cls 4),
    (iriIndex "http://www.w3.org/2000/01/rdf-schema#Literal", cls 2),
    (iriIndex "http://www.w3.org/2000/01/rdf-schema#Datatype", cls 3),
    (iriIndex "http://www.w3.org/2000/01/rdf-schema#Class", cls 0),
    (iriIndex "http://www.w3.org/2000/01/rdf-schema#subClassOf", prop 4),
    (iriIndex "http://www.w3.org/2000/01/rdf-schema#subPropertyOf", prop 3),
    (iriIndex "http://www.w3.org/2000/01/rdf-schema#Container", cls 5),
    (iriIndex "http://www.w3.org/2000/01/rdf-schema#ContainerMembershipProperty", cls 7) ]

/-- The default is the empty property. Byte 43 is the first byte
after the RDF namespace. The underscore there marks all rdf:_n names.
None of the designated entries carries that byte in this position. -/
def name (u : WfIri) : Node :=
  let bs := u.val.toByteArray.data.toList
  if bs[43]? == some 95 then prop 24 else
    (indexed.lookup (keyValue bs)).getD (prop 24)

def relation (r x y : Node) : Prop := ∃ p : Pred, r = prop p ∧ edge p x y

/-- Only the name and property maps of this reduct enter §5.
RDF 2004 literal assignments are a separate part of an interpretation. -/
abbrev model : RDF.Interp where
  idom := Node
  idomWit := nil
  iIri := name
  iext := relation
  iLit _ := nil
  iTt _ _ _ := nil

theorem prop_inj {p q : Pred} (h : prop p = prop q) : p = q :=
  Fin.ext (congrArg (@Fin.val 46) (Node.fixed.inj h))

theorem cls_inj {c d : Kind} (h : cls c = cls d) : c = d :=
  Fin.ext (Nat.add_left_cancel (congrArg Fin.val (Node.fixed.inj h)))

theorem prop_edge (p : Pred) (x y : Node) : model.iext (prop p) x y ↔ edge p x y := by
  constructor
  · rintro ⟨q,eq,hit⟩
    exact (prop_inj eq).symm ▸ hit
  · exact fun hit => ⟨p,rfl,hit⟩

theorem type_edge (x y : Node) :
    icext model x y ↔ ∃ c : Kind, y = cls c ∧ member c x := by
  change model.iext (prop 0) x y ↔ _
  rw [prop_edge,ordinary (by decide)]
  apply (type_iff (point x) (point y)).trans
  exact exists_congr fun c =>
    and_congr (@point_eq_fixed y ⟨25+c.val,by omega⟩) Iff.rfl

theorem classOf (c : Kind) (x : Node) : icext model x (cls c) ↔ member c x := by
  rw [type_edge]
  constructor
  · rintro ⟨d,eq,hit⟩
    exact (cls_inj eq).symm ▸ hit
  · exact fun hit => ⟨c,rfl,hit⟩

theorem member_ip (x : Node) : member 1 x ↔ ∃ p : Pred, x = prop p := by
  have bits : ∀ a : Point, (ext 1).testBit a.val = true ↔ a.val < 25 := by decide +kernel
  change (ext 1).testBit (point x).val = true ↔ _
  rw [bits]
  constructor
  · intro h
    exact ⟨⟨_,h⟩,point_eq_of_lt (by omega)⟩
  · rintro ⟨p,rfl⟩
    exact p.isLt

theorem member_ic (x : Node) : member 0 x ↔ ∃ c : Kind, x = cls c := by
  have bits : ∀ a : Point, (ext 0).testBit a.val = true ↔ 25 ≤ a.val ∧ a.val < 45 := by
    decide +kernel
  change (ext 0).testBit (point x).val = true ↔ _
  rw [bits]
  constructor
  · intro h
    let c : Kind := ⟨(point x).val - 25,by omega⟩
    refine ⟨c,(@point_eq_fixed x ⟨25+c.val,by omega⟩).mp ?_⟩
    apply Fin.ext
    simp only [c]
    omega
  · rintro ⟨c,rfl⟩
    change 25 ≤ 25 + c.val ∧ 25 + c.val < 45
    omega

theorem ip (x : Node) : icext model x (model.iIri RDFS.rdfProperty) ↔ ∃ p, x = prop p :=
  (classOf 1 x).trans (member_ip x)

theorem ic (x : Node) : icext model x (model.iIri RDFS.rdfsClass) ↔ ∃ c, x = cls c :=
  (classOf 0 x).trans (member_ic x)

#print axioms prop_edge
#print axioms type_edge
#print axioms classOf
#print axioms ip
#print axioms ic

end L4Factoidal.OWL.RdfBased.Model
