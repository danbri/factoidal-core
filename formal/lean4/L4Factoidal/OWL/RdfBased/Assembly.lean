/-
Constructing the OWL 2 datatype map in stages. Structural Specification
§4, Direct Semantics §2.1, RDF-Based Semantics §4.1. Start with the
overlapping text types and the numeric, Boolean and time families.
Add binary data, URI references, space for the datatype entities and
finally XML. The two nonnumeric families take their length arguments
from the same nonnegative integers as the rest of the map.
-/
import L4Factoidal.OWL.RdfBased.DirectReference
import L4Factoidal.OWL.FacetCoverage
import L4Factoidal.OWL.BinarySemantics
import L4Factoidal.OWL.UriSemantics

namespace L4Factoidal.OWL.RdfBased.Assembly
open L4Factoidal.RDF Spec2004 RL DS Struct.DL.DatatypeVocabulary

def Initial (t : WfIri) : Prop :=
  RealFamily t.val ∨ Struct.DL.DatatypeVocabulary.Floating t.val ∨ Instant t.val ∨
  t = xsdBoolean ∨ t = rdfPlainLiteral ∨ XsdString t.val

instance (t : WfIri) : Decidable (Initial t) := by unfold Initial; infer_instance

structure Input {A : Type} (D : DatatypeMap A) where
  names : ∀ t, D.names t ↔ Initial t
  coverage : D.Coverage
  real : Numeric.RealValue → A
  numeric : Numeric.Agrees D real
  strings : Strings.Laws D
  raw : ∀ a b, strings.encode a = strings.encode b → a = b

namespace Input
variable {A : Type} {D : DatatypeMap A} (h : Input D)
    (p : AnyUri.Patterns) (s : XmlLiteral.Syntax)

def nat := DirectMap.nat h.real

theorem natural (k : Nat) : D.space xsdNonNegativeInteger (h.nat k) :=
  (DirectMap.nonnegative h.numeric _).mpr ⟨k,rfl⟩

private theorem apart : ∀ t, D.names t → ¬ (Binary.family h.nat).names t := by
  rintro _ ht ⟨k,rfl⟩
  have h' := (h.names _).mp ht
  cases k
  · exact (by decide : ¬ Initial Binary.Format.hex.iri) h'
  · exact (by decide : ¬ Initial Binary.Format.base64.iri) h'

noncomputable def binary : DatatypeMap (A ⊕ Binary.Value) :=
  (Binary.family h.nat).extend D h.apart

theorem binaryInc : D.Embedding h.binary Sum.inl :=
  (Binary.family h.nat).embedding D h.apart

theorem binaryCoverage : h.binary.Coverage := by
  apply h.coverage.extend h.apart
  · rintro _ ⟨k,rfl⟩ f
    exact Binary.facets _ _ _
  · rintro t f x ⟨_,_,m,rfl⟩
    exact ⟨_,h.natural m⟩

def uriFamily : DatatypeMap.Family (A ⊕ Binary.Value) String :=
  AnyUri.family (Sum.inl ∘ h.nat) (fun t => .inl (h.strings.encode (.text t))) p

private theorem uriApart : ∀ t, h.binary.names t → ¬ (h.uriFamily p).names t := by
  intro t ht eq
  change t = AnyUri.iri at eq
  subst t
  rcases ht with old | ⟨k,hk⟩
  · exact (by decide : ¬ Initial AnyUri.iri) ((h.names _).mp old)
  · cases k <;> contradiction

noncomputable def uri : DatatypeMap ((A ⊕ Binary.Value) ⊕ String) :=
  (h.uriFamily p).extend h.binary (h.uriApart p)

theorem uriInc : h.binary.Embedding (h.uri p) Sum.inl :=
  (h.uriFamily p).embedding _ (h.uriApart p)

theorem uriCoverage : (h.uri p).Coverage := by
  apply h.binaryCoverage.extend (h.uriApart p)
  · rintro t ht f
    change t = AnyUri.iri at ht
    subst t
    exact AnyUri.facets _ _ _ _
  · intro t f x active
    rcases AnyUri.arguments active with ⟨m,rfl⟩ | ⟨w,hw,rfl⟩
    · exact ⟨_,h.natural m⟩
    · refine ⟨xsdString,?_⟩
      exact (h.strings.space (.inl rfl)).mpr ⟨_,Strings.Space.string_iff.mpr ⟨w,hw,rfl⟩,rfl⟩

abbrev Previous (A : Type) := ((A ⊕ Binary.Value) ⊕ String) ⊕ WfIri
abbrev Domain (A : Type) (s : XmlLiteral.Syntax) := XmlLiteral.Extended s (Previous A)

noncomputable def previous : DatatypeMap (Previous A) :=
  (h.uri p).disjointSum (.empty WfIri) (fun _ _ => id)

theorem previousInc : (h.uri p).Embedding (h.previous p) Sum.inl :=
  DatatypeMap.inl_embedding _ _ _

private theorem absent : ¬ (h.previous p).names rdfXMLLiteral := by
  rintro (((old | ⟨k,eq⟩) | uri) | bad)
  · exact (by decide : ¬ Initial rdfXMLLiteral) ((h.names _).mp old)
  · cases k <;> contradiction
  · exact (by decide : rdfXMLLiteral ≠ AnyUri.iri) uri
  · contradiction

noncomputable def joint : DatatypeMap (Domain A s) :=
  XmlLiteral.extend s (h.previous p) (h.absent p)

theorem jointCoverage : (h.joint p s).Coverage :=
  ((h.uriCoverage p).reserve WfIri).xml s (h.absent p)

theorem standard (t : WfIri) : (h.joint p s).names t ↔ Struct.DL.StandardDatatype t := by
  have binaryIff : (∃ k : Binary.Format, t = k.iri) ↔
      Struct.DL.DatatypeVocabulary.Binary t.val := by
    constructor
    · rintro ⟨k,rfl⟩
      cases k <;> decide
    · rintro (eq | eq)
      · exact ⟨.hex,Subtype.ext eq⟩
      · exact ⟨.base64,Subtype.ext eq⟩
  change ((((D.names t ∨ (∃ k : Binary.Format, t = k.iri)) ∨ t = AnyUri.iri) ∨ False) ∨
    t = rdfXMLLiteral) ↔ _
  rw [h.names,binaryIff]
  simp only [Initial,Struct.DL.StandardDatatype,Subtype.ext_iff]
  have e₁ : xsdBoolean.val = xsd "boolean" := rfl
  have e₂ : AnyUri.iri.val = xsd "anyURI" := rfl
  rw [e₁,e₂]
  grind only

def embed (x : A) : Domain A s := .inl (.inl (.inl (.inl x)))
def bytes (x : Binary.Value) : Domain A s := .inl (.inl (.inl (.inr x)))
def code (u : WfIri) : Domain A s := .inl (.inr u)

theorem afterBinary :
    h.binary.Embedding (h.joint p s) (Sum.inl ∘ Sum.inl ∘ Sum.inl) :=
  (h.uriInc p).trans ((h.previousInc p).trans (XmlLiteral.embedding _ _ _))

theorem inclusion : D.Embedding (h.joint p s) (embed s) :=
  h.binaryInc.trans (h.afterBinary p s)

theorem binaryLaws : Binary.Laws (h.joint p s) (embed s ∘ h.nat) (bytes s) :=
  (Binary.laws h.apart (DirectMap.nat_injective h.numeric)).lift (h.afterBinary p s)

#print axioms jointCoverage
#print axioms standard
#print axioms inclusion
#print axioms binaryLaws
end Input
end L4Factoidal.OWL.RdfBased.Assembly
