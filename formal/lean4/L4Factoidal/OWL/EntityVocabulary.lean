/-
OWL 2 Structural Specification (2012), §§2.4, 3.1 and 5.1–5.8.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

The reserved vocabulary is defined by namespace, not by a finite
catalogue. A given built-in IRI is an exception only for its own kind
of entity. These predicates apply to expanded IRIs.
-/
import L4Factoidal.OWL.DatatypeVocabulary
import L4Factoidal.OWL.ProfileSpec
import L4Factoidal.OWL.DirectData

namespace L4Factoidal.OWL.Struct.DL
open L4Factoidal.RDF Profiles

/-- §2.4. Table 3 lists only specially treated members of these namespaces. -/
def Reserved (i : WfIri) : Prop :=
  ∃ ns ∈ [nsRdf, nsRdfs, nsXsd, nsOwl], ∃ tail, i.val = ns ++ tail

def AnnotationBuiltin (i : WfIri) : Prop :=
  i ∈ [⟨nsRdfs ++ "label", rfl⟩, ⟨nsRdfs ++ "comment", rfl⟩, ⟨nsRdfs ++ "seeAlso", rfl⟩,
    ⟨nsRdfs ++ "isDefinedBy", rfl⟩, ⟨nsOwl ++ "deprecated", rfl⟩, ⟨nsOwl ++ "versionInfo", rfl⟩,
    ⟨nsOwl ++ "priorVersion", rfl⟩, ⟨nsOwl ++ "backwardCompatibleWith", rfl⟩, ⟨nsOwl ++ "incompatibleWith", rfl⟩]

/-- Implicit declarations, §5.8 Table 5. The set of axioms in a
closure need not contain any of these declarations explicitly. -/
def Builtin : EntityKind → WfIri → Prop
  | .cls, i => i = DS.thing ∨ i = DS.nothing
  | .datatype, i => i = DS.rdfsLiteral ∨ StandardDatatype i
  | .objectProperty, i => i = DS.topObject ∨ i = DS.bottomObject
  | .dataProperty, i => i = DS.topData ∨ i = DS.bottomData
  | .annotationProperty, i => AnnotationBuiltin i
  | .namedIndividual, _ => False

instance (k : EntityKind) (i : WfIri) : Decidable (Builtin k i) := by
  cases k <;> simp only [Builtin, AnnotationBuiltin] <;> infer_instance

private theorem Builtin.unique_other {k l : EntityKind} {i : WfIri}
    (other : k ≠ .datatype) (hk : Builtin k i) (hl : Builtin l i) : k = l := by
  cases k with
  | datatype => exact (other rfl).elim
  | namedIndividual => exact False.elim hk
  | annotationProperty =>
    simp only [Builtin, AnnotationBuiltin, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases l <;> first | rfl | exact absurd hl (by decide)
  | _ =>
    obtain rfl | rfl := hk <;> cases l <;> first | rfl | exact absurd hl (by decide)

theorem Builtin.disjoint {k l : EntityKind} {i : WfIri}
    (hk : Builtin k i) (hl : Builtin l i) : k = l := by
  by_cases h : k = .datatype
  · by_cases h' : l = .datatype
    · exact h.trans h'.symm
    · exact (hl.unique_other h' hk).symm
  exact hk.unique_other h hl

#print axioms Builtin.disjoint

/-- §§5.1–5.6. Applies to an entity position. An IRI used as an
annotation value is not thereby a named individual. -/
def Permitted (k : EntityKind) (i : WfIri) : Prop := Reserved i → Builtin k i

theorem permitted_individual (i : WfIri) :
    Permitted .namedIndividual i ↔ ¬ Reserved i := Iff.rfl

theorem reserved_iff_builtin {i : WfIri} (h : Reserved i) (k : EntityKind) :
    Permitted k i ↔ Builtin k i := ⟨fun p => p h, fun b _ => b⟩

/-- §3.1. Owning an ontology IRI is optional. A version IRI
requires one. Neither may use any of the four reserved namespaces. -/
def Header {Ax Ann : Type} (o : OntologyDen Ax Ann) : Prop :=
  o.validHeader ∧ (∀ i ∈ o.iri, ¬ Reserved i) ∧ (∀ i ∈ o.versionIri, ¬ Reserved i)

/-- §3.1 naming convention (SHOULD). This concerns a chosen family
of distinct ontologies. The mandatory header conditions do not imply
this convention. It leaves unnamed ontologies unconstrained. -/
def UniqueVersions {Id Ax Ann : Type} (doc : Id → OntologyDen Ax Ann) : Prop :=
  ∀ a b i, (doc a).iri = some i → (doc b).iri = some i →
    (doc a).versionIri = (doc b).versionIri → a = b

theorem Header.version_requires_iri {Ax Ann : Type} {o : OntologyDen Ax Ann}
    (h : Header o) {v : WfIri} (hv : o.versionIri = some v) : ∃ i, o.iri = some i :=
  h.1 ⟨v, hv⟩

theorem UniqueVersions.distinct {Id Ax Ann : Type} {doc : Id → OntologyDen Ax Ann}
    (h : UniqueVersions doc) {a b : Id} {i : WfIri} (ne : a ≠ b)
    (ha : (doc a).iri = some i) (hb : (doc b).iri = some i) :
    (doc a).versionIri ≠ (doc b).versionIri := fun eq => ne (h a b i ha hb eq)

#print axioms permitted_individual
#print axioms Header.version_requires_iri
#print axioms UniqueVersions.distinct
end L4Factoidal.OWL.Struct.DL
