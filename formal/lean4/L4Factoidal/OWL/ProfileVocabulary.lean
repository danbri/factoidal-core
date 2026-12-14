/-
OWL 2 Profiles, second edition, §§2.2.1, 3.2.1 and 4.2.1.
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/
Structural Specification §§4 and 5.2.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

The predicates describe the predefined names in the Recommendation.
A name outside this universe is not thereby a prohibited predefined
name. Reserved vocabulary, declarations, datatype definitions and
literal lexical validity are separate constraints.
-/
import L4Factoidal.OWL.DatatypeVocabulary
import L4Factoidal.OWL.ProfileSpec

namespace L4Factoidal.OWL.Profiles
open L4Factoidal.RDF Struct.DL Struct.DL.DatatypeVocabulary

/-- The common part includes the top datatype, which is outside the
datatype map and supplies no lexical mapping of its own. -/
abbrev SharedDatatype (s : String) : Prop :=
  s = DS.rdfPlainLiteral.val ∨ s = rdfXMLLiteral.val ∨ s = DS.rdfsLiteral.val ∨
  s = xsd "decimal" ∨ s = xsd "integer" ∨ s = xsd "nonNegativeInteger" ∨
  s = xsd "string" ∨ s = xsd "normalizedString" ∨ s = xsd "token" ∨
  s = xsd "Name" ∨ s = xsd "NCName" ∨ s = xsd "NMTOKEN" ∨ Binary s ∨
  s = xsd "anyURI" ∨ Instant s

/-- §2.2.1, the fifteen MUST NOT entries. -/
abbrev EL.Prohibited (s : String) : Prop :=
  Floating s ∨ s = xsd "nonPositiveInteger" ∨ s = xsd "positiveInteger" ∨
  s = xsd "negativeInteger" ∨ s = xsd "long" ∨ s = xsd "int" ∨
  s = xsd "short" ∨ s = xsd "byte" ∨ s = xsd "unsignedLong" ∨
  s = xsd "unsignedInt" ∨ s = xsd "unsignedShort" ∨ s = xsd "unsignedByte" ∨
  s = xsd "language" ∨ s = xsd "boolean"

/-- §3.2.1 has the same exclusions as §2.2.1. -/
abbrev QL.Prohibited (s : String) : Prop := EL.Prohibited s

/-- §4.2.1. Decimal and integer datatypes remain supported. -/
abbrev RL.Prohibited (s : String) : Prop := s = owl "real" ∨ s = owl "rational"

abbrev EL.Supported (s : String) : Prop := SharedDatatype s ∨ RL.Prohibited s
abbrev QL.Supported (s : String) : Prop := SharedDatatype s ∨ RL.Prohibited s
abbrev RL.Supported (s : String) : Prop := SharedDatatype s ∨ EL.Prohibited s

/-! ## Finite witnesses for the profile-list correspondences -/

private def shared :=
  [DS.rdfPlainLiteral.val, rdfXMLLiteral.val, DS.rdfsLiteral.val,
   xsd "decimal", xsd "integer", xsd "nonNegativeInteger", xsd "string",
   xsd "normalizedString", xsd "token", xsd "Name", xsd "NCName", xsd "NMTOKEN",
   xsd "hexBinary", xsd "base64Binary", xsd "anyURI", xsd "dateTime", xsd "dateTimeStamp"]

private def elOnly := [owl "real", owl "rational"]

private def rlOnly :=
  [xsd "double", xsd "float", xsd "nonPositiveInteger", xsd "positiveInteger",
   xsd "negativeInteger", xsd "long", xsd "int", xsd "short", xsd "byte",
   xsd "unsignedLong", xsd "unsignedInt", xsd "unsignedShort", xsd "unsignedByte",
   xsd "language", xsd "boolean"]

private theorem shared_iff (s : String) : SharedDatatype s ↔ s ∈ shared := by
  simp only [SharedDatatype, Binary, Instant, shared, List.mem_cons, List.not_mem_nil,
    or_false, or_assoc]

private theorem rl_only (s : String) : EL.Prohibited s ↔ s ∈ rlOnly := by
  simp only [EL.Prohibited, Floating, rlOnly, List.mem_cons, List.not_mem_nil,
    or_false, or_assoc]

private theorem el_only (s : String) : RL.Prohibited s ↔ s ∈ elOnly := by
  simp only [RL.Prohibited, elOnly, List.mem_cons, List.not_mem_nil, or_false]

private theorem same_members {xs ys : List String} (h : xs ⊆ ys) (k : ys ⊆ xs) (s : String) :
    s ∈ xs ↔ s ∈ ys := ⟨fun m => h m, fun m => k m⟩

theorem EL.supported_iff (s : String) : EL.Supported s ↔ s ∈ elDatatypes := by
  rw [EL.Supported, shared_iff, el_only, ← List.mem_append]
  exact same_members (by decide) (by decide) s

theorem QL.supported_iff (s : String) : QL.Supported s ↔ s ∈ qlDatatypes :=
  EL.supported_iff s

theorem RL.supported_iff (s : String) : RL.Supported s ↔ s ∈ rlDatatypes := by
  rw [RL.Supported, shared_iff, rl_only, ← List.mem_append]
  exact same_members (by decide) (by decide) s

private theorem el_excludes {s : String} (h : EL.Prohibited s) : s ∉ elDatatypes := by
  have disjoint : ∀ s ∈ rlOnly, s ∉ elDatatypes := by decide
  exact disjoint s ((rl_only s).mp h)

private theorem rl_excludes {s : String} (h : RL.Prohibited s) : s ∉ rlDatatypes := by
  have disjoint : ∀ s ∈ elOnly, s ∉ rlDatatypes := by decide
  exact disjoint s ((el_only s).mp h)

theorem EL.prohibited_iff (s : String) :
    EL.Prohibited s ↔ s ∈ rlDatatypes ∧ s ∉ elDatatypes := by
  refine ⟨fun h => ⟨(RL.supported_iff s).mp (.inr h), el_excludes h⟩, ?_⟩
  exact fun h => ((RL.supported_iff s).mpr h.1).resolve_left
    fun common => h.2 ((EL.supported_iff s).mp (.inl common))

theorem QL.prohibited_iff (s : String) :
    QL.Prohibited s ↔ s ∈ rlDatatypes ∧ s ∉ qlDatatypes :=
  EL.prohibited_iff s

theorem RL.prohibited_iff (s : String) :
    RL.Prohibited s ↔ s ∈ elDatatypes ∧ s ∉ rlDatatypes := by
  refine ⟨fun h => ⟨(EL.supported_iff s).mp (.inr h), rl_excludes h⟩, ?_⟩
  exact fun h => ((EL.supported_iff s).mpr h.1).resolve_left
    fun common => h.2 ((RL.supported_iff s).mp (.inl common))

/-! ## Relationship with the structural vocabulary -/

/-- §5.2. Named datatypes introduced by definitions are a separate case. -/
def Predefined (d : WfIri) : Prop := StandardDatatype d ∨ d = DS.rdfsLiteral

theorem predefined_iff (d : WfIri) :
    Predefined d ↔ d.val ∈ elDatatypes ∨ d.val ∈ rlDatatypes := by
  rw [Predefined, ← EL.supported_iff, ← RL.supported_iff,
    show d = DS.rdfsLiteral ↔ d.val = DS.rdfsLiteral.val from
      ⟨fun h => h ▸ rfl, Subtype.ext⟩]
  unfold EL.Supported RL.Supported StandardDatatype SharedDatatype
    EL.Prohibited RL.Prohibited RealFamily XsdString
  grind only

theorem EL.datatype_iff (d : WfIri) :
    d.val ∈ elDatatypes ↔ Predefined d ∧ ¬ EL.Prohibited d.val := by
  rw [predefined_iff, EL.prohibited_iff]
  grind only

theorem QL.datatype_iff (d : WfIri) :
    d.val ∈ qlDatatypes ↔ Predefined d ∧ ¬ QL.Prohibited d.val :=
  EL.datatype_iff d

theorem RL.datatype_iff (d : WfIri) :
    d.val ∈ rlDatatypes ↔ Predefined d ∧ ¬ RL.Prohibited d.val := by
  rw [predefined_iff, RL.prohibited_iff]
  grind only

/-- The top datatype can occur in a range in all three profiles, but
cannot supply a typed literal in any OWL 2 Direct Semantics map. -/
theorem no_top_literal {V : Type} (D : DS.DatatypeMap V) {l : WfLiteral}
    (ht : (DS.literalTerm l).1 = DS.rdfsLiteral) : D.value l = none := by
  unfold DS.DatatypeMap.value
  rw [ht, D.lexical_none D.excludesLiteral]
  simp

/-- Local profile declaration filter. DL still requires a fresh name
to be outside the reserved vocabulary and to have a definition. -/
theorem RL.declaration_iff_allowed (d : WfIri) :
    RL.Declaration .datatype d ↔ NotLaterRdfDatatype d ∧ ¬ RL.Prohibited d.val := by
  rw [RL.Declaration, RL.prohibited_iff]
  grind only

theorem RL.unsupported_iff (p : WfIri) :
    p.val ∈ rlUnsupportedProperties ↔ p = DS.topObject ∨ p = DS.bottomObject ∨
      p = DS.topData ∨ p = DS.bottomData := by
  simp only [rlUnsupportedProperties, List.mem_cons, List.not_mem_nil, or_false, Subtype.ext_iff]
  rfl

#print axioms EL.datatype_iff
#print axioms QL.datatype_iff
#print axioms RL.datatype_iff
#print axioms RL.declaration_iff_allowed

end L4Factoidal.OWL.Profiles
