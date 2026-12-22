/-
OWL 2 RDF-Based Semantics (2012), Tables 3.3–3.4 and Definition 4.1.
OWL 2 Direct Semantics §2.1 and Structural Specification §4.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#Datatype_Maps

Both semantics use the same standard datatype meanings. A Direct
datatype map can cover a subset. The RDF-Based map must contain
every standard entry. A count of names says nothing about whether
the lexical spaces, value spaces and facets meet their specifications.
-/
import L4Factoidal.OWL.RdfBased.DatatypeMaps
import L4Factoidal.OWL.TimeMap

namespace L4Factoidal.OWL.RdfBased.DirectMap
open L4Factoidal.RDF RL VocabularyTables Struct.DL.DatatypeVocabulary

variable {A : Type} {D E : DS.DatatypeMap A}

/-- Read each datatype on the original carrier. A restriction cuts
the extension of its own base datatype. The raw facet test alone can
also select values outside this base. This operation does not declare
membership of the name in either map. -/
def meaning (D : DS.DatatypeMap A) (u : WfIri) : DatatypeMaps.Datatype A where
  value := D.space u
  lexical := D.lexical u
  inSpace _ _ := D.lexical_mem
  facet := D.facetSpace u
  restricts := D.facetExtension u
  subset _ _ _ _ := D.facet_mem

/-- Agreement transfers in both directions, only on shared names.
An absent entry never gives evidence for the meaning of a datatype. -/
theorem agrees_iff (D E : DS.DatatypeMap A) :
    D.AgreesWith E ↔ ∀ u, D.names u → E.names u → (meaning D u).Agrees (meaning E u) := by
  constructor
  · intro agree u hd he
    obtain ⟨values,lexical,facets,cuts⟩ := agree u hd he
    exact ⟨fun x => Iff.of_eq (congrFun values x),congrFun lexical,
      fun f v => Iff.of_eq (congrFun (congrFun facets f) v),
      fun f v h x => Iff.of_eq (congrFun (cuts f v h) x)⟩
  · intro agree u hd he
    obtain ⟨values,lexical,facets,cuts⟩ := agree u hd he
    exact ⟨funext fun x => propext (values x),funext lexical,
      funext fun f => funext fun v => propext (facets f v),
      fun f v h => funext fun x => propext (cuts f v h x)⟩

private theorem mem_iri (u : WfIri) (xs : List WfIri) :
    u ∈ xs ↔ u.val ∈ xs.map Subtype.val := by
  rw [List.mem_map]
  refine ⟨fun h => ⟨u,h,rfl⟩,?_⟩
  rintro ⟨v,h,eq⟩
  exact (Subtype.ext eq : v = u) ▸ h

/-- Structural Specification §§4.1–4.8 and Table 3.3 give exactly
the same set, including owl:real and excluding rdfs:Literal. -/
theorem standard_iff (u : WfIri) :
    Struct.DL.StandardDatatype u ↔ u ∈ datatypeNames := by
  rw [mem_iri]
  change _ ↔ u.val ∈
    [xsd "anyURI",xsd "base64Binary",xsd "boolean",xsd "byte",xsd "dateTime",
     xsd "dateTimeStamp",xsd "decimal",xsd "double",xsd "float",xsd "hexBinary",
     xsd "int",xsd "integer",xsd "language",xsd "long",xsd "Name",xsd "NCName",
     xsd "negativeInteger",xsd "NMTOKEN",xsd "nonNegativeInteger",xsd "nonPositiveInteger",
     xsd "normalizedString",DS.rdfPlainLiteral.val,xsd "positiveInteger",owl "rational",
     owl "real",xsd "short",xsd "string",xsd "token",xsd "unsignedByte",xsd "unsignedInt",
     xsd "unsignedLong",xsd "unsignedShort",rdfXMLLiteral.val]
  simp only [Struct.DL.StandardDatatype,RealFamily,Floating,XsdString,Binary,Instant,
    List.mem_cons,List.not_mem_nil,or_false]
  grind only

theorem facet_mem {u f : WfIri} (h : Struct.DL.NormativeFacet u f) : f ∈ facetNames := by
  rw [mem_iri]
  change f.val ∈ ["http://www.w3.org/1999/02/22-rdf-syntax-ns#langRange",
    xsd "length",xsd "maxExclusive",xsd "maxInclusive",xsd "maxLength",
    xsd "minExclusive",xsd "minInclusive",xsd "minLength",xsd "pattern"]
  rcases h with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
  all_goals simp only [Bound,Length,List.mem_cons,List.not_mem_nil,or_false] at *
  · rcases h with h | h | h | h <;> simp [h]
  · rcases h with (h | h | h) | h <;> simp [h]
  · simp [h]
  · rcases h with h | h | h <;> simp [h]

/-- The names in the joint Direct witness depend on the families
alone. Neither the rounding rule nor the choice of tag grammar matters. -/
private def present (u : WfIri) : Bool :=
  (DS.Primitive.kind u).isSome || (DS.Floating.format u).isSome || decide (Instant u.val)

private theorem present_iff (T : DS.Strings.Tags) (R : DS.Floating.Rule) (u : WfIri) :
    present u = true ↔ (DS.Time.combined T R).names u := by
  simp only [present,Bool.or_eq_true,Option.isSome_iff_exists,decide_eq_true_eq,
    DS.Time.names,DS.Floating.names]

def missing : List WfIri := datatypeNames.filter (fun u => !present u)

/-- The ten missing names include rdf:XMLLiteral. That datatype
has a separate conditional map in DirectXmlLiteral. -/
theorem missing_names :
    missing.map Subtype.val =
      [xsd "anyURI",xsd "base64Binary",xsd "hexBinary",xsd "language",xsd "Name",
       xsd "NCName",xsd "NMTOKEN",xsd "normalizedString",xsd "token",rdfXMLLiteral.val] := by
  decide +kernel

theorem counts : datatypeNames.Nodup ∧ datatypeNames.length = 33 ∧
    (datatypeNames.filter present).length = 23 ∧ missing.length = 10 := by
  decide +kernel

theorem combined_names (T : DS.Strings.Tags) (R : DS.Floating.Rule) (u : WfIri) :
    (DS.Time.combined T R).names u ↔ u ∈ datatypeNames ∧ u ∉ missing := by
  have sub (h : (DS.Time.combined T R).names u) :=
    (standard_iff u).mp (DS.Time.standard T R u h)
  simp only [missing,List.mem_filter,Bool.not_eq_true']
  constructor
  · intro h
    exact ⟨sub h,fun bad => Bool.false_ne_true (bad.2.symm.trans ((present_iff T R u).mpr h))⟩
  · rintro ⟨mem,no⟩
    apply (present_iff T R u).mp
    cases eq : present u
    · exact False.elim (no ⟨mem,eq⟩)
    · rfl

theorem time_names (T : DS.Strings.Tags) (u : WfIri) :
    (DS.Time.witness T).names u ↔ u ∈ datatypeNames ∧ u ∉ missing :=
  combined_names T DS.Floating.reference u

/-! ## Numerical fields of the RDF-Based reference -/

variable {e : DS.Numeric.RealValue → A}

/-- The same number is shared by every datatype that contains it. -/
def nat (e : DS.Numeric.RealValue → A) (n : Nat) : A :=
  e (DS.Numeric.RealValue.ofRat ((n : Int) : Rat))

theorem nat_injective (h : DS.Numeric.Agrees D e) (n m : Nat) :
    nat e n = nat e m → n = m := by
  intro eq
  exact Int.ofNat_inj.mp (Rat.intCast_inj.mp (DS.Numeric.RealValue.ofRat_eq.mp (h.injective eq)))

private theorem nonnegative_bounds (z : Int) :
    DS.Numeric.inBounds xsdNonNegativeInteger z ↔ 0 ≤ z := by
  unfold DS.Numeric.inBounds
  simp +decide

theorem nonnegative (h : DS.Numeric.Agrees D e) (x : A) :
    (meaning D xsdNonNegativeInteger).value x ↔ ∃ n, nat e n = x := by
  have integer : DS.Numeric.integerType xsdNonNegativeInteger := by decide
  change D.space xsdNonNegativeInteger x ↔ _
  have family : RealFamily xsdNonNegativeInteger.val :=
    (DS.Numeric.realFamily_iff _).mpr (.inr (.inr (.inr integer)))
  rw [h.space_iff family]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨z,bound,rfl⟩ := (DS.Numeric.space_integer integer v).mp hv
    exact ⟨z.toNat,by rw [nat,Int.toNat_of_nonneg ((nonnegative_bounds z).mp bound)]⟩
  · rintro ⟨n,rfl⟩
    exact ⟨_,(DS.Numeric.space_integer integer _).mpr
      ⟨n,(nonnegative_bounds n).mpr (Int.natCast_nonneg _),rfl⟩,rfl⟩

theorem real_empty (h : DS.Numeric.Agrees D e) (s : String) :
    (meaning D DS.Numeric.realIRI).lexical s = none := by
  have real : RealFamily DS.Numeric.realIRI.val := .inl rfl
  change D.lexical DS.Numeric.realIRI s = none
  rw [(h.agreement _ (h.name real) real).2.1]
  simp [DS.Numeric.fragment,DS.Numeric.real_no_lexical]

#print axioms agrees_iff
#print axioms standard_iff
#print axioms facet_mem
#print axioms missing_names
#print axioms counts
#print axioms combined_names
#print axioms time_names
#print axioms nat_injective
#print axioms nonnegative
#print axioms real_empty
end L4Factoidal.OWL.RdfBased.DirectMap
