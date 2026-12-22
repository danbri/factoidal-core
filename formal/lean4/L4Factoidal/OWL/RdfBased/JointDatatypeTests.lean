/-
Tests of the assembled map under OWL 2 RDF-Based Semantics, Table 5.7,
and the binary data example in Structural Specification §4.5 under
Direct Semantics, Tables 7 and 10.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Binary_Data
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/
-/
import L4Factoidal.OWL.RdfBased.JointDatatypes
import L4Factoidal.OWL.RdfBased.FloatingFacetTests

namespace L4Factoidal.OWL.RdfBased.JointDatatypeTests
open L4Factoidal.RDF DS JointDatatypes

variable (o : JointDatatypes.Options)

section Rdf
variable (iri : WfIri → Prop) (tag : String → Prop) (r : Spec2004.Reading) (multiple : Bool)

/-- The assembled map supplies both the float and owl:real meanings. -/
theorem datatype_float_discrete_001 :
    ¬ Rdf2004.Consistent (rdf o iri tag r) multiple (· = FloatingFacetTests.premise) :=
  FloatingFacetTests.datatype_float_discrete_001 (D := rdf o iri tag r)
    (floating o) rfl rfl multiple

/-- The control retains the nonempty list and omits both facet triples. -/
theorem without_explicit_facets :
    ¬ Rdf2004.Consistent (rdf o iri tag r) multiple (· = FloatingFacetTests.withoutFacets) :=
  FloatingFacetTests.without_explicit_facets (D := rdf o iri tag r)
    (floating o) rfl rfl multiple

end Rdf

section Direct

def literal : Binary.Format → WfLiteral
  | .hex => ⟨⟨"0203",Binary.Format.hex.iri,none,none⟩,by decide⟩
  | .base64 => ⟨⟨"AgM=",Binary.Format.base64.iri,none,none⟩,by decide⟩

def packet (k : Binary.Format) : Domain o := Assembly.Input.bytes o.xml (k,[2,3])

theorem value (k : Binary.Format) : (direct o).value (literal k) = some (packet o k) := by
  cases k
  · exact ((binary o).lexical .hex "0203" _).mpr ⟨_,Binary.hex_0203,rfl⟩
  · exact ((binary o).lexical .base64 "AgM=" _).mpr ⟨_,Binary.base64_AgM,rfl⟩

def lengthFacet : WfIri := ⟨"http://www.w3.org/2001/XMLSchema#length",rfl⟩

def argument (m : Nat) : Domain o := Assembly.Input.embed o.xml (DirectMap.nat real m)

private theorem length_iff {A : Type} {D : DatatypeMap A} {n : Nat → A} {e : Binary.Value → A}
    (laws : Binary.Laws D n e) (k : Binary.Format) (m : Nat) :
    D.facetSpace k.iri lengthFacet (n m) ∧
    (D.facetExtension k.iri lengthFacet (n m) (e (k,[2,3])) ↔ m = 2) := by
  refine ⟨(laws.arguments k _ _).mpr ⟨.inl rfl,m,rfl⟩,?_⟩
  have mem := (laws.space k (e (k,[2,3]))).mpr ⟨[2,3],rfl⟩
  rw [DatatypeMap.facetExtension,and_iff_right mem,laws.test k _ _ _ (.inl rfl)]
  constructor
  · rintro (⟨_,eq⟩ | ⟨bad,_⟩ | ⟨bad,_⟩)
    · exact eq.symm
    · exact ((by decide : lengthFacet.val ≠ Struct.DL.DatatypeVocabulary.xsd "minLength") bad).elim
    · exact ((by decide : lengthFacet.val ≠ Struct.DL.DatatypeVocabulary.xsd "maxLength") bad).elim
  · exact fun eq => .inl ⟨rfl,eq.symm⟩

/-- Every nonnegative length is an admissible argument. For both
spellings, exactly length two accepts the value. -/
theorem binary_length (k : Binary.Format) (m : Nat) :
    (direct o).facetSpace k.iri lengthFacet (argument o m) ∧
    ((direct o).facetExtension k.iri lengthFacet (argument o m) (packet o k) ↔ m = 2) :=
  length_iff (binary o) k m

theorem two_not_four (k : Binary.Format) :
    (direct o).facetExtension k.iri lengthFacet (argument o 2) (packet o k) ∧
    ¬ (direct o).facetExtension k.iri lengthFacet (argument o 4) (packet o k) :=
  ⟨(binary_length o k 2).2.mpr rfl,fun h => (by decide : 4 ≠ 2) ((binary_length o k 4).2.mp h)⟩

/-- The two §4.5 axioms, parameterised by the names a:personID and
a:Meg. Only the assertion literal varies between the test and control. -/
def axioms (personID meg : WfIri) (k : Binary.Format) : Ontology :=
  fun a => a = .dataPropertyRange [] personID (.datatype Binary.Format.base64.iri) ∨
    a = .dataPropertyAssertion [] personID (.named meg) (literal k)

noncomputable def vocabulary (personID meg : WfIri) : DS.Vocabulary (direct o) :=
  { DS.Vocabulary.minimal (direct o) with
    data := fun p => p = topData ∨ p = bottomData ∨ p = personID
    individuals := (· = .named meg)
    hasTopData := .inl rfl
    hasBottomData := .inr (.inl rfl) }

theorem binary_scope (personID meg : WfIri) (k : Binary.Format) :
    ∀ a, axioms personID meg k a → Scope.axiom (vocabulary o personID meg) a := by
  rintro a (rfl | rfl)
  · refine ⟨.inr (.inr rfl),?_⟩
    rw [Scope.range]
    exact (vocabulary o personID meg).hasNames ((binary o).name .base64)
  · exact ⟨.inr (.inr rfl),rfl,_,value o k⟩

/-- A single interpretation would have to place the same value in
both binary spaces. The embedding is injective across these spaces. -/
theorem binary_inconsistent (personID meg : WfIri) :
    ¬ DS.Satisfiable (vocabulary o personID meg) (axioms personID meg .hex) := by
  intro sat
  obtain ⟨_,_,I,holds⟩ := (satisfiable_iff_satisfied _ _).mp sat
  have rng := holds _ (.inl rfl)
  simp only [DS.Interpretation.holds,DS.Interpretation.range] at rng
  have edge : I.dp personID (I.named meg) (I.literal (literal .hex)) :=
    holds _ (.inr rfl)
  rw [I.literal_of_value (value o .hex)] at edge
  obtain ⟨x,hx,eq⟩ := (I.agrees _ ((binary o).name .base64) _).mp (rng _ _ edge)
  have hex := ((binary o).space .hex (packet o .hex)).mpr ⟨[2,3],rfl⟩
  exact (binary o).disjoint _ hex (I.injective hx hex eq ▸ hx)

/-- With the corresponding base64Binary literal, one object and
one personID edge suffice. The data domain is the shared carrier. -/
theorem binary_control (personID meg : WfIri)
    (ordinary : personID ≠ topData) (usable : personID ≠ bottomData) :
    DS.Satisfiable (vocabulary o personID meg) (axioms personID meg .base64) := by
  let I : DS.Interpretation (vocabulary o personID meg) Unit (Domain o) := {
    objNonempty := ⟨()⟩
    defaultData := packet o .base64
    embed := id
    injective := fun _ _ eq => eq
    cls := fun c _ => c = thing
    obj := fun p _ _ => p = topObject
    dp := fun p _ y => p = topData ∨ p = personID ∧ y = packet o .base64
    named := fun _ => ()
    anonymous := fun _ => ()
    datatype := fun t y => t = rdfsLiteral ∨ (direct o).space t y
    isNamed := fun _ => True
    thing := fun _ => rfl
    nothing := by intro; decide
    topObject := fun _ _ => rfl
    bottomObject := by intros; decide
    topData := fun _ _ => .inl rfl
    bottomData := by
      rintro _ _ (eq | ⟨eq,_⟩)
      · exact (by decide : bottomData ≠ topData) eq
      · exact usable eq.symm
    literalTop := fun _ => .inl rfl
    agrees := by
      intro t ht y
      have ne : t ≠ rdfsLiteral := fun eq => (direct o).excludesLiteral (eq ▸ ht)
      simp [ne]
    named_mem := fun _ _ => trivial }
  refine (satisfiable_iff_satisfied _ _).mpr ⟨_,_,I,?_⟩
  rintro _ (rfl | rfl)
  · rintro _ _ (bad | ⟨_,rfl⟩)
    · exact (ordinary bad).elim
    · rw [DS.Interpretation.range]
      exact Or.inr (((binary o).space .base64 _).mpr ⟨[2,3],rfl⟩)
  · exact .inr ⟨rfl,I.literal_of_value (value o .base64)⟩

end Direct

#print axioms datatype_float_discrete_001
#print axioms without_explicit_facets
#print axioms binary_length
#print axioms two_not_four
#print axioms binary_scope
#print axioms binary_inconsistent
#print axioms binary_control
end L4Factoidal.OWL.RdfBased.JointDatatypeTests
