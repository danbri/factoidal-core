/-
OWL 2 RDF-Based Semantics (2012), Tables 5.1–5.3 and 5.6.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

In this interpretation one property is the identity on the singleton
{rdf:nil}. The class with precisely this extension describes the
existential restriction on that property. A different rest relation
allows repeated occurrences of the same individual in a collection.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListVocabulary

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.SingletonRole
open L4Factoidal.RDF RL VocabularyTables Spec2004

variable {M : Family}

private def choice (u : WfIri) : Option Point :=
  let bs := u.val.toByteArray.data.toList
  if bs[43]? == some 95 then none else
  if bs[21]? == some 57 then
    if bs[43]? == some 114 && u == rdfRest then some (pp 32) else none
  else if bs[21]? == some 50 then
    if bs[30]? == some 82 && u == owlRestriction then some (cc 0) else
    if bs[30]? == some 111 && u == owlOnProperty then some (pp 33) else
    if bs[30]? == some 115 && u == owlSomeValuesFrom then some (pp 4) else none
  else none

def denote (u : WfIri) : U M :=
  match choice u with
  | some i => .base i
  | none => ClassList.denote u

abbrev interp (lit : WfLiteral → U M) : RDF.Interp :=
  { ClassList.interp lit with iIri := denote }

theorem roleName : denote (M := M) ClassList.singletonRole = prop 31 := rfl
theorem restName : denote (M := M) rdfRest = prop 32 := rfl
theorem someName : denote (M := M) owlSomeValuesFrom = prop 4 := rfl

theorem fixed_data {u : WfIri} (h : u ∈ datatypeNames ∨ u ∈ facetNames) :
    denote (M := M) u = name u := by
  have all : ∀ u ∈ datatypeNames ++ facetNames, choice u = none := by decide +kernel
  rw [denote,all u (List.mem_append.mpr h)]
  exact ClassList.fixed_data h

theorem fixed_ordinal {u : WfIri} (h : IsRdfMemberIri u) :
    denote (M := M) u = ClassList.denote u := by
  have mark : u.val.toByteArray.data.toList[43]? = some 95 := by
    obtain ⟨n,eq,_⟩ := h
    rw [eq]
    simp only [rdfMemberIriStr,String.toByteArray_append,ByteArray.data_append,
      Array.toList_append,List.append_assoc]
    have len : rdfNamespace.toByteArray.data.toList.length = 43 := by decide +kernel
    rw [← len,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  simp [denote,choice,mark]

/-- Exactly three fixed RDF or RDFS axioms mention rdf:rest. -/
def changed : List (WfIri × WfIri × WfIri) :=
  [(rdfRest,rdfType,RDFS.rdfProperty), (rdfRest,rdfsDomain,RDFS.rdfList),
   (rdfRest,rdfsRange,RDFS.rdfList)]

theorem rows {s p b : WfIri} (h : (s,p,b) ∈ rdfRows ++ rdfsRows) :
    (s,p,b) ∈ changed ∨ (denote (M := M) s = ClassList.denote s ∧
      denote (M := M) p = ClassList.denote p ∧ denote (M := M) b = ClassList.denote b) := by
  have cover : ∀ t ∈ rdfRows ++ rdfsRows, t ∈ changed ∨
      (choice t.1 = none ∧ choice t.2.1 = none ∧ choice t.2.2 = none) := by decide +kernel
  rcases cover _ h with ch | ⟨a,d,e⟩
  · exact .inl ch
  · right
    change choice s = none at a
    change choice p = none at d
    change choice b = none at e
    simp [denote,a,d,e]

variable (lit : WfLiteral → U M)
local notation "I" => ClassList.interp lit
local notation "J" => interp lit

private theorem oneBit (p : Pred) (a b : Point)
    (mask : lo p = 1 <<< (a.val * width + b.val)) (x y : Point) :
    Rel (lo p) x y ↔ x = a ∧ y = b := by
  rw [Rel,mask,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq,
    Fin.ext_iff,Fin.ext_iff]
  unfold width at *
  omega

private theorem samePoint {x y : U M} (h : dup (tag y) = false) : tag x = tag y ↔ x = y :=
  ⟨fun e => pin e (e.symm ▸ h),by rintro rfl; rfl⟩

theorem loop (x y : U M) :
    (J).iext (prop 31) x y ↔ x = nil ∧ y = nil := by
  change (model M lit).iext (prop 31) x y ↔ _
  rw [prop_edge,ordinary (by decide),oneBit 31 45 45 (by decide +kernel)]
  have nd : dup 45 = false := by decide
  exact and_congr (samePoint (x := x) (y := nil) nd) (samePoint (x := y) (y := nil) nd)

theorem link (x y : U M) :
    (J).iext ((J).iIri owlOnProperty) x y ↔ x = cls 8 ∧ y = prop 31 := by
  change (model M lit).iext (prop 33) x y ↔ _
  rw [prop_edge,ordinary (by decide),oneBit 33 (cc 8) (pp 31) (by decide +kernel)]
  exact and_congr (samePoint (x := x) (y := cls 8) (by decide : dup (cc 8) = false))
    (samePoint (x := y) (y := prop 31) (by decide : dup (pp 31) = false))

private theorem classes (h : Classes I) : Classes J :=
  ⟨h.allDifferent, h.allDisjointClasses, h.allDisjointProperties, h.annotation,
   h.annotationProperty, h.asymmetricProperty, h.axiomClass, h.rdfsClassMember, h.cls,
   h.dataRange, h.datatype, h.datatypeProperty, h.deprecatedClass, h.deprecatedProperty,
   h.functionalProperty, h.inverseFunctionalProperty, h.irreflexiveProperty, h.literal,
   h.namedIndividual, h.negativePropertyAssertion, h.nothing, h.objectProperty, h.ontology,
   h.ontologyProperty, h.property, h.reflexiveProperty, h.resource,
   ⟨h.rdfsClassMember,fun _ h => h⟩, h.symmetricProperty, h.thing, h.transitiveProperty⟩

private theorem relax (c : Classes I) {q t : WfIri}
    (h : VocabularyTables.Property I q RDFS.rdfProperty owlRestriction t) :
    VocabularyTables.Property I q RDFS.rdfProperty RDFS.rdfsClass t :=
  ⟨h.1,fun x y e => ⟨c.restriction.2 x (h.2 x y e).1,(h.2 x y e).2⟩⟩

private theorem propertyTypes (c : Classes I) (h : Properties I) : Properties J := by
  have onP : VocabularyTables.Property J owlOnProperty RDFS.rdfProperty owlRestriction
      RDFS.rdfProperty := by
    refine ⟨ClassList.isProperty lit 33,?_⟩
    intro x y hit
    obtain ⟨rfl,rfl⟩ := (link lit x y).mp hit
    exact ⟨ClassList.isClass lit 8,ClassList.isProperty lit 31⟩
  have existsFrom : VocabularyTables.Property J owlSomeValuesFrom RDFS.rdfProperty
      owlRestriction RDFS.rdfsClass := by
    refine ⟨ClassList.isProperty lit 4,?_⟩
    intro x y hit
    have typed := (subC_edge x y).mp ((prop_edge lit 4 x y).mp hit)
    exact ⟨(classOf lit 0 x).mpr typed.1,(classOf lit 0 y).mpr typed.2.1⟩
  exact ⟨relax lit c h.allValuesFrom, h.annotatedProperty, h.annotatedSource, h.annotatedTarget,
    h.assertionProperty, h.backwardCompatibleWith, h.bottomDataProperty, h.bottomObjectProperty,
    relax lit c h.cardinality, h.comment, h.complementOf, h.datatypeComplementOf, h.deprecated,
    h.differentFrom, h.disjointUnionOf, h.disjointWith, h.distinctMembers, h.equivalentClass,
    h.equivalentProperty, h.hasKey, relax lit c h.hasSelf, relax lit c h.hasValue,
    h.imports, h.incompatibleWith, h.intersectionOf, h.inverseOf, h.isDefinedBy, h.label,
    relax lit c h.maxCardinality, relax lit c h.maxQualifiedCardinality, h.members,
    relax lit c h.minCardinality, relax lit c h.minQualifiedCardinality, relax lit c h.onClass,
    relax lit c h.onDataRange, h.onDatatype, h.oneOf, onP, h.priorVersion, h.propertyChainAxiom,
    h.propertyDisjointWith, relax lit c h.qualifiedCardinality, h.sameAs, h.seeAlso,
    existsFrom, h.sourceIndividual, h.targetIndividual, h.targetValue, h.topDataProperty,
    h.topObjectProperty, h.unionOf, h.versionInfo, h.versionIRI, h.withRestrictions⟩

theorem vocabulary (multiple : Bool) : VocabularyTables J multiple := by
  have h := ClassList.vocabulary lit multiple
  refine ⟨⟨h.parts.datatype,h.parts.dataProperty,h.parts.ontologyProperty,h.parts.annotationProperty⟩,
    classes lit h.classes,propertyTypes lit h.classes h.properties,?_,?_,
    fun ok => relax lit h.classes (h.onPropertiesTyping ok)⟩
  · intro u mem
    have eq : (J).iIri u = (I).iIri u :=
      (fixed_data (.inl mem)).trans (ClassList.fixed_data (.inl mem)).symm
    unfold Member
    rw [eq]
    exact h.datatypes u mem
  · intro u mem
    have eq : (J).iIri u = (I).iIri u :=
      (fixed_data (.inr mem)).trans (ClassList.fixed_data (.inr mem)).symm
    unfold Member
    rw [eq]
    exact h.facets u mem

#print axioms fixed_data
#print axioms fixed_ordinal
#print axioms rows
#print axioms loop
#print axioms link
#print axioms vocabulary
end L4Factoidal.OWL.RdfBased.Model.Expanded.SingletonRole
