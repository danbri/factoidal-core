/-
A resource and property interpretation for OWL 2 RDF-Based Semantics
§§3.3–3.4 and 5. The additional datatype and facet names have distinct
resources here. Ontologies, named individuals, annotations and axioms
have universal extensions. Literal assignments remain parameters.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Edges
import L4Factoidal.RDF.ContainerMembership

namespace L4Factoidal.OWL.RdfBased.Model.Expanded
open L4Factoidal.RDF VocabularyTables

variable {M : Family}

/-- Screen the namespaces before comparing complete IRIs. Byte 21
distinguishes XSD (1), OWL (2) and RDF (9). The only additional OWL
names begin with r, the RDF names with Pl, X or l. A positive result
always leads to an exact membership test. -/
private def candidate (u : WfIri) : Bool :=
  let bs := u.val.toByteArray.data.toList
  bs[21]? == some 49 || (bs[21]? == some 50 && bs[30]? == some 114) ||
    (bs[21]? == some 57 && (bs[43]? == some 88 || bs[43]? == some 108 ||
      (bs[43]? == some 80 && bs[44]? == some 108)))

private theorem covers : ∀ u ∈ datatypeNames ++ facetNames, candidate u = true := by
  decide +kernel

/-- Tables 4.1 and 5.2 permit IX = IR and IOAP = IP. This witness
also gives Axiom and Annotation the universal extension. The annotation
links admit every pair, whereas labels and comments admit every pair
with a literal value as object. These choices permit annotations on
arbitrary resources without requiring them in other interpretations.

As in Model.name, the underscore at offset 43 covers all rdf:_n.
Initial bytes after the OWL and RDFS namespaces screen comparisons.
The exact name equalities below also check each positive lookup. -/
def basePoint (u : WfIri) : Point :=
  let bs := u.val.toByteArray.data.toList
  if bs[43]? == some 95 then pp 24 else
  if (bs[30]? == some 79 && u == owlOntology) ||
      (bs[30]? == some 78 && u == owlNamedIndividual) ||
      (bs[30]? == some 65 && (u == owlAnnotation || u == owlAxiom)) then cc 4 else
  if bs[30]? == some 65 && u == RL.owlAnnotationProperty then cc 1 else
  if bs[30]? == some 97 &&
      (u == owlAnnotatedSource || u == owlAnnotatedTarget || u == owlAnnotatedProperty) then
    pp 13 else
  if (bs[37]? == some 99 && u == RDFS.rdfsComment) ||
      (bs[37]? == some 108 && u == RDFS.rdfsLabel) then pp 14 else
    point (Model.name u)

/-- Give the model a supply of names for its additional classes.
This is a choice for one witness, with no semantic requirement on
URNs. A name here does not add an entry to the datatype map. -/
def classAlias (u : WfIri) : Bool :=
  u.val.toByteArray.data.toList.take 4 == "urn:".toByteArray.data.toList

def name (u : WfIri) : U M :=
  if candidate u && datatypeNames.contains u then .dt u else
  if candidate u && facetNames.contains u then .facet u else
  if classAlias u then .dt u else
    .base (basePoint u)

theorem name_ontology : name (M := M) owlOntology = cls 4 := rfl
theorem name_namedIndividual : name (M := M) owlNamedIndividual = cls 4 := rfl

theorem name_annotation : name (M := M) owlAnnotation = cls 4 := rfl
theorem name_axiom : name (M := M) owlAxiom = cls 4 := rfl
theorem name_annotationProperty : name (M := M) RL.owlAnnotationProperty = cls 1 := rfl
theorem name_annotatedSource : name (M := M) owlAnnotatedSource = prop 13 := rfl
theorem name_annotatedTarget : name (M := M) owlAnnotatedTarget = prop 13 := rfl
theorem name_annotatedProperty : name (M := M) owlAnnotatedProperty = prop 13 := rfl
theorem name_comment : name (M := M) RDFS.rdfsComment = prop 14 := rfl
theorem name_label : name (M := M) RDFS.rdfsLabel = prop 14 := rfl

theorem name_datatype {u : WfIri} (h : u ∈ datatypeNames) :
    name (M := M) u = .dt u := by
  simp [name,covers u (List.mem_append_left _ h),h]

private theorem separate : ∀ u ∈ facetNames, datatypeNames.contains u = false := by
  decide +kernel

theorem name_facet {u : WfIri} (h : u ∈ facetNames) :
    name (M := M) u = .facet u := by
  rw [name,separate _ h]
  simp [covers u (List.mem_append_right _ h),h]

theorem name_base {u : WfIri} (d : u ∉ datatypeNames) (f : u ∉ facetNames)
    (ordinary : classAlias u = false) : name (M := M) u = .base (basePoint u) := by
  simp [name,d,f,ordinary]

theorem name_classAlias {u : WfIri} (fresh : classAlias u = true) :
    name (M := M) u = .dt u := by
  have no : u ∉ facetNames := by
    intro mem
    have protectedNames : facetNames.all (fun t => !classAlias t) = true := by decide +kernel
    have other := List.all_eq_true.mp protectedNames u mem
    simp [fresh] at other
  simp [name,no,fresh]

private theorem unmarked :
    ∀ u ∈ datatypeNames ++ facetNames, u.val.toByteArray.data.toList[43]? ≠ some 95 := by
  decide +kernel

/-- No ordinal after the RDF namespace and underscore can coincide
with a datatype or facet. This applies to every positive decimal. -/
theorem member_name {u : WfIri} (h : IsRdfMemberIri u) :
    name (M := M) u = prop 24 := by
  have mark : u.val.toByteArray.data.toList[43]? = some 95 := by
    obtain ⟨n,eq,_⟩ := h
    rw [eq]
    simp only [rdfMemberIriStr,String.toByteArray_append,ByteArray.data_append,
      Array.toList_append,List.append_assoc]
    have len : rdfNamespace.toByteArray.data.toList.length = 43 := by decide +kernel
    rw [← len,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  have d : u ∉ datatypeNames := fun g => unmarked u (List.mem_append_left _ g) mark
  have f : u ∉ facetNames := fun g => unmarked u (List.mem_append_right _ g) mark
  have ordinary : classAlias u = false := by
    obtain ⟨n,eq,_⟩ := h
    have len : 4 ≤ (rdfNamespace ++ "_").toByteArray.data.toList.length := by decide +kernel
    rw [classAlias,eq,rdfMemberIriStr,String.toByteArray_append,ByteArray.data_append,
      Array.toList_append,List.take_append_of_le_length len]
    decide +kernel
  rw [name_base d f ordinary, basePoint]
  simp only [mark,beq_self_eq_true,if_true]
  rfl

def relation (r x y : U M) : Prop := ∃ q, r = property q ∧ rel q x y

def IP (x : U M) := member 1 x
def IC (x : U M) := member 0 x

/-- The arbitrary literal assignment does not enter the proofs below.
A corresponding RDF 2004 literal assignment and datatype laws must be
provided separately. -/
abbrev model (M : Family) (lit : WfLiteral → U M) : RDF.Interp where
  idom := U M
  idomWit := nil
  iIri := name
  iext := relation
  iLit := lit
  iTt _ _ _ := nil

variable (lit : WfLiteral → U M)

theorem property_edge (q : Property) (x y : U M) :
    (model M lit).iext (property q) x y ↔ rel q x y := by
  constructor
  · rintro ⟨r,eq,hit⟩
    exact (property_injective eq).symm ▸ hit
  · exact fun hit => ⟨q,rfl,hit⟩

theorem prop_edge (p : Pred) (x y : U M) :
    (model M lit).iext (prop p) x y ↔ edge p x y :=
  property_edge lit (.inl p) x y

theorem facet_edge (f : WfIri) (x y : U M) :
    (model M lit).iext (.facet f) x y ↔ facetEdge f x y :=
  property_edge lit (.inr f) x y

theorem edge_ip {r x y : U M} (h : (model M lit).iext r x y) : IP r := by
  obtain ⟨q,rfl,_⟩ := h
  exact (member_ip _).mpr ⟨q,rfl⟩

theorem name_type : name (M := M) RDFS.rdfType = prop 0 := rfl

theorem icext_iff (x y : U M) : icext (model M lit) x y ↔ typ x y :=
  (prop_edge lit 0 x y).trans (type_edge x y)

theorem classOf (c : Kind) (x : U M) : icext (model M lit) x (cls c) ↔ member c x :=
  (icext_iff lit x _).trans (type_cls c x)

theorem ip (x : U M) : icext (model M lit) x ((model M lit).iIri RDFS.rdfProperty) ↔
    ∃ p, x = property p :=
  (classOf lit 1 x).trans (member_ip x)

theorem ic (x : U M) : icext (model M lit) x ((model M lit).iIri RDFS.rdfsClass) ↔
    (∃ c, x = cls c) ∨ ∃ t, x = .dt t :=
  (classOf lit 0 x).trans (member_ic x)

#print axioms name_classAlias
#print axioms name_ontology
#print axioms name_namedIndividual
#print axioms name_annotation
#print axioms name_axiom
#print axioms name_annotationProperty
#print axioms name_annotatedSource
#print axioms name_annotatedTarget
#print axioms name_annotatedProperty
#print axioms name_label
#print axioms name_comment
#print axioms name_datatype
#print axioms name_facet
#print axioms member_name
#print axioms property_edge
#print axioms edge_ip
#print axioms icext_iff
#print axioms classOf
#print axioms ip
#print axioms ic
end L4Factoidal.OWL.RdfBased.Model.Expanded
