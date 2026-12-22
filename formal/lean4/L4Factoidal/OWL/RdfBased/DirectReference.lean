/-
OWL 2 RDF-Based Semantics (2012) §§3.3–3.4, Definition 4.1.
OWL 2 Direct Semantics §2.1 and Structural Specification §4.
RDF Semantics (2004) §5.1, RDF Concepts (2004) §5.1 and errata.

A sufficient construction on a supplied standard datatype map.
The caller supplies the meanings of all 33 datatypes, including all
legal facets. These laws record the additional conditions needed by
the bridge. They do not characterise all the external standards or
establish that a particular implementation conforms to them.
-/
import L4Factoidal.OWL.RdfBased.DirectMap
import L4Factoidal.OWL.RdfBased.Rdf2004
import L4Factoidal.OWL.DirectXmlLiteral

namespace L4Factoidal.OWL.RdfBased.DirectReference
open L4Factoidal.RDF Spec2004 RL VocabularyTables

variable {A : Type} {D : DS.DatatypeMap A}

/-- The carrier includes datatype entities as well as values. Aliases
are permitted when their datatype meanings agree. The RDF assignment
of plain literals is total, so the string encoding must be injective
even outside the datatype's lexical space. The IRI and language tag
syntax of the RDF graph are external parameters. -/
structure Source (D : DS.DatatypeMap A) where
  names : D.names = Struct.DL.StandardDatatype
  code : WfIri → A
  coherent : ∀ u v, D.names u → D.names v → code u = code v →
    (DirectMap.meaning D u).Agrees (DirectMap.meaning D v)
  facets : ∀ u, D.names u → ∀ f, Struct.DL.NormativeFacet u f ↔ ∃ x, D.facetSpace u f x
  arguments : ∀ u f x, D.facetSpace u f x → ∃ v, D.space v x
  real : DS.Numeric.RealValue → A
  numeric : DS.Numeric.Agrees D real
  strings : DS.Strings.Laws D
  raw : ∀ a b, strings.encode a = strings.encode b → a = b
  absoluteIRI : WfIri → Prop
  languageTag : String → Prop
  xmlSyntax : DS.XmlLiteral.Syntax
  scope : XmlScope A
  schemaIncludes : ∀ u, D.names u → u.val.startsWith "http://www.w3.org/2001/XMLSchema#" →
    ∀ x, D.space u x → scope.schema x

namespace Source
variable (S : Source D)

theorem names_iff (S : Source D) (u : WfIri) : D.names u ↔ u ∈ datatypeNames := by
  rw [S.names,DirectMap.standard_iff]

def reference : DatatypeMaps.Reference A where
  meaning := DirectMap.meaning D
  facets u hu f x hx :=
    DirectMap.facet_mem ((S.facets u ((S.names_iff u).mpr hu) f).mpr ⟨x,hx⟩)
  values := by
    intro u _ f x hx
    obtain ⟨v,hv⟩ := S.arguments u f x hx
    exact ⟨v,(S.names_iff v).mp (D.space_name hv),hv⟩
  nat := DirectMap.nat S.real
  injective := DirectMap.nat_injective S.numeric
  nonnegative := DirectMap.nonnegative S.numeric

/-- Recover the meaning of any named datatype from its entity.
The representative may be any alias. Unnamed entities get no entry. -/
private noncomputable def lookup (a : A) : Option (DatatypeMaps.Datatype A) := by
  classical
  exact if h : ∃ u, D.names u ∧ S.code u = a then some (DirectMap.meaning D h.choose) else none

private theorem lookup_code {u : WfIri} (hu : D.names u) :
    ∃ d, S.lookup (S.code u) = some d ∧ d.Agrees (DirectMap.meaning D u) := by
  have h : ∃ v, D.names v ∧ S.code v = S.code u := ⟨u,hu,rfl⟩
  unfold lookup
  rw [dif_pos h]
  exact ⟨_,rfl,S.coherent _ _ h.choose_spec.1 hu h.choose_spec.2⟩

/-- RDF abstract syntax has already normalised valid language tags.
Here the raw tag is retained, including on inputs outside that syntax. -/
def plain (p : Plain) : A :=
  S.strings.encode (match p.language with
    | none => .text p.text
    | some tag => .tagged p.text tag)

theorem plain_injective (a b : Plain) : S.plain a = S.plain b → a = b := by
  intro h
  have eq := S.raw _ _ h
  rcases a with ⟨s,_ | tag⟩ <;> rcases b with ⟨t,_ | lang⟩ <;> cases eq <;> rfl

noncomputable def data : Data A where
  entry u := if u ∈ datatypeNames then some (S.code u) else none
  plain := S.plain
  value a x := ∃ d, S.lookup a = some d ∧ d.value x
  lexical a s := (S.lookup a).bind fun d => d.lexical s
  plain_injective := S.plain_injective
  inSpace := by
    intro u a _ s x read
    obtain ⟨d,hd,hx⟩ := Option.bind_eq_some_iff.mp read
    exact ⟨d,hd,d.inSpace s x hx⟩

theorem entry {u : WfIri} {a : A} :
    S.data.entry u = some a ↔ D.names u ∧ S.code u = a := by
  simp [data,S.names_iff]

theorem value {u : WfIri} (hu : D.names u) (x : A) :
    S.data.value (S.code u) x ↔ D.space u x := by
  obtain ⟨d,hd,h⟩ := S.lookup_code hu
  simp only [data,hd,Option.some.injEq,exists_eq_left']
  exact h.1 x

theorem lexical {u : WfIri} (hu : D.names u) (s : String) :
    S.data.lexical (S.code u) s = D.lexical u s := by
  obtain ⟨d,hd,h⟩ := S.lookup_code hu
  simp only [data,hd,Option.bind_some]
  exact h.2.1 s

/-- Besides plain strings, exclude the value spaces given by the
selected RDF reading. For the corrected reading this includes unrelated
datatypes in the map and the external spaces in the supplied scope. -/
def excluded (r : Reading) (x : A) : Prop :=
  (∃ t, S.strings.encode (.text t) = x) ∨ S.scope.excluded S.data r x

variable (r : Reading) (xml : DS.XmlLiteral.Laws S.xmlSyntax (S.excluded r) D)

include xml in
theorem xml_conditions : S.data.Xml S.xmlSyntax.lexical (S.scope.excluded S.data r) where
  present := ⟨_,S.entry.mpr ⟨xml.name,rfl⟩⟩
  domain := by
    intro d hd t
    obtain ⟨hu,rfl⟩ := S.entry.mp hd
    simp only [S.lexical hu]
    exact (xml.domain t).symm
  injective := by
    intro d hd t s x
    obtain ⟨hu,rfl⟩ := S.entry.mp hd
    simp only [S.lexical hu]
    exact xml.injective
  onto := by
    intro d hd x
    obtain ⟨hu,rfl⟩ := S.entry.mp hd
    simp only [S.lexical hu,S.value hu]
    exact xml.onto x
  strings := by
    intro d hd t
    obtain ⟨hu,rfl⟩ := S.entry.mp hd
    intro h
    exact xml.disjoint _ ((S.value hu _).mp h) (.inl ⟨t,rfl⟩)
  disjoint := by
    intro d hd x bad h
    obtain ⟨hu,rfl⟩ := S.entry.mp hd
    exact xml.disjoint x ((S.value hu x).mp h) (.inr bad)

theorem string_value (s : String) (x : A) (h : D.lexical xsdString s = some x) :
    x = S.data.plain ⟨s,none⟩ := by
  obtain ⟨v,hv,rfl⟩ := (S.strings.lexical (.inl rfl)).mp h
  rcases hv with ⟨_,_,rfl⟩ | ⟨eq,_⟩
  · rfl
  · exact False.elim ((by decide : xsdString ≠ DS.rdfPlainLiteral) eq)

end Source

variable (S : Source D) (r : Reading) (xml : DS.XmlLiteral.Laws S.xmlSyntax (S.excluded r) D)

/-- The map has exactly the named entries of the supplied standard.
In particular, a partial Direct map cannot supply default meanings. -/
noncomputable def spec (S : Source D) (r : Reading)
    (xml : DS.XmlLiteral.Laws S.xmlSyntax (S.excluded r) D) : Rdf2004.Specification A where
  absoluteIRI := S.absoluteIRI
  languageTag := S.languageTag
  canonical := S.xmlSyntax.lexical
  reading := r
  scope := S.scope
  data := S.data
  xml := S.xml_conditions r xml
  ref := S.reference
  map u := if u ∈ datatypeNames then some (DirectMap.meaning D u) else none
  standard u hu := ⟨_,if_pos hu,fun _ => Iff.rfl,fun _ => rfl,
    fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
  entries u := by simp [Source.data]
  meaning := by
    intro u d h
    split at h
    · rename_i hu
      cases h
      have named := (S.names_iff u).mpr hu
      exact ⟨_,S.entry.mpr ⟨named,rfl⟩,S.value named,S.lexical named⟩
    · contradiction
  schemaIncludes u hu := S.schemaIncludes u ((S.names_iff u).mpr hu)
  strings := S.string_value
  real := DirectMap.real_empty S.numeric

theorem mapped {u : WfIri} {d : DatatypeMaps.Datatype A} :
    (spec S r xml).map u = some d ↔ D.names u ∧ DirectMap.meaning D u = d := by
  simp [spec,S.names_iff]

theorem standardOnly (u : WfIri) (d : DatatypeMaps.Datatype A)
    (h : (spec S r xml).map u = some d) : u ∈ datatypeNames :=
  (S.names_iff u).mp ((mapped S r xml).mp h).1

theorem entry {u : WfIri} {a : A} :
    (spec S r xml).data.entry u = some a ↔ D.names u ∧ S.code u = a :=
  S.entry

theorem value {u : WfIri} {a : A} (h : (spec S r xml).data.entry u = some a) (x : A) :
    (spec S r xml).data.value a x ↔ D.space u x := by
  obtain ⟨hu,rfl⟩ := S.entry.mp h
  exact S.value hu x

theorem lexical {u : WfIri} {a : A} (h : (spec S r xml).data.entry u = some a) (s : String) :
    (spec S r xml).data.lexical a s = D.lexical u s := by
  obtain ⟨hu,rfl⟩ := S.entry.mp h
  exact S.lexical hu s

theorem facet {u : WfIri} {d : DatatypeMaps.Datatype A}
    (h : (spec S r xml).map u = some d) (f : WfIri) (b : A) :
    d.facet f b ↔ D.facetSpace u f b := by
  obtain ⟨_,rfl⟩ := (mapped S r xml).mp h
  exact Iff.rfl

theorem restriction {u : WfIri} {d : DatatypeMaps.Datatype A}
    (h : (spec S r xml).map u = some d) (f : WfIri) (b x : A) :
    d.restricts f b x ↔ D.facetExtension u f b x := by
  obtain ⟨_,rfl⟩ := (mapped S r xml).mp h
  exact Iff.rfl

/-- Negative control for the partial witness. It lacks rdf:XMLLiteral
as well as nine other required names. -/
theorem time_incomplete (T : DS.Strings.Tags) : ¬ Nonempty (Source (DS.Time.witness T)) := by
  rintro ⟨source⟩
  have req := (source.names_iff rdfXMLLiteral).mpr (by decide +kernel)
  have absent := ((DirectMap.time_names T _).mp req).2
  apply absent
  have mem : rdfXMLLiteral.val ∈ DirectMap.missing.map Subtype.val := by
    rw [DirectMap.missing_names]
    simp
  obtain ⟨u,hu,eq⟩ := List.mem_map.mp mem
  exact (Subtype.ext eq : u = rdfXMLLiteral) ▸ hu

#print axioms Source.names_iff
#print axioms Source.reference
#print axioms Source.xml_conditions
#print axioms Source.string_value
#print axioms spec
#print axioms mapped
#print axioms standardOnly
#print axioms entry
#print axioms value
#print axioms lexical
#print axioms facet
#print axioms restriction
#print axioms time_incomplete
end L4Factoidal.OWL.RdfBased.DirectReference
