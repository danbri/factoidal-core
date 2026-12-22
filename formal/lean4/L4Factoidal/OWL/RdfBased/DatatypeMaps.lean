/-
OWL 2 RDF-Based Semantics (2012), Definition 4.1 and the additional
D-interpretation requirements of §4.2.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#Datatype_Maps

All datatypes in a map use one carrier of values so that value spaces
can overlap. The standard datatype meanings are parameters, separate
from any lexical reader, and extra name-datatype pairs are allowed.
-/
import L4Factoidal.OWL.RdfBased.Interpretations

namespace L4Factoidal.OWL.RdfBased.DatatypeMaps
open L4Factoidal.RDF RL VocabularyTables

/-- The domain of L2V is the lexical space. A data value need not have
a lexical form. F2V is specified only for pairs in the facet space. -/
structure Datatype (A : Type) where
  value : A → Prop
  lexical : String → Option A
  inSpace : ∀ s x, lexical s = some x → value x
  facet : WfIri → A → Prop
  restricts : WfIri → A → A → Prop
  subset : ∀ f v x, facet f v → restricts f v x → value x

variable {A : Type}

def Datatype.Agrees (d e : Datatype A) : Prop :=
  (∀ x, d.value x ↔ e.value x) ∧ (∀ s, d.lexical s = e.lexical s) ∧
  (∀ f v, d.facet f v ↔ e.facet f v) ∧
  ∀ f v, d.facet f v → ∀ x, d.restricts f v x ↔ e.restricts f v x

/-- A function makes the condition that no name appears twice explicit. -/
abbrev Map (A : Type) := WfIri → Option (Datatype A)

/-- The specified meanings of Table 3.3, including the usual numerical
interpretation of nonnegative integers. These laws constrain a supplied
reference. They do not implement the 33 datatype definitions. -/
structure Reference (A : Type) where
  meaning : WfIri → Datatype A
  facets : ∀ u ∈ datatypeNames, ∀ f v, (meaning u).facet f v → f ∈ facetNames
  values : ∀ u ∈ datatypeNames, ∀ f v, (meaning u).facet f v →
    ∃ w ∈ datatypeNames, (meaning w).value v
  nat : Nat → A
  injective : ∀ n m, nat n = nat m → n = m
  nonnegative : ∀ x, (meaning xsdNonNegativeInteger).value x ↔ ∃ n, nat n = x

/-- Definition 4.1. Agreement on the named datatypes leaves the rest
of the map unrestricted. -/
def Admissible (ref : Reference A) (m : Map A) : Prop :=
  ∀ u ∈ datatypeNames, ∃ d, m u = some d ∧ d.Agrees (ref.meaning u)

theorem extend {ref : Reference A} {m m' : Map A} (ok : Admissible ref m)
    (same : ∀ u ∈ datatypeNames, m' u = m u) : Admissible ref m' :=
  fun u hu => by rw [same u hu]; exact ok u hu

/-- The constraining value belongs to some value space. Neither the
chosen datatype nor a lexical spelling for that value is prescribed. -/
def CoversFacets (m : Map A) : Prop :=
  ∀ u d, m u = some d → ∀ f v, d.facet f v → ∃ w e, m w = some e ∧ e.value v

theorem standard_covers {ref : Reference A} {m : Map A} (ok : Admissible ref m)
    (onlyStandard : ∀ u d, m u = some d → u ∈ datatypeNames) : CoversFacets m := by
  intro u d mem f v facet
  have hu := onlyStandard u d mem
  obtain ⟨d',eq,agree⟩ := ok u hu
  rw [mem] at eq
  cases eq
  obtain ⟨w,hw,val⟩ := ref.values u hu f v ((agree.2.2.1 f v).mp facet)
  obtain ⟨e,he,ag⟩ := ok w hw
  exact ⟨w,e,he,(ag.1 v).mpr val⟩

/-- Represent the IRIs and typed literals in V. The RDF background
is responsible for plain literals and the edition-specific relation
between RDF syntax and the shared literal carrier. -/
structure Vocabulary where
  iri : WfIri → Prop
  typed : WfLiteral → Prop

/-- Coverage on the typed-literal fragment of the shared carrier.
Mapped datatype IRIs extend V (RDF Semantics §5.1). Plain literals,
including untagged strings, have their own category in Spec2004Terms. -/
def Vocabulary.Covers (v : Vocabulary) (m : Map A) (g : GraphDen) : Prop :=
  let name := fun x => v.iri x ∨ ∃ d, m x = some d
  ∀ t ∈ g, (match t.s with
    | .iri x => name x
    | .bnode _ => True) ∧ name t.p ∧
      match t.o with
      | .iri x => name x
      | .bnode _ => True
      | .literal l => v.typed l ∧ l.val.langTag = none ∧ l.val.direction = none
      | .tripleTerm .. => False

/-- §4.2 refers to the denoted datatype. A datatype IRI outside the
map can co-denote a resource named in it. -/
def Reads (m : Map A) (v : Vocabulary) (i : RDF.Interp) (l : WfLiteral) (x : A) : Prop :=
  (v.iri l.val.datatype ∨ ∃ d, m l.val.datatype = some d) ∧
  ∃ u d, m u = some d ∧ i.iIri u = i.iIri l.val.datatype ∧
    d.lexical l.val.lexicalForm = some x

/-- Connect the abstract map to the common universe IR. Only values of
the supplied map need a faithful representation in this universe. -/
structure RealisesValues (ref : Reference A) (m : Map A) (iri : WfIri → Prop)
    (i : RDF.Interp) (p : Parameters i) (embed : A → i.idom) : Prop where
  covers : CoversFacets m
  facetsInVocabulary : ∀ u d, m u = some d → ∀ f v, d.facet f v → iri f
  faithful : ∀ u d w e x y, m u = some d → m w = some e → d.value x → e.value y →
    embed x = embed y → x = y
  values : ∀ u d, m u = some d → ∀ y, icext i y (i.iIri u) ↔ ∃ x, d.value x ∧ embed x = y
  numbers : ∀ n, p.numbers.value n = embed (ref.nat n)
  space : ∀ u d, m u = some d → ∀ f y,
    p.facets.space (i.iIri u) f y ↔ ∃ v, d.facet f v ∧ embed v = y
  restrictions : ∀ u d, m u = some d → ∀ f v, d.facet f v → ∀ y,
    p.facets.values (i.iIri u) f (embed v) y ↔ ∃ x, d.restricts f v x ∧ embed x = y

/-- Add literal interpretation on the shared typed-literal fragment. -/
structure Realises (ref : Reference A) (m : Map A) (vocab : Vocabulary)
    (i : RDF.Interp) (p : Parameters i) (embed : A → i.idom) : Prop
    extends RealisesValues ref m vocab.iri i p embed where
  literals : ∀ l, vocab.typed l → ∀ x, Reads m vocab i l x → i.iLit l = embed x
  invalid : ∀ l, vocab.typed l → (¬ ∃ x, Reads m vocab i l x) →
    ¬ icext i (i.iLit l) (i.iIri RDFS.rdfsLiteral)

theorem literal_value_iff {ref : Reference A} {m : Map A} {v : Vocabulary}
    {i : RDF.Interp} {p : Parameters i} {embed : A → i.idom}
    (h : Realises ref m v i p embed) (tables : SemanticTables i p) {l : WfLiteral}
    (typed : v.typed l) (visible : ∀ u d, m u = some d → icext i (i.iIri u) (i.iIri RDFS.rdfsDatatype)) :
    icext i (i.iLit l) (i.iIri RDFS.rdfsLiteral) ↔ ∃ x, Reads m v i l x := by
  constructor
  · exact fun mem => Classical.byContradiction (fun bad => h.invalid l typed bad mem)
  · rintro ⟨x,scope,u,d,entry,alias,read⟩
    rw [h.literals l typed x ⟨scope,u,d,entry,alias,read⟩]
    exact (tables.vocabulary.parts.datatype _ (visible u d entry)).2 _
      ((h.values u d entry _).mpr ⟨x,d.inSpace _ _ read,rfl⟩)

/-- Supply the remaining RDF, RDFS and D-interpretation conditions as
a relation for the chosen RDF vocabulary. Fixing the reference keeps
the same datatype requirements in consistency and entailment. -/
def background (ref : Reference A) (required : Vocabulary → Prop)
    (rdf : Map A → Vocabulary → (i : RDF.Interp) → (A → i.idom) → Prop) :
    Background (Map A) Vocabulary where
  includesVocabulary v := required v ∧ (∀ u ∈ datatypeNames, v.iri u) ∧ (∀ f ∈ facetNames, v.iri f)
  covers m v := v.Covers m
  interprets m v i p := Admissible ref m ∧ ∃ embed, rdf m v i embed ∧ Realises ref m v i p embed

#print axioms literal_value_iff
#print axioms extend
#print axioms standard_covers
end L4Factoidal.OWL.RdfBased.DatatypeMaps
