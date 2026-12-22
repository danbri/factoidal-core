/-
RDF Semantics §5.1 and RDF Concepts §5.1 (10 February 2004).
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/#dtype_interp
https://www.w3.org/TR/2004/REC-rdf-concepts-20040210/#section-XMLLiteral

External specifications supply the particular sets and functions.
The laws here do not select an XML canonicaliser or a datatype reader.
-/
import L4Factoidal.RDF.Spec2004

namespace L4Factoidal.RDF.Spec2004
open L4Factoidal.RDFS

/-- A common carrier records the identity of datatype entities, values
and plain literals across interpretations. Two names can name the same
datatype. The lexical space is the domain of the partial function L2V. -/
structure Data (A : Type) where
  entry : WfIri → Option A
  plain : Plain → A
  value : A → A → Prop
  lexical : A → String → Option A
  plain_injective : ∀ x y, plain x = plain y → x = y
  inSpace : ∀ u d, entry u = some d → ∀ s x, lexical d s = some x → value d x

variable {A : Type} {D : Data A} {v : Vocabulary} {i : Interp}
  {l : Assignment i} {embed : A → i.idom}

/-- W3C errata to Concepts §5.1 and Semantics §5.1 change both the
XML disjointness requirement and the effective vocabulary of D.
https://www.w3.org/2001/sw/RDFCore/errata#concept-xmlliteral
https://www.w3.org/2001/sw/RDFCore/errata#rdf-mt -/
inductive Reading where
  | published
  | corrected
  deriving DecidableEq, Repr

/-- The external datatype standards determine the value spaces. The
corrected text includes other present and future datatypes except
future subtypes and supertypes of rdf:XMLLiteral. 'related' records
those exceptions for entries of this map. -/
structure XmlScope (A : Type) where
  schema : A → Prop
  other : A → Prop
  related : A → Prop

def XmlScope.excluded (scope : XmlScope A) (D : Data A) (reading : Reading) (x : A) : Prop :=
  scope.schema x ∨ (reading = .corrected ∧ (scope.other x ∨
    ∃ u d, D.entry u = some d ∧ D.entry rdfXMLLiteral ≠ some d ∧ ¬ scope.related d ∧ D.value d x))

/-- The particular canonical forms and other value spaces are external
parameters. The bijection and disjointness are obligations. -/
structure Data.Xml (D : Data A) (canonical : String → Prop) (excluded : A → Prop) : Prop where
  present : ∃ d, D.entry rdfXMLLiteral = some d
  domain : ∀ d, D.entry rdfXMLLiteral = some d → ∀ t,
    canonical t ↔ ∃ x, D.lexical d t = some x
  injective : ∀ d, D.entry rdfXMLLiteral = some d → ∀ t s x,
    D.lexical d t = some x → D.lexical d s = some x → t = s
  onto : ∀ d, D.entry rdfXMLLiteral = some d → ∀ x, D.value d x → ∃ t, D.lexical d t = some x
  strings : ∀ d, D.entry rdfXMLLiteral = some d → ∀ t, ¬ D.value d (D.plain ⟨t,none⟩)
  disjoint : ∀ d, D.entry rdfXMLLiteral = some d → ∀ x, excluded x → ¬ D.value d x

/-- RDF 2004 §5.1 separately requires both spaces to be nonempty.
Semantic extensions can have their own requirements on the spaces. -/
def Data.InhabitedSpaces (D : Data A) : Prop :=
  ∀ u d, D.entry u = some d → (∃ t x, D.lexical d t = some x) ∧ ∃ x, D.value d x

def Data.Active (D : Data A) (v : Vocabulary) (x : A) : Prop :=
  (∃ a, v.plain a ∧ D.plain a = x) ∨
  ∃ u d, D.entry u = some d ∧ (d = x ∨ D.value d x)

def Data.xml (D : Data A) (embed : A → i.idom) (t : String) : Option i.idom :=
  (D.entry rdfXMLLiteral).bind fun d => (D.lexical d t).map embed

/-- IS only has a value on names in the interpretation vocabulary.
The datatype URI inside a literal need not be a name of the graph. -/
def Data.Denotes (D : Data A) (v : Vocabulary) (i : Interp) (u : WfIri) (d : A) : Prop :=
  v.iri u ∧ ∃ w, D.entry w = some d ∧ i.iIri w = i.iIri u

def Data.Reads (D : Data A) (v : Vocabulary) (i : Interp) (t : Typed) (x : A) : Prop :=
  ∃ d, D.Denotes v i t.datatype d ∧ D.lexical d t.text = some x

/-- The four extra conditions of §5.1. V here is the effective vocabulary,
already extended with all names from D. The validity conditions on a
particular datatype map are separate from its interpretation conditions. -/
structure DConditions (D : Data A) (v : Vocabulary) (l : Assignment i)
    (embed : A → i.idom) : Prop extends Rdfs v l (D.xml (i := i) embed) where
  expanded : ∀ u d, D.entry u = some d → v.iri u
  faithful : ∀ x y, D.Active v x → D.Active v y → embed x = embed y → x = y
  plainValue : ∀ a, v.plain a → l.plain a = embed (D.plain a)
  namesDatatype : ∀ u d, D.entry u = some d → i.iIri u = embed d
  extension : ∀ u d, D.entry u = some d → ∀ y,
    icext i y (i.iIri u) ↔ ∃ x, D.value d x ∧ embed x = y
  valid : ∀ t, v.typed t → ∀ x, D.Reads v i t x → l.typed t = embed x
  invalid : ∀ t, v.typed t → ∀ d, D.Denotes v i t.datatype d → D.lexical d t.text = none →
    ¬ TypeOf i (l.typed t) rdfsLiteral
  datatype : ∀ u d, D.entry u = some d → TypeOf i (i.iIri u) rdfsDatatype

/-- DConditions already requires every mapped name. The correction
also includes every well-typed literal using such a name, even without
an occurrence in the input. There is no such requirement for aliases. -/
def Data.LiteralCoverage (D : Data A) (reading : Reading) (v : Vocabulary) : Prop :=
  reading = .corrected → ∀ u d, D.entry u = some d → ∀ s x, D.lexical d s = some x →
    v.typed ⟨s,u⟩

/-- The RDF 2004 reading. OWL 2 reuses DConditions and specifies the
datatype spaces separately in its own §4.1. -/
def DInterpretation (D : Data A) (canonical : String → Prop) (scope : XmlScope A) (reading : Reading)
    (v : Vocabulary) (l : Assignment i) (embed : A → i.idom) : Prop :=
  D.Xml canonical (scope.excluded D reading) ∧ D.InhabitedSpaces ∧
    D.LiteralCoverage reading v ∧ DConditions D v l embed

theorem DInterpretation.published {canonical : String → Prop} {scope : XmlScope A}
    (sem : DInterpretation D canonical scope .corrected v l embed) :
    DInterpretation D canonical scope .published v l embed := by
  obtain ⟨xml,spaces,_,sem⟩ := sem
  refine ⟨{xml with disjoint := ?_},spaces,by intro h; contradiction,sem⟩
  rintro d hd x (hx | ⟨h,_⟩)
  · exact xml.disjoint d hd x (.inl hx)
  · contradiction

namespace DConditions
variable (model : DConditions D v l embed)
include model

theorem denotes {u d} (entry : D.entry u = some d) : D.Denotes v i u d :=
  ⟨model.expanded u d entry,u,entry,rfl⟩

theorem unique {u d e} (a : D.Denotes v i u d) (b : D.Denotes v i u e) : d = e := by
  obtain ⟨_,w,hw,ew⟩ := a
  obtain ⟨_,z,hz,ez⟩ := b
  exact model.faithful d e (.inr ⟨w,d,hw,.inl rfl⟩) (.inr ⟨z,e,hz,.inl rfl⟩)
    (by rw [← model.namesDatatype _ _ hw,← model.namesDatatype _ _ hz,ew,ez])

/-- The LV bound follows from the RDFS datatype and subclass conditions. -/
theorem value_literal {u d x} (entry : D.entry u = some d) (member : D.value d x) :
    TypeOf i (embed x) rdfsLiteral :=
  (model.subClass _ _ (model.literal _ (model.datatype u d entry))).2.2 _
    ((model.extension u d entry _).mpr ⟨x,member,rfl⟩)

theorem reads_literal {t x} (typed : v.typed t) (read : D.Reads v i t x) :
    TypeOf i (l.typed t) rdfsLiteral := by
  rw [model.valid t typed x read]
  obtain ⟨d,⟨_,w,entry,_⟩,lex⟩ := read
  exact model.value_literal entry (D.inSpace _ _ entry _ _ lex)

/-- RDF alone requires a recognised datatype for this equivalence. -/
theorem known_iff {t d} (typed : v.typed t) (known : D.Denotes v i t.datatype d) :
    TypeOf i (l.typed t) rdfsLiteral ↔ ∃ x, D.lexical d t.text = some x := by
  constructor
  · intro mem
    cases h : D.lexical d t.text with
    | none => exact (model.invalid _ typed d known h mem).elim
    | some x => exact ⟨x,rfl⟩
  · rintro ⟨x,hit⟩
    exact model.reads_literal typed ⟨d,known,hit⟩
end DConditions

#print axioms DInterpretation.published
#print axioms DConditions.unique
#print axioms DConditions.value_literal
#print axioms DConditions.known_iff
end L4Factoidal.RDF.Spec2004
