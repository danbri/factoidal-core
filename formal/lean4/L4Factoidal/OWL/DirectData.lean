/-
OWL 2 Direct Semantics §2.1, second edition, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/#Vocabulary
OWL 2 Structural Specification §§4 and 5.7.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

Datatype maps are parameters of the semantics. The carrier V represents
data values. Equality on V means identity of values, so e.g. the two
floating-point zeros must be distinct elements. A data domain may
contain additional values. Vocabulary membership places no finiteness
condition on the sets of names, literals or facets.
-/
import L4Factoidal.RDF.Terms
import L4Factoidal.OWL.StructuralSpec

namespace L4Factoidal.OWL.DS

open L4Factoidal.RDF

def thing : WfIri := ⟨"http://www.w3.org/2002/07/owl#Thing", rfl⟩
def nothing : WfIri := ⟨"http://www.w3.org/2002/07/owl#Nothing", rfl⟩
def topObject : WfIri := ⟨"http://www.w3.org/2002/07/owl#topObjectProperty", rfl⟩
def bottomObject : WfIri := ⟨"http://www.w3.org/2002/07/owl#bottomObjectProperty", rfl⟩
def topData : WfIri := ⟨"http://www.w3.org/2002/07/owl#topDataProperty", rfl⟩
def bottomData : WfIri := ⟨"http://www.w3.org/2002/07/owl#bottomDataProperty", rfl⟩
def rdfsLiteral : WfIri := ⟨"http://www.w3.org/2000/01/rdf-schema#Literal", rfl⟩
def rdfPlainLiteral : WfIri :=
  ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#PlainLiteral", rfl⟩

/-- Structural Specification §5.7. Expand the tagged abbreviation on
the shared RDF carrier. A bare string in Functional-Style Syntax must
already have been expanded to a PlainLiteral with a trailing @. An
explicit xsd:string term retains its own datatype. Valid language tags
are assumed. OWL 2 has no abbreviation with a base direction. -/
def literalTerm (l : WfLiteral) : WfIri × String :=
  match l.val.direction, l.val.langTag with
  | none, some tag => (rdfPlainLiteral, l.val.lexicalForm ++ "@" ++ tag)
  | _, _ => (l.val.datatype, l.val.lexicalForm)

/-- NDT, value spaces, lexical mapping LS, facet spaces NFS and the
facet test. NLS is exactly the domain of LS. Each constraining pair
determines a subset of the base datatype by `facetExtension` below. -/
structure DatatypeMap (V : Type) where
  names : WfIri → Prop
  space : WfIri → V → Prop
  lexical : WfIri → String → Option V
  facetSpace : WfIri → WfIri → V → Prop
  facet : WfIri → V → V → Prop
  excludesLiteral : ¬ names rdfsLiteral
  space_name : ∀ {dt v}, space dt v → names dt
  lexical_mem : ∀ {dt s v}, lexical dt s = some v → space dt v
  facet_name : ∀ {dt f v}, facetSpace dt f v → names dt

namespace DatatypeMap

def empty (V : Type) : DatatypeMap V where
  names _ := False
  space _ _ := False
  lexical _ _ := none
  facetSpace _ _ _ := False
  facet _ _ _ := False
  excludesLiteral := id
  space_name h := h
  lexical_mem h := nomatch h
  facet_name h := h

variable {V : Type} (D : DatatypeMap V)

def lexicalSpace (dt : WfIri) (s : String) : Prop :=
  ∃ v, D.lexical dt s = some v

/-- The range of the lexical mapping lies in the value space. -/
theorem lexical_total {dt : WfIri} {s : String} (h : D.lexicalSpace dt s) :
    ∃ v, D.lexical dt s = some v ∧ D.space dt v := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, hv, D.lexical_mem hv⟩

theorem lexical_none {dt : WfIri} (h : ¬ D.names dt) (s : String) :
    D.lexical dt s = none := by
  cases e : D.lexical dt s with
  | none => rfl
  | some _ => exact False.elim (h (D.space_name (D.lexical_mem e)))

/-- Direct Semantics §2.1 writes FS(F,v) as a subset of DT. The same
(F,v) can belong to the facet spaces of several datatypes. Structural
Specification §4.1 Table 4 takes the numbers in the value space of
*that* DT, for both owl:real and owl:rational. Thus we use the common
test `facet` inside each base space, as in the intersection of Direct
Semantics Table 3. Requiring one raw test to be a subset of every
applicable base would discard irrational results for owl:real. -/
def facetExtension (dt f : WfIri) (v x : V) : Prop :=
  D.space dt x ∧ D.facet f v x

theorem facet_mem {dt f : WfIri} {v x : V} (h : D.facetExtension dt f v x) :
    D.space dt x := h.1

/-- The OWL 2 agreement condition, relative to a supplied reference
datatype map on the same universe of values. Only the shared names
require agreement. The corresponding lexical spaces agree because
the two lexical maps have identical domains. -/
def AgreesWith (standard : DatatypeMap V) : Prop :=
  ∀ dt, D.names dt → standard.names dt →
    D.space dt = standard.space dt ∧
    D.lexical dt = standard.lexical dt ∧
    D.facetSpace dt = standard.facetSpace dt ∧
    ∀ f v, D.facetSpace dt f v →
      D.facetExtension dt f v = standard.facetExtension dt f v

/-- Interpretation of typed literals on the shared term carrier.
An absent value excludes this term from VLT. -/
def value (l : WfLiteral) : Option V :=
  if l.val.direction = none then
    D.lexical (literalTerm l).1 (literalTerm l).2
  else none

variable {D} {l : WfLiteral}

theorem value_direction (h : D.value l ≠ none) : l.val.direction = none := by
  unfold value at h
  split at h
  · assumption
  · contradiction

theorem value_mem {v : V} (h : D.value l = some v) :
    D.space (literalTerm l).1 v := by
  unfold value at h
  split at h
  · exact D.lexical_mem h
  · contradiction

theorem value_tagged {tag : String} (d : l.val.direction = none)
    (t : l.val.langTag = some tag) :
    D.value l = D.lexical rdfPlainLiteral (l.val.lexicalForm ++ "@" ++ tag) := by
  simp [value, literalTerm, d, t]

end DatatypeMap

/-- A vocabulary over D. VLT and VFA are determined by D alone.
The five independent sets quantify over the respective syntactic sorts.
Further OWL 2 DL typing restrictions are separate from this definition. -/
structure Vocabulary {V : Type} (D : DatatypeMap V) where
  classes : WfIri → Prop
  objects : WfIri → Prop
  data : WfIri → Prop
  individuals : Struct.Individual → Prop
  datatypes : WfIri → Prop
  hasThing : classes thing
  hasNothing : classes nothing
  hasTopObject : objects topObject
  hasBottomObject : objects bottomObject
  hasTopData : data topData
  hasBottomData : data bottomData
  hasLiteral : datatypes rdfsLiteral
  hasNames : ∀ {dt}, D.names dt → datatypes dt

namespace Vocabulary

def minimal {V : Type} (D : DatatypeMap V) : Vocabulary D where
  classes c := c = thing ∨ c = nothing
  objects p := p = topObject ∨ p = bottomObject
  data p := p = topData ∨ p = bottomData
  individuals _ := False
  datatypes dt := dt = rdfsLiteral ∨ D.names dt
  hasThing := .inl rfl
  hasNothing := .inr rfl
  hasTopObject := .inl rfl
  hasBottomObject := .inr rfl
  hasTopData := .inl rfl
  hasBottomData := .inr rfl
  hasLiteral := .inl rfl
  hasNames h := .inr h

variable {V : Type} {D : DatatypeMap V}

/-- VLT. A new datatype in VDT outside NDT has no typed literals. -/
def literals (_vocab : Vocabulary D) (l : WfLiteral) : Prop :=
  ∃ v, D.value l = some v

/-- VFA. The datatype of the constraining literal need not be the
base datatype whose facet space admits the constraining pair. -/
def facets (_vocab : Vocabulary D) (f : WfIri) (l : WfLiteral) : Prop :=
  ∃ v, D.value l = some v ∧ ∃ dt, D.facetSpace dt f v

theorem literal_name {voc : Vocabulary D} {l : WfLiteral} (h : voc.literals l) :
    D.names (literalTerm l).1 := by
  obtain ⟨_, hv⟩ := h
  exact D.space_name (DatatypeMap.value_mem hv)

theorem facet_literal {voc : Vocabulary D} {f : WfIri} {l : WfLiteral}
    (h : voc.facets f l) : voc.literals l := by
  obtain ⟨v, hv, _⟩ := h
  exact ⟨v, hv⟩

end Vocabulary

#print axioms DatatypeMap.lexical_total
#print axioms DatatypeMap.lexical_none
#print axioms DatatypeMap.facet_mem
#print axioms DatatypeMap.value_direction
#print axioms DatatypeMap.value_mem
#print axioms DatatypeMap.value_tagged
#print axioms Vocabulary.literal_name
#print axioms Vocabulary.facet_literal

end L4Factoidal.OWL.DS
