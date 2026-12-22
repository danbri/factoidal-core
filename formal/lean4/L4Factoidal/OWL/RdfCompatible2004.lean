/-
OWL Semantics and Abstract Syntax, 10 February 2004, §§4.2, 5.2–5.4.
https://www.w3.org/TR/2004/REC-owl-semantics-20040210/mapping.html#disallowed_vocabulary
https://www.w3.org/TR/2004/REC-owl-semantics-20040210/rdfs.html#rdf_nil_rdf
https://www.w3.org/TR/2004/REC-owl-semantics-20040210/rdfs.html#5.4

The additional interpretation conditions are relative to the common
§5.2 RDF-compatible semantics. A literal transcription of the printed
DL conditions is kept distinct from §3 Direct Semantics.
-/
import L4Factoidal.OWL.Conformance2004

namespace L4Factoidal.OWL.Conformance.OWL2004.RdfCompatible

def rdf (s : String) := "http://www.w3.org/1999/02/22-rdf-syntax-ns#" ++ s
def rdfs (s : String) := "http://www.w3.org/2000/01/rdf-schema#" ++ s
def owl (s : String) := "http://www.w3.org/2002/07/owl#" ++ s

/-- §4.2. This is a particular vocabulary, not a namespace test. -/
def Disallowed (u : String) : Prop :=
  u ∈ ["type", "Property", "nil", "List", "first", "rest"].map rdf ∨
  u ∈ ["domain", "range", "Resource", "Datatype", "Class", "subClassOf",
        "subPropertyOf", "member", "Container", "ContainerMembershipProperty"].map rdfs ∨
  u ∈ ["AllDifferent", "allValuesFrom", "AnnotationProperty", "cardinality",
        "Class", "complementOf", "DataRange", "DatatypeProperty", "DeprecatedClass",
        "DeprecatedProperty", "differentFrom", "disjointWith", "distinctMembers",
        "equivalentClass", "equivalentProperty", "FunctionalProperty", "hasValue",
        "intersectionOf", "InverseFunctionalProperty", "inverseOf", "maxCardinality",
        "minCardinality", "ObjectProperty", "oneOf", "onProperty", "Ontology",
        "OntologyProperty", "Restriction", "sameAs", "someValuesFrom",
        "SymmetricProperty", "TransitiveProperty", "unionOf"].map owl

/-- The ten sets in §5.4, in order. IOR is a subset of IOC and
does not occur as another part in that table. -/
inductive Part where
  | literal | individual | cls | datatype | objectProperty | datatypeProperty
  | annotationProperty | ontologyProperty | list | ontology
  deriving DecidableEq, Repr

/-- Projection of the RDF interpretation needed by the two tables.
R is the entire resource domain. Names below are all in the required
vocabulary. Values of SI outside that vocabulary are immaterial. -/
structure View (R : Type) where
  denote : String → R
  property : R → Prop
  literalValue : R → Prop
  extension : R → R → R → Prop

variable {R : Type} (i : View R)

def View.member (i : View R) (u : String) (x : R) : Prop :=
  i.extension (i.denote (rdf "type")) x (i.denote u)

def View.part (i : View R) : Part → R → Prop
  | .literal => i.literalValue
  | .individual => i.member (owl "Thing")
  | .cls => i.member (owl "Class")
  | .datatype => i.member (rdfs "Datatype")
  | .objectProperty => i.member (owl "ObjectProperty")
  | .datatypeProperty => i.member (owl "DatatypeProperty")
  | .annotationProperty => i.member (owl "AnnotationProperty")
  | .ontologyProperty => i.member (owl "OntologyProperty")
  | .list => i.member (rdf "List")
  | .ontology => i.member (owl "Ontology")

/-- §5.2, final URI row of the parts table, in the SI(E) ∈ column. -/
def NilRow : Prop := i.part .list (i.denote (rdf "nil"))

/-- §5.2 sequences are finite ordered paths. The same RDF node can
admit more than one reading. In the zero-length case the element
condition is vacuous, for every choice of C. -/
inductive Sequence (i : View R) (C : R → Prop) : R → List R → Prop where
  | nil : Sequence i C (i.denote (rdf "nil")) []
  | cons {head x tail xs} : i.part .list head →
      i.extension (i.denote (rdf "first")) head x → C x →
      i.extension (i.denote (rdf "rest")) head tail →
      Sequence i C tail xs → Sequence i C head (x :: xs)

def OneOf (x l : R) : Prop := i.extension (i.denote (owl "oneOf")) x l

/-- §5.2, further conditions on owl:oneOf and the two corresponding
comprehension rows. The definition takes the printed n = 0 case
literally for both kinds of sequence. -/
structure EnumerationRows (i : View R) : Prop where
  classes : ∀ l xs, Sequence i (i.part .individual) l xs →
    ∃ x, i.part .cls x ∧ OneOf i x l
  datatypes : ∀ l xs, Sequence i (i.part .literal) l xs →
    ∃ x, i.part .datatype x ∧ OneOf i x l
  classType : ∀ l xs, Sequence i (i.part .individual) l xs →
    ∀ x, OneOf i x l → i.part .cls x
  datatypeType : ∀ l xs, Sequence i (i.part .literal) l xs →
    ∀ x, OneOf i x l → i.part .datatype x

/-- §5.3. In Full the OWL universe is identified with the RDF one. -/
structure FullConditions (i : View R) : Prop where
  individuals : ∀ x, i.part .individual x
  properties : i.part .objectProperty = i.property
  classes : i.part .cls = i.member (rdfs "Class")

/-- §5.4. The parameter exposes exactly which excluded names are
being used. The published table refers to all of §4.2. -/
structure Separation (i : View R) (excluded : String → Prop) : Prop where
  disjoint : ∀ a b, a ≠ b → ∀ x, i.part a x → ¬ i.part b x
  outside : ∀ v, excluded v → ∀ a, ¬ i.part a (i.denote v)

theorem nil_excluded (ok : NilRow i) {excluded : String → Prop}
    (sep : Separation i excluded) : ¬ excluded (rdf "nil") :=
  fun mem => sep.outside _ mem .list ok

theorem disallowed_nil : Disallowed (rdf "nil") :=
  .inl (List.mem_map.mpr ⟨"nil",by decide,rfl⟩)

/-- The printed constraints cannot hold simultaneously, independently
of every other §5.2 condition, vocabulary extension or choice of map. -/
theorem printed_conflict (ok : NilRow i) : ¬ Separation i Disallowed :=
  fun sep => nil_excluded i ok sep disallowed_nil

/-- Independent of the disallowed vocabulary, the empty sequence
forces a single resource to belong to both IOC and IDC. This follows
from a single comprehension witness and an implication on its edge. -/
theorem empty_enumeration (rows : EnumerationRows i) :
    ∃ x, i.part .cls x ∧ i.part .datatype x := by
  obtain ⟨x,cls,edge⟩ := rows.classes _ _ .nil
  exact ⟨x,cls,rows.datatypeType _ _ .nil x edge⟩

theorem empty_conflict (rows : EnumerationRows i) (excluded : String → Prop) :
    ¬ Separation i excluded := by
  obtain ⟨x,cls,dt⟩ := empty_enumeration i rows
  exact fun sep => sep.disjoint .cls .datatype (by decide) x cls dt

/-- These modes describe tables in §5. In case of a conflict the
precedence note in §5 directs DL users to §3. The printed branch
is for studying the text, never a checker or test answer. -/
inductive Mode where
  | full | dlAsPrinted
  deriving DecidableEq, Repr

def Additional : Mode → Prop
  | .full => FullConditions i
  | .dlAsPrinted => Separation i Disallowed

/-- Each candidate includes its vocabulary. The supplier gives the
remaining §5.2 conditions (including the D-interpretation requirements,
vocabulary, semantic tables and comprehension) and RDF satisfaction. -/
structure Background (Graph Map I : Type) where
  Resource : I → Type
  view : (j : I) → View (Resource j)
  common : Map → I → Prop
  satisfies : I → Graph → Prop

namespace Background
variable {Graph Map I : Type} (b : Background Graph Map I) (T : Map)
  (mode : Mode) (K Q : Graph → Prop)

def Interpretation (j : I) : Prop :=
  b.common T j ∧ NilRow (b.view j) ∧ EnumerationRows (b.view j) ∧ Additional (b.view j) mode

def Consistent : Prop :=
  ∃ j, b.Interpretation T mode j ∧ ∀ g, K g → b.satisfies j g

/-- Entailment of arbitrary collections. Use a Web.Closure explicitly
when the question concerns the imports closure of a particular graph. -/
def Entails : Prop :=
  ∀ j, b.Interpretation T mode j →
    (∀ g, K g → b.satisfies j g) → ∀ g, Q g → b.satisfies j g

theorem no_printed_dl (j : I) : ¬ b.Interpretation T .dlAsPrinted j :=
  fun h => printed_conflict _ h.2.1 h.2.2.2

theorem no_printed_model : ¬ b.Consistent T .dlAsPrinted K :=
  fun ⟨j,h,_⟩ => b.no_printed_dl T j h

theorem printed_vacuity : b.Entails T .dlAsPrinted K Q :=
  fun j h => False.elim (b.no_printed_dl T j h)

/-- Connect §5.3 to OWL Test Cases §4.1.2 for the Full checker.
The direct branch of the conformance interface remains independent. -/
theorem full_document_iff {Doc Abstract Direct : Type} (s : Syntax Doc Graph Abstract)
    (m : Semantics Graph Abstract Map Direct I)
    (full : ∀ j, m.full T j ↔ b.Interpretation T .full j)
    (graphs : m.satisfiesGraph = b.satisfies) (d : Doc) :
    OWL2004.Consistent s m T d .rdfCompatible ↔
      ∃ g, s.rdfXml d = some g ∧ b.Consistent T .full (s.web.Closure g) := by
  rw [full_iff,graphs]
  constructor
  · rintro ⟨j,g,ok,read,all⟩
    exact ⟨g,read,j,(full j).mp ok,all⟩
  · rintro ⟨g,read,j,ok,all⟩
    exact ⟨j,g,(full j).mpr ok,read,all⟩

#print axioms empty_conflict
#print axioms printed_conflict
#print axioms no_printed_model
#print axioms printed_vacuity
#print axioms full_document_iff

end Background
end L4Factoidal.OWL.Conformance.OWL2004.RdfCompatible
