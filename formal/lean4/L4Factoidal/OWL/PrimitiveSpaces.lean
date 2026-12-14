/-
XML Schema 1.1 Part 2 §2.2.3 and OWL 2 Structural Specification §§4.1–4.4.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

Three disjoint families in the OWL data domain. Subsets within a family
can overlap. The text family here covers xsd:string and rdf:PlainLiteral.
This projection says nothing about the remaining datatypes.
-/
import L4Factoidal.OWL.NumericSemantics
import L4Factoidal.OWL.BooleanSemantics
import L4Factoidal.OWL.StringSemantics

namespace L4Factoidal.OWL.DS.Primitive
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary

inductive Kind where
  | number | text | boolean
  deriving DecidableEq

def kind (dt : WfIri) : Option Kind :=
  if RealFamily dt.val then some .number
  else if dt = xsdString ∨ dt = rdfPlainLiteral then some .text
  else if dt = xsdBoolean then some .boolean
  else none

variable {V Obj Data : Type}

structure Disjoint (D : DatatypeMap V) : Prop where
  name : ∀ {dt k}, kind dt = some k → D.names dt
  apart : ∀ {t u a b}, kind t = some a → kind u = some b → a ≠ b →
    ∀ y, D.space t y → ¬ D.space u y
  strings : Nonempty (Strings.Laws D)
  numbers : ∃ e, Numeric.Agrees D e
  booleans : ∃ e, BooleanSemantics.Agrees D e

namespace Disjoint
variable {D : DatatypeMap V} (laws : Disjoint D)
  {v : Vocabulary D} (I : Interpretation v Obj Data)

include laws

theorem disjoint {t u : WfIri} {a b : Kind}
    (ht : kind t = some a) (hu : kind u = some b) (diff : a ≠ b) (y : Data) :
    I.datatype t y → ¬ I.datatype u y := by
  rw [I.agrees _ (laws.name ht), I.agrees _ (laws.name hu)]
  rintro ⟨x, hx, rfl⟩ ⟨z, hz, eq⟩
  cases I.injective hz hx eq
  exact laws.apart ht hu diff _ hx hz

theorem string {l : WfLiteral} (dt : (literalTerm l).1 = xsdString)
    (dir : l.val.direction = none) (txt : Strings.Text (literalTerm l).2) :
    I.datatype xsdString (I.literal l) := by
  obtain ⟨s⟩ := laws.strings
  have val : D.value l = some (s.encode (.text (literalTerm l).2)) := by
    rw [DatatypeMap.value, if_pos dir, dt]
    exact (s.lexical (.inl rfl)).mpr ⟨_, .inl ⟨rfl, txt, rfl⟩, rfl⟩
  rw [I.literal_of_value val, I.agrees _ (laws.name (dt := xsdString) (k := .text) (by decide))]
  exact ⟨_, dt ▸ DatatypeMap.value_mem val, rfl⟩

theorem numeric {l : WfLiteral} {q : Rat} (h : Numeric.code l = some q) :
    I.datatype (literalTerm l).1 (I.literal l) := by
  obtain ⟨e, a⟩ := laws.numbers
  rw [a.literal I h]
  have mem := Numeric.code_mem h
  exact (a.datatype_iff I (Numeric.space_name mem) _).mpr mem

theorem boolean {l : WfLiteral} {b : Bool} (dt : (literalTerm l).1 = xsdBoolean)
    (dir : l.val.direction = none) (h : BooleanSemantics.lexical (literalTerm l).2 = some b) :
    I.datatype xsdBoolean (I.literal l) := by
  obtain ⟨e, a⟩ := laws.booleans
  have val : D.value l = some (e b) := by
    rw [DatatypeMap.value, if_pos dir, dt, a.lexical_eq, h]
    rfl
  rw [I.literal_of_value val, BooleanSemantics.datatype_iff a I]
  exact ⟨b, rfl⟩

end Disjoint
#print axioms Disjoint.numeric
#print axioms Disjoint.boolean
#print axioms Disjoint.disjoint
#print axioms Disjoint.string

end L4Factoidal.OWL.DS.Primitive
