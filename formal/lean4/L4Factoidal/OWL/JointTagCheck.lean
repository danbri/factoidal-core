/-
The OWL 2 langtag production in the joint datatype map. Require
the edition only in the theorem. Both editions recognise the same
tags and the RFC 4647 filtering policy is irrelevant to membership.
-/
import L4Factoidal.OWL.DirectStringCheck
import L4Factoidal.OWL.JointFragments

namespace L4Factoidal.OWL.JointTagCheck
open L4Factoidal.RDF DS RdfBased.JointDatatypes JointFragments JointScope

/-- Apply the lexical map to the expanded literal. OWL 2 has no
directional language strings. -/
def expanded (l : WfLiteral) : Option Strings.Value :=
  if l.val.direction = none then
    DirectStringCheck.decode (literalTerm l).1 (literalTerm l).2
  else none

/-- Check the original tag before expanding. A supplied tag must
itself be a langtag, including when its last component looks like a
legal suffix for an explicit rdf:PlainLiteral. -/
def tagOK (l : WfLiteral) : Bool :=
  match l.val.langTag with
  | none => true
  | some t => Bcp47.Check.ordinary t

theorem tagOK_iff (v : Bcp47.Edition) (l : WfLiteral) :
    tagOK l = true ↔ ∀ t ∈ l.val.langTag, Bcp47.langtag v t := by
  unfold tagOK
  cases l.val.langTag <;> simp [Bcp47.Check.ordinary_iff v]

def read (l : WfLiteral) : Option Strings.Value :=
  if tagOK l then expanded l else none

theorem read_iff (v : Bcp47.Edition) (l : WfLiteral) (x : Strings.Value) :
    read l = some x ↔ Strings.DenotesForm v l x := by
  rw [Strings.denotesForm_iff,← tagOK_iff v,read,expanded]
  by_cases dir : l.val.direction = none <;> cases tagOK l <;>
    simp [dir,DirectStringCheck.decode_iff v]

variable {o : Options} {v : Bcp47.Edition} (tags : o.tags = Strings.bcp47 v)
include tags

/-- Exact agreement for both the abbreviation and explicit lexical
forms, including absence of a value. Other datatypes are separate. -/
theorem expanded_value (l : WfLiteral)
    (kind : (literalTerm l).1 = xsdString ∨ (literalTerm l).1 = rdfPlainLiteral) :
    (expanded l).map ((strings o).lift (inclusion o)).encode = (direct o).value l := by
  unfold expanded DatatypeMap.value
  split
  · exact DirectStringCheck.lexical _ tags kind _
  · rfl

theorem expanded_iff (l : WfLiteral)
    (kind : (literalTerm l).1 = xsdString ∨ (literalTerm l).1 = rdfPlainLiteral) :
    (expanded l).isSome = true ↔ (vocab o).literals l := by
  rw [Vocabulary.literals,← expanded_value tags l kind,← Option.isSome_iff_exists,Option.isSome_map]

/-- Membership in the expanded vocabulary together with the separate
grammar condition on the abbreviation. -/
theorem accepted_iff (l : WfLiteral)
    (kind : (literalTerm l).1 = xsdString ∨ (literalTerm l).1 = rdfPlainLiteral) :
    (read l).isSome = true ↔
      (∀ t ∈ l.val.langTag, Bcp47.langtag v t) ∧ (vocab o).literals l := by
  rw [← expanded_iff tags l kind,← tagOK_iff v,read]
  cases tagOK l <;> simp

/-- All non-language obligations retain their earlier checks. -/
def covers : Requirement → Bool
  | .langtag t => Bcp47.Check.ordinary t
  | other => JointFragments.covers other

theorem tag_iff (t : String) :
    covers (.langtag t) = true ↔ Requirement.Holds o (.langtag t) := by
  rw [covers,Requirement.Holds,tags]
  exact Bcp47.Check.ordinary_iff v t

def check (p : Struct.Ontology) := (requirements p).all covers

omit tags in
theorem check_congr {p q : Struct.Ontology} (same : ∀ a, a ∈ p.axioms ↔ a ∈ q.axioms) :
    check p = check q := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,List.all_eq_true,requirements_congr same]

omit tags in
theorem preserves {p : Struct.Ontology} (ok : JointFragments.check p = true) : check p = true := by
  apply List.all_eq_true.mpr
  intro r hr
  have old := List.all_eq_true.mp ok r hr
  cases r <;> first | exact old | contradiction

theorem met (law : Laws o) {needs : Needs} (ok : needs.all covers = true) : Met o needs := by
  intro r hr
  have hit := List.all_eq_true.mp ok r hr
  cases r with
  | patterns => exact law.supports
  | xml _ => exact XmlContentCheck.sound_in law.content hit
  | langtag t => exact (tag_iff tags t).mp hit
  | unsupported => contradiction

theorem sound (law : Laws o) {p : Struct.Ontology} (ok : check p = true) :
    StructuralCheck.InScope (vocab o) p := scope o (met tags law ok)

omit tags in
theorem on_parameters (version : Bcp47.Edition) (mode : PlainFacets.Filtering)
    {p : Struct.Ontology} (ok : check p = true) :
    StructuralCheck.InScope (vocab (parameters version mode)) p :=
  sound (v := version) rfl (parameters_laws version mode) ok

#print axioms tagOK_iff
#print axioms read_iff
#print axioms accepted_iff
#print axioms expanded_value
#print axioms expanded_iff
#print axioms tag_iff
#print axioms check_congr
#print axioms preserves
#print axioms met
#print axioms sound
#print axioms on_parameters
end L4Factoidal.OWL.JointTagCheck
