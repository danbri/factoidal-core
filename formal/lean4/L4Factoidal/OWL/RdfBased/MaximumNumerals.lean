/-
OWL 2 RDF-Based Semantics, Table 5.6, and Structural Specification
§4.1. Cardinality bounds use values of
xsd:nonNegativeInteger. A different datatype may denote the same
number. We check equality in the shared real family, including the
lexical and value-space constraints on the datatype in the document.
-/
import L4Factoidal.OWL.RdfBased.JointDatatypes
import L4Factoidal.OWL.NumericCode

namespace L4Factoidal.OWL.RdfBased.MaximumNumerals
open L4Factoidal.RDF Spec2004
open Struct.DL.DatatypeVocabulary (RealFamily)

def check (t : Typed) (n : Nat) : Bool :=
  decide (RealFamily t.datatype.val) &&
    decide (DS.Numeric.readLexical t.datatype t.text = some ((n : Int) : Rat))

def checkTerm (u : Term) (n : Nat) : Bool :=
  match u with
  | .literal l => check ⟨l.val.lexicalForm,l.val.datatype⟩ n
  | _ => false

/-- Propose a number of any size. Acceptance via checkTerm separately
checks integrality, sign, lexical form and datatype membership. -/
def candidate : Term → Nat
  | .literal l =>
    match DS.Numeric.readLexical l.val.datatype l.val.lexicalForm with
    | some x => x.num.toNat
    | none => 0
  | _ => 0

/-- The numeral link already holds at the level of a supplied Direct
reference, before embedding values in any one interpretation. -/
theorem numeral {A : Type} {D : DS.DatatypeMap A} (S : DirectReference.Source D)
    {t : Typed} {n : Nat} (ok : check t n = true) :
    S.data.entry t.datatype = some (S.code t.datatype) ∧
    S.data.lexical (S.code t.datatype) t.text = some (S.reference.nat n) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,DS.Numeric.readLexical_eq] at ok
  have name := S.numeric.name (dt := t.datatype) ok.1
  refine ⟨S.entry.mpr ⟨name,rfl⟩,?_⟩
  rw [S.lexical name,(S.numeric.agreement _ name ok.1).2.1]
  simp only [DS.Numeric.fragment,ok.2,Option.map_some]
  rfl

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
  {r : Reading} {multiple : Bool} {v : Vocabulary} {i : RDF.Interp} {l : Assignment i}
  {p : Parameters i} {embed : JointDatatypes.Domain o → i.idom} {n : Nat}

theorem sound {t : Typed}
    (model : Rdf2004.Interpretation (JointDatatypes.rdf o iri tag r) multiple v l p embed)
    (typed : v.typed t) (ok : check t n = true) : l.typed t = p.numbers.value n := by
  obtain ⟨entry,lex⟩ := numeral (JointDatatypes.source o iri tag) ok
  rw [model.values.numbers]
  exact model.rdf.valid t typed _ ⟨_,model.rdf.denotes entry,lex⟩

/-- The projection identifies a bare RDF 2004 string with a typed
xsd:string. Neither reading, nor a tagged plain literal, can pass
the numeric check. No choice between the preimages is required. -/
theorem term {a : BnodeAssignment i.idom} {u : Term}
    {obj : Object} {pg : obj.Projectable}
    (model : Rdf2004.Interpretation (JointDatatypes.rdf o iri tag r) multiple v l p embed)
    (cover : v.CoversObject obj) (proj : obj.project pg = u)
    (ok : checkTerm u n = true) : l.object a obj = p.numbers.value n := by
  subst u
  rcases obj with _ | _ | ⟨s,_ | _⟩ | t
  · contradiction
  · contradiction
  · exact (Bool.false_ne_true ok).elim
  · exact (Bool.false_ne_true ok).elim
  · exact sound (t := t) model cover ok

#guard check ⟨"0",RL.xsdNonNegativeInteger⟩ 0
#guard check ⟨"-0",RL.xsdNonNegativeInteger⟩ 0
#guard check ⟨"+001",RL.xsdIntIri⟩ 1
#guard check ⟨"1.0",xsdDecimal⟩ 1
#guard check ⟨"3/3",DS.Numeric.rationalIRI⟩ 1
#guard !check ⟨"1.0",xsdInteger⟩ 1
#guard !check ⟨"1",xsdBoolean⟩ 1
#guard !check ⟨"0",xsdDouble⟩ 0
#guard !check ⟨"1",xsdInteger⟩ 0
#guard !checkTerm (.literal (Literal.string "1")) 1
#guard !checkTerm (.bnode "0") 0

#print axioms numeral
#print axioms sound
#print axioms term
end L4Factoidal.OWL.RdfBased.MaximumNumerals
