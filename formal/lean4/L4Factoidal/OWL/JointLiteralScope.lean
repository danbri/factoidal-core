/-
OWL 2 Structural Specification §§4.3, 4.8 and 5.7, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
https://www.w3.org/TR/2012/REC-rdf-plain-literal-20121211/#Syntax

Sufficient lexical checks on the assembled datatype map. The two
external judgements are recorded on the exact strings used. In
particular, seeing an XML literal in a document is no evidence that
its form satisfies exclusive canonicalisation.
-/
import L4Factoidal.OWL.StructuralConditions
import L4Factoidal.OWL.RdfBased.JointReadable

namespace L4Factoidal.OWL.JointLiteralScope
open L4Factoidal.RDF DS RdfBased RdfBased.JointDatatypes

/-- Lists present finite sets of outstanding judgements. Duplicate
obligations and their order have no significance. -/
structure Support where
  xml : List String
  tags : List String
  deriving DecidableEq

def Support.Valid (s : Support) (o : Options) : Prop :=
  (∀ t ∈ s.xml, o.xml.lexical t) ∧ (∀ t ∈ s.tags, o.tags.langtag t)

theorem Support.Valid.restrict {s t : Support} {o : Options} (h : t.Valid o)
    (xml : s.xml ⊆ t.xml) (tags : s.tags ⊆ t.tags) : s.Valid o :=
  ⟨fun a ha => h.1 a (xml ha),fun a ha => h.2 a (tags ha)⟩

/-- For the abbreviation use the original tag. For an explicit
rdf:PlainLiteral the last @ separates the tag from the content. -/
private def parts (l : WfLiteral) : String × String :=
  match l.val.langTag with
  | some t => (l.val.lexicalForm,t)
  | none =>
    let pieces := l.val.lexicalForm.splitOn "@"
    (String.intercalate "@" pieces.dropLast,pieces.getLast?.getD "")

/-- The complete form is checked again to exclude malformed splits.
The empty suffix is already handled by JointReadable. -/
private def tagged (l : WfLiteral) : Bool :=
  (literalTerm l).1 == rdfPlainLiteral &&
  decide ((parts l).2 ≠ "" ∧ Strings.Text (parts l).1 ∧
    (literalTerm l).2 = (parts l).1 ++ "@" ++ (parts l).2)

/-- External obligations alone. Other datatypes or malformed inputs
can still fail the check when there are no such obligations. -/
def supportOf (l : WfLiteral) : Support :=
  if l.val.direction.isSome then ⟨[],[]⟩
  else if (literalTerm l).1 = rdfXMLLiteral then ⟨[(literalTerm l).2],[]⟩
  else if tagged l then ⟨[],[(parts l).2]⟩
  else ⟨[],[]⟩

def check (s : Support) (l : WfLiteral) : Bool :=
  l.val.direction.isNone &&
    (l.val.langTag.isNone &&
        (JointReadable.check ⟨(literalTerm l).2,(literalTerm l).1⟩ ||
          (literalTerm l).1 == rdfXMLLiteral && decide ((literalTerm l).2 ∈ s.xml)) ||
      tagged l && decide ((parts l).2 ∈ s.tags))

theorem check_mono {s t : Support} (xml : s.xml ⊆ t.xml) (tags : s.tags ⊆ t.tags)
    {l : WfLiteral} (ok : check s l = true) : check t l = true := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok ⊢
  exact ⟨ok.1,ok.2.imp (fun h => h.imp_right fun p => p.imp_right fun q => q.imp_right (fun m => xml m))
    (fun p => p.imp_right (fun m => tags m))⟩

/-- A successful judgement needs at most this literal's own obligations. -/
theorem check_supportOf {s : Support} {l : WfLiteral} (ok : check s l = true) :
    check (supportOf l) l = true := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    Option.isNone_iff_eq_none] at ok ⊢
  obtain ⟨dir,ok⟩ := ok
  refine ⟨dir,?_⟩
  rcases ok with ⟨noneTag,easy | ⟨xml,_⟩⟩ | ⟨tag,_⟩
  · exact .inl ⟨noneTag,.inl easy⟩
  · exact .inl ⟨noneTag,.inr ⟨xml,by simp [supportOf,dir,xml]⟩⟩
  · have plain := beq_iff_eq.mp (Bool.and_eq_true_iff.mp tag).1
    have ne : (literalTerm l).1 ≠ rdfXMLLiteral := plain ▸ (by decide : rdfPlainLiteral ≠ rdfXMLLiteral)
    exact .inr ⟨tag,by simp [supportOf,dir,ne,tag]⟩

variable (o : Options)

/-- Both directions, for the actual XML syntax parameter of this map. -/
theorem xml_iff (text : String) :
    (direct o).lexicalSpace rdfXMLLiteral text ↔ o.xml.lexical text := by
  have laws : XmlLiteral.Laws o.xml (fun x => ∃ a, x = Sum.inl a) (direct o) := by
    unfold direct Assembly.Input.joint
    apply XmlLiteral.laws
  exact laws.domain text

theorem sound {s : Support} (valid : s.Valid o) {l : WfLiteral} (ok : check s l = true) :
    (Struct.DL.allNames (direct o)).literals l := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    Option.isNone_iff_eq_none] at ok
  unfold Vocabulary.literals DatatypeMap.value
  rw [if_pos ok.1]
  rcases ok.2 with ⟨_,easy | ⟨eq,xml⟩⟩ | ⟨tag,ht⟩
  · exact JointReadable.direct_check o (t := ⟨(literalTerm l).2,(literalTerm l).1⟩) easy
  · rw [eq]
    exact (xml_iff o _).mpr (valid.1 _ xml)
  · simp only [tagged,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at tag
    obtain ⟨dt,_,text,form⟩ := tag
    rw [dt,form]
    let L := (strings o).lift (inclusion o)
    exact ⟨_,L.value_tagged (t := (parts l).2) text (valid.2 _ ht)⟩

/-- Check a supplied abbreviation tag in its own right. Expansion
can otherwise turn a malformed tag into the end of the text. -/
theorem tag_valid {s : Support} (valid : s.Valid o) {l : WfLiteral} (ok : check s l = true)
    {t : String} (given : l.val.langTag = some t) : o.tags.langtag t := by
  have mem : t ∈ s.tags := by
    simp only [check,given,Option.isNone_some,Bool.false_and,Bool.false_or,
      Bool.and_eq_true,decide_eq_true_eq] at ok
    simpa only [parts,given] using ok.2.2
  exact valid.2 t mem

#print axioms tag_valid
#print axioms Support.Valid.restrict
#print axioms check_mono
#print axioms check_supportOf
#print axioms xml_iff
#print axioms sound
end L4Factoidal.OWL.JointLiteralScope
