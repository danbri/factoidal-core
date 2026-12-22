/-
Sufficient checks for literal and facet-argument scope in OWL 2
Direct Semantics §2.1, using Structural Specification §§4.1–4.7.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Datatype_Maps

The datatype of the argument supplies its value. Admissibility is
tested against the facet space of the *restricted* datatype. The
fragment of XSD regular expressions is optional and explicitly
conditioned on support in the external patterns parameter.
-/
import L4Factoidal.OWL.StructuralConditions
import L4Factoidal.OWL.NumericWitness
import L4Factoidal.OWL.RdfBased.JointReadable
import L4Factoidal.OWL.RdfBased.JointPatterns
import L4Factoidal.OWL.PatternReader

namespace L4Factoidal.OWL.JointFacetScope
open L4Factoidal.RDF Struct DS RdfBased RdfBased.JointDatatypes RdfBased.Assembly
open Struct.DL.DatatypeVocabulary (Bound Length)

variable (o : Options)

noncomputable abbrev vocab := DL.allNames (direct o)

/-- Expand the OWL literal abbreviation before testing the lexical
form. External XML and language-tag judgements cannot be inferred. -/
def literal (l : WfLiteral) : Bool :=
  l.val.direction.isNone && JointReadable.check ⟨(literalTerm l).2,(literalTerm l).1⟩

theorem literal_sound {l : WfLiteral} (h : literal l = true) : (vocab o).literals l := by
  obtain ⟨dir,ok⟩ := Bool.and_eq_true_iff.mp h
  unfold DS.Vocabulary.literals DatatypeMap.value
  rw [if_pos (Option.isNone_iff_eq_none.mp dir)]
  exact JointReadable.direct_check o (t := ⟨(literalTerm l).2,(literalTerm l).1⟩) ok

/-- A rational value may belong to several numeric spaces. The
dateTimeStamp space requires a timezone. Float and double are disjoint. -/
private def within (dt : WfIri) (l : WfLiteral) : Bool :=
  (Numeric.readCode l).any (NumericWitness.member dt) ||
  ((literalTerm l).1 == dt && (DS.Floating.format dt).isSome && literal l) ||
  (DS.Time.readCode l).any fun x => decide (Time.accepts dt x.zone)

private theorem within_sound {dt f : WfIri} {l : WfLiteral} (hb : Bound f.val)
    (h : within dt l = true) : Scope.facet (vocab o) dt f l := by
  simp only [within,Bool.or_eq_true,Bool.and_eq_true,Option.any_eq_true,
    Option.isSome_iff_exists,beq_iff_eq,decide_eq_true_eq,Numeric.readCode_eq,
    Time.readCode_eq] at h
  rcases h with (⟨q,val,ok⟩ | ⟨⟨eq,k,hk⟩,lit⟩) | ⟨x,val,accept⟩
  · have m := NumericWitness.member_ok ok
    exact ⟨True.intro,_,(numeric o).value val,
      (numeric o).facet_space ⟨Numeric.space_name m,hb,.inr m⟩⟩
  · obtain ⟨z,value⟩ := literal_sound o lit
    refine ⟨True.intro,z,value,?_⟩
    have mem := DatatypeMap.value_mem value
    rw [eq] at mem
    rw [DS.Floating.format_eq_some.mp hk] at mem ⊢
    obtain ⟨x,hx,rfl⟩ := ((floating o).space_iff k _).mp mem
    exact (floating o).facet_space hx hb
  · exact ⟨True.intro,_,(time o).value val,(time o).facet_space ⟨(Time.code_mem val).1,accept⟩ hb⟩

private theorem text_argument {dt f : WfIri} {x : Time.Domain}
    (h : TextFamilies.arg o.patterns (DirectMap.nat real) encode dt f x) :
    (direct o).facetSpace dt f (Input.embed o.xml x) := by
  apply ((inclusion o).facetSpace_apply (t := dt) (.inr h.1) f x).mpr
  simp only [core,TextFamilies.enrich,if_neg (TextFamilies.apart h.1)]
  exact h

private theorem uri_argument {f : WfIri} {x : Time.Domain}
    (h : ((input o).uriFamily o.patterns).facetSpace AnyUri.iri f (.inl x)) :
    (direct o).facetSpace AnyUri.iri f (Input.embed o.xml x) := by
  have lift : ((input o).uri o.patterns).Embedding (direct o) (Sum.inl ∘ Sum.inl) := by
    unfold direct Input.joint
    apply ((input o).previousInc o.patterns).trans
    apply XmlLiteral.embedding
  have name : ((input o).uriFamily o.patterns).names AnyUri.iri := rfl
  apply (lift.facetSpace_apply (t := AnyUri.iri) (.inr name) f (.inl (.inl x))).mpr
  unfold Input.uri
  exact (DatatypeMap.Family.arguments _ name f _).mpr ⟨_,h,rfl⟩

/-- All length facets take nonnegative integer values. Check the
proposed length by equality to avoid truncating negative or fractional
arguments. -/
private def sized (dt : WfIri) (l : WfLiteral) : Bool :=
  (decide (TextFamilies.Textual dt) || dt == AnyUri.iri || dt == Binary.Format.hex.iri ||
   dt == Binary.Format.base64.iri) &&
  (Numeric.readCode l).any fun q => decide (q = ((q.num.toNat : Int) : Rat))

private theorem sized_sound {dt f : WfIri} {l : WfLiteral} (len : Length f.val)
    (h : sized dt l = true) : Scope.facet (vocab o) dt f l := by
  simp only [sized,Bool.or_eq_true,Bool.and_eq_true,Option.any_eq_true,
    beq_iff_eq,decide_eq_true_eq,Numeric.readCode_eq] at h
  obtain ⟨kind,q,val,eq⟩ := h
  let m := q.num.toNat
  rw [show q = ((m : Int) : Rat) from eq] at val
  refine ⟨True.intro,Input.embed o.xml (DirectMap.nat real m),(numeric o).value val,?_⟩
  rcases kind with ((text|rfl)|rfl)|rfl
  · exact text_argument o ⟨text,.inl ⟨len,m,rfl⟩⟩
  · exact uri_argument o ⟨rfl,.inl ⟨len,m,rfl⟩⟩
  · exact ((binary o).arguments .hex _ _).mpr ⟨len,m,rfl⟩
  · exact ((binary o).arguments .base64 _ _).mpr ⟨len,m,rfl⟩

/-- Either explicit xsd:string or the corresponding untagged
rdf:PlainLiteral spelling. Tagged strings have different values. -/
private def string (l : WfLiteral) : Option String :=
  let s := if l.val.datatype == xsdString then l.val.lexicalForm
    else (l.val.lexicalForm.dropSuffix "@").toString
  if l = Literal.string s ∨ l = Strings.plain s then some s else none

private theorem value {l : WfLiteral} {s : String} (h : string l = some s)
    (txt : Strings.Text s) :
    (direct o).value l = some (Input.embed o.xml (encode (.text s))) := by
  have eq : l = Literal.string s ∨ l = Strings.plain s := by
    unfold string at h
    dsimp only at h
    split at h <;> split at h
    all_goals cases h
    all_goals assumption
  let L := (strings o).lift (inclusion o)
  rcases eq with rfl | rfl
  · exact L.value_string txt
  · exact L.value_plain txt

private def word (usePatterns : Bool) (dt f : WfIri) (l : WfLiteral) : Bool :=
  (string l).any fun s =>
    (usePatterns && f == Pattern.iri &&
      (decide (TextFamilies.Textual dt) || dt == AnyUri.iri) &&
      (Pattern.Reader.read s).isSome) ||
    (dt == rdfPlainLiteral && f == PlainFacets.langRange && decide (PlainFacets.Basic s))

private theorem word_sound {usePatterns : Bool} {dt f : WfIri} {l : WfLiteral}
    (pattern : usePatterns = true → Supports o.patterns)
    (h : word usePatterns dt f l = true) : Scope.facet (vocab o) dt f l := by
  simp only [word,Option.any_eq_true,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq,Option.isSome_iff_exists] at h
  rcases h with ⟨s,hs, (⟨⟨⟨enabled,rfl⟩,kind⟩,q,read⟩ | ⟨⟨rfl,rfl⟩,range⟩)⟩
  · obtain ⟨legal,eq⟩ := Pattern.Reader.read_iff.mp read
    have hr := (pattern enabled).legal q legal
    rw [eq, String.ofList_toList] at hr
    refine ⟨True.intro,_,value o hs (o.patterns.text hr),?_⟩
    rcases kind with text | rfl
    · exact text_argument o ⟨text,.inr (.inl ⟨rfl,s,hr,rfl⟩)⟩
    · exact uri_argument o ⟨rfl,.inr ⟨rfl,s,hr,rfl⟩⟩
  · exact ⟨True.intro,_,value o hs (PlainFacets.text range),
      text_argument o ⟨.inl rfl,.inr (.inr ⟨rfl,rfl,s,range,rfl⟩)⟩⟩

/-- A sufficient scope check. Failure, including lack of a reader for
a particular facet argument, is inconclusive. -/
def facet (usePatterns : Bool) (dt f : WfIri) (l : WfLiteral) : Bool :=
  (decide (Bound f.val) && within dt l) ||
  (decide (Length f.val) && sized dt l) ||
  word usePatterns dt f l

theorem facet_sound {usePatterns : Bool} {dt f : WfIri} {l : WfLiteral}
    (pattern : usePatterns = true → Supports o.patterns)
    (h : facet usePatterns dt f l = true) : Scope.facet (vocab o) dt f l := by
  simp only [facet,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with (⟨hb,h⟩|⟨len,h⟩)|h
  · exact within_sound o hb h
  · exact sized_sound o len h
  · exact word_sound o pattern h

namespace Controls
open Struct.DL.DatatypeVocabulary (xsd)
private def integer (s : String) : WfLiteral := ⟨⟨s,xsdInteger,none,none⟩,rfl⟩
private def decimal (s : String) : WfLiteral := ⟨⟨s,xsdDecimal,none,none⟩,rfl⟩
private def rational (s : String) : WfLiteral := ⟨⟨s,Numeric.rationalIRI,none,none⟩,rfl⟩
private def instant (s : String) : WfLiteral := ⟨⟨s,Time.dateTime,none,none⟩,rfl⟩
private def len : WfIri := ⟨xsd "length",rfl⟩
private def hi := Numeric.maxExclusive
private def byte : WfIri := ⟨xsd "byte",rfl⟩

#guard facet false xsdInteger hi ⟨⟨"5",⟨xsd "int",rfl⟩,none,none⟩,rfl⟩
#guard facet false byte hi (integer "127")
#guard !facet false byte hi (integer "128")
#guard facet false xsdInteger hi (decimal "1.0")
#guard !facet false xsdInteger hi (decimal "1.5")
#guard facet false xsdDecimal hi (rational "1/2")
#guard !facet false xsdDecimal hi (rational "1/3")
#guard facet false Time.dateTimeStamp hi (instant "2000-01-01T00:00:00Z")
#guard !facet false Time.dateTimeStamp hi (instant "2000-01-01T00:00:00")
#guard !facet false DS.Floating.Format.single.iri hi (integer "1")

#guard facet false xsdString len (decimal "2.00")
#guard facet false rdfPlainLiteral ⟨xsd "minLength",rfl⟩ (integer "0")
#guard facet false AnyUri.iri ⟨xsd "maxLength",rfl⟩ (rational "6/2")
#guard facet false Binary.Format.hex.iri len (integer "1")
#guard facet false Binary.Format.base64.iri len (integer "0")
#guard !facet false xsdString len (decimal "2.50")
#guard !facet false xsdString len (integer "-1")
#guard !facet false xsdInteger len (integer "2")

-- The group and alternatives used in the OWL 2 string pattern test.
#guard facet true xsdString Pattern.iri (Literal.string "a(b|c)")
#guard !facet false xsdString Pattern.iri (Literal.string "a(b|c)")
#guard !facet true xsdString Pattern.iri (Literal.string "a*")
#guard facet true AnyUri.iri Pattern.iri (Strings.plain "a(b|c)")
#guard facet false rdfPlainLiteral PlainFacets.langRange (Strings.plain "de-Latn-DE")
#guard facet false rdfPlainLiteral PlainFacets.langRange (Literal.string "*")
#guard !facet false xsdString PlainFacets.langRange (Literal.string "*")
#guard !facet false rdfPlainLiteral PlainFacets.langRange (Literal.string "de-*-DE")
#guard !facet false rdfPlainLiteral PlainFacets.langRange (Strings.typed "de@de")
end Controls

#print axioms literal_sound
#print axioms facet_sound
end L4Factoidal.OWL.JointFacetScope
