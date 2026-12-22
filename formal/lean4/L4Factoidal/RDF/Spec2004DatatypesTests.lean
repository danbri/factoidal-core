/-
RDF Semantics (2004), §5.1. Model control for an unrecognised datatype.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/#dtype_interp

This exercises the interpretation conditions with abstract external
parameters. The two chosen canonical strings and the schema predicate
below are simplified parameters for the example.
The initial vocabulary has no plain or XML literals. The second adds
both well-typed XML literals as required by the errata. The datatype
carrier distinguishes every plain literal and both XML values.
-/
import L4Factoidal.RDF.Spec2004Entailment

namespace L4Factoidal.RDF.Spec2004.DatatypeTests
open L4Factoidal.RDFS

private abbrev Carrier := Sum Plain Bool
private def label (b : Bool) : String := if b then "a" else "b"
private def canonical (s : String) : Prop := ∃ b, s = label b
private def schema (x : Carrier) : Prop := ∃ a, x = .inl a

private def read (s : String) : Option Carrier :=
  if s = "a" then some (.inr true)
  else if s = "b" then some (.inr false) else none

private theorem read_iff (s : String) (x : Carrier) :
    read s = some x ↔ ∃ b, x = .inr b ∧ s = label b := by
  constructor
  · unfold read
    split
    · intro h
      cases h
      exact ⟨true,rfl,by assumption⟩
    · split
      · intro h
        cases h
        exact ⟨false,rfl,by assumption⟩
      · intro h
        contradiction
  · rintro ⟨b,rfl,rfl⟩
    cases b <;> rfl

-- The named datatype happens to be one of its values. No constraint
-- of §5.1 separates datatype entities from all literal values.
private def dm : Data Carrier where
  entry u := if u = rdfXMLLiteral then some (.inr true) else none
  plain := Sum.inl
  value _ x := ∃ b, x = .inr b
  lexical _ := read
  plain_injective _ _ := Sum.inl.inj
  inSpace _ _ _ s x h := by
    obtain ⟨b,eq,_⟩ := (read_iff s x).mp h
    exact ⟨b,eq⟩

private theorem entry_iff (u : WfIri) (d : Carrier) :
    dm.entry u = some d ↔ u = rdfXMLLiteral ∧ d = .inr true := by
  simp [dm,eq_comm]

private def scope : XmlScope Carrier := ⟨schema,fun _ => False,fun _ => False⟩

private theorem xml : dm.Xml canonical (scope.excluded dm .published) where
  present := ⟨_,(entry_iff ..).mpr ⟨rfl,rfl⟩⟩
  domain _ _ s := by
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨_,(read_iff ..).mpr ⟨b,rfl,rfl⟩⟩
    · rintro ⟨x,h⟩
      obtain ⟨b,_,eq⟩ := (read_iff s x).mp h
      exact ⟨b,eq⟩
  injective _ _ s t x hs ht := by
    obtain ⟨b,rfl,rfl⟩ := (read_iff s x).mp hs
    obtain ⟨c,h,rfl⟩ := (read_iff t _).mp ht
    cases h
    rfl
  onto _ _ x hx := by
    obtain ⟨b,rfl⟩ := hx
    exact ⟨_,(read_iff ..).mpr ⟨b,rfl,rfl⟩⟩
  strings := by rintro _ _ _ ⟨_,h⟩; contradiction
  disjoint := by rintro _ _ _ (⟨_,rfl⟩ | ⟨eq,_⟩) ⟨_,h⟩ <;> contradiction

private def unknown : WfIri := ⟨"urn:unrecognised",rfl⟩
private def aliasName : WfIri := ⟨"urn:alias",rfl⟩
private def vocab : Vocabulary where
  iri u := rdfVocabulary u ∨ rdfsVocabulary u ∨ u = unknown ∨ u = aliasName
  plain _ := False
  typed t := t.datatype = unknown

/-- Every resource is a class, a property and a literal value. All
extensions are full. The unrecognised URI belongs to V and denotes
a different resource from the datatype. -/
private def model : Interp where
  idom := Bool
  idomWit := false
  iIri u := decide (u ≠ unknown)
  iLit _ := false
  iTt _ _ _ := false
  iext _ _ _ := True

private def embed : Carrier → Bool
  | .inl _ => false
  | .inr b => b

private def values (choice : Bool) : Assignment model where
  plain _ := false
  typed _ := choice

private theorem unrecognised (d : Carrier) : ¬ dm.Denotes vocab model unknown d := by
  rintro ⟨_,w,hw,eq⟩
  obtain ⟨rfl,rfl⟩ := (entry_iff ..).mp hw
  exact Bool.false_ne_true eq.symm

private theorem noXml (s : String) : ¬ vocab.typed ⟨s,rdfXMLLiteral⟩ :=
  (by decide : rdfXMLLiteral ≠ unknown)

private theorem active (x : Carrier) (h : dm.Active vocab x) : ∃ b, x = .inr b := by
  rcases h with ⟨_,h,_⟩ | ⟨u,d,entry,eq | val⟩
  · exact h.elim
  · exact ⟨true,eq.symm.trans ((entry_iff ..).mp entry).2⟩
  · exact val

private theorem conditions (choice : Bool) : DConditions dm vocab (values choice) embed where
  names _ h := .inl h
  properties _ _ _ _ := True.intro
  plain _ h := h.elim
  distinct _ _ h := h.elim
  xmlInjective s _ _ h := (noXml s h).elim
  xmlNotString s _ _ h := (noXml s h).elim
  wellTyped s h := (noXml s h).elim
  illTyped s h := (noXml s h).elim
  axioms := ⟨fun _ => false,fun _ _ => True.intro⟩
  schemaNames _ h := .inr (.inl h)
  schemaAxioms := ⟨fun _ => false,fun _ _ => True.intro⟩
  resource _ := True.intro
  domain _ _ _ _ _ _ := True.intro
  range _ _ _ _ _ _ := True.intro
  subPropRefl _ _ := True.intro
  subPropTrans _ _ _ _ _ := True.intro
  subProp _ _ _ := ⟨True.intro,True.intro,fun _ _ _ => True.intro⟩
  classResource _ _ := True.intro
  subClassRefl _ _ := True.intro
  subClassTrans _ _ _ _ _ := True.intro
  subClass _ _ _ := ⟨True.intro,True.intro,fun _ _ => True.intro⟩
  member _ _ := True.intro
  literal _ _ := True.intro
  expanded u d entry := by
    obtain ⟨rfl,_⟩ := (entry_iff u d).mp entry
    exact .inl (.inl (by decide))
  faithful x y hx hy := by
    obtain ⟨b,rfl⟩ := active x hx
    obtain ⟨c,rfl⟩ := active y hy
    exact fun eq => congrArg Sum.inr (show b = c from eq)
  plainValue _ h := h.elim
  namesDatatype u d h := by
    obtain ⟨rfl,rfl⟩ := (entry_iff ..).mp h
    rfl
  extension _ _ _ y := ⟨fun _ => ⟨.inr y,⟨y,rfl⟩,rfl⟩,fun _ => True.intro⟩
  valid t ht _ read := by
    obtain ⟨d,den,_⟩ := read
    change t.datatype = unknown at ht
    rw [ht] at den
    exact (unrecognised d den).elim
  invalid t ht d den := by
    change t.datatype = unknown at ht
    rw [ht] at den
    exact (unrecognised d den).elim
  datatype _ _ _ := True.intro

theorem witness (choice : Bool) :
    DInterpretation dm canonical scope .published vocab (values choice) embed :=
  ⟨xml,fun _ _ _ => ⟨⟨"a",.inr true,rfl⟩,⟨.inr true,true,rfl⟩⟩,by intro h; contradiction,conditions choice⟩

/-- The effective vocabulary would have to include both XML literals
under the corrected reading. The published witness omits them. -/
theorem omitted_xml (choice : Bool) :
    ¬ DInterpretation dm canonical scope .corrected vocab (values choice) embed := by
  rintro ⟨_,_,coverage,_⟩
  exact noXml "a" (coverage rfl rdfXMLLiteral (.inr true)
    ((entry_iff ..).mpr ⟨rfl,rfl⟩) "a" (.inr true) rfl)

private def input (s : String) : Graph2004 :=
  Graph2004.singleton ⟨.iri rdfNil,rdfValue,.typed ⟨s,unknown⟩⟩

/-- A graph using the literal is covered and satisfied. Neither a
datatype entry nor any alias supplies a reading, yet IL can be in LV
for every spelling, including ones outside the toy lexical space. -/
theorem unknown_may_be_literal (s : String) (choice : Bool) :
    DInterpretation dm canonical scope .published vocab (values choice) embed ∧
    Satisfies vocab (values choice) (input s) ∧
    dm.entry unknown = none ∧ vocab.iri unknown ∧ vocab.typed ⟨s,unknown⟩ ∧
    (∀ d, ¬ dm.Denotes vocab model unknown d) ∧
    (∀ x, ¬ dm.Reads vocab model ⟨s,unknown⟩ x) ∧
    TypeOf model ((values choice).typed ⟨s,unknown⟩) rdfsLiteral := by
  refine ⟨witness choice,?_,rfl,.inr (.inr (.inl rfl)),rfl,unrecognised,?_,True.intro⟩
  · refine ⟨(Vocabulary.covers_singleton _).mpr ⟨.inl (.inl (by decide)),
      .inl (.inl (by change rdfValue ∈ rdfNames; decide)),rfl⟩,
      fun _ => false,fun _ _ => ⟨True.intro,True.intro⟩⟩
  · rintro x ⟨d,den,_⟩
    exact unrecognised d den

/-- Holding the reduct, D, V and the graph fixed leaves a genuine
choice of distinct denotations for the same typed literal. -/
theorem two_values (s : String) :
    DInterpretation dm canonical scope .published vocab (values false) embed ∧
    DInterpretation dm canonical scope .published vocab (values true) embed ∧
    Satisfies vocab (values false) (input s) ∧ Satisfies vocab (values true) (input s) ∧
    (values false).typed ⟨s,unknown⟩ ≠ (values true).typed ⟨s,unknown⟩ :=
  ⟨witness false,witness true,(unknown_may_be_literal s false).2.1,
    (unknown_may_be_literal s true).2.1,Bool.false_ne_true⟩

/-- Absence from the datatype map alone permits an alias.
The name is in V. We test the map and IS here, without assuming this
extra literal is itself among the typed literals of V. -/
theorem alias_reading :
    dm.entry aliasName = none ∧ dm.Denotes vocab model aliasName (.inr true) ∧
    dm.Reads vocab model ⟨"b",aliasName⟩ (.inr false) := by
  have den : dm.Denotes vocab model aliasName (.inr true) :=
    ⟨.inr (.inr (.inr rfl)),rdfXMLLiteral,rfl,rfl⟩
  exact ⟨rfl,den,.intro _ ⟨den,rfl⟩⟩

/-- An additional non-schema value space overlapping XML would have
been allowed by the original disjointness condition. The correction
excludes it. -/
private def overlap : XmlScope Carrier := {scope with other := fun x => x = .inr true}

example : dm.Xml canonical (overlap.excluded dm .published) := by
  refine {xml with disjoint := ?_}
  rintro d hd x (h | ⟨eq,_⟩)
  · exact xml.disjoint d hd x (.inl h)
  · contradiction

example : ¬ dm.Xml canonical (overlap.excluded dm .corrected) := by
  intro h
  exact h.disjoint (.inr true) ((entry_iff ..).mpr ⟨rfl,rfl⟩) (.inr true)
    (.inr ⟨rfl,.inl rfl⟩) ⟨true,rfl⟩

/-! ## Extending the witness to the corrected reading -/

private def expanded : Vocabulary := { vocab with
  typed := fun t => vocab.typed t ∨ t.datatype = rdfXMLLiteral ∧ canonical t.text }

private def assigned (choice : Bool) : Assignment model := { values choice with
  typed := fun t => if t.datatype = rdfXMLLiteral then decide (t.text = "a") else choice }

private theorem correctedXml : dm.Xml canonical (scope.excluded dm .corrected) := by
  refine {xml with disjoint := ?_}
  rintro d hd x (h | ⟨_, h | ⟨u,e,he,ne,_⟩⟩)
  · exact xml.disjoint d hd x (.inl h)
  · exact h.elim
  · obtain ⟨rfl,_⟩ := (entry_iff ..).mp he
    exact (ne he).elim

private theorem coverage : dm.LiteralCoverage .corrected expanded := by
  intro _ u d hd t x hx
  obtain ⟨rfl,rfl⟩ := (entry_iff ..).mp hd
  obtain ⟨b,_,eq⟩ := (read_iff t x).mp hx
  exact .inr ⟨rfl,b,eq⟩

private theorem xml_hit (s : String) (h : expanded.typed ⟨s,rdfXMLLiteral⟩) : canonical s :=
  h.elim (fun old => (noXml s old).elim) And.right

private theorem xml_label (b : Bool) :
    dm.xml (i := model) embed (label b) = some b := by
  cases b <;> rfl

private theorem assigned_label (choice b : Bool) :
    (assigned choice).typed ⟨label b,rdfXMLLiteral⟩ = b := by
  cases b <;> rfl

/-- Keep the reduct, active carrier, embedding and property extensions
fixed. Only the scope of IL and its values on XML literals change. -/
private theorem expanded_conditions (choice : Bool) :
    DConditions dm expanded (assigned choice) embed where
  names := (conditions choice).names
  properties := (conditions choice).properties
  plain _ h := h.elim
  distinct _ _ h := h.elim
  xmlInjective s t y hs ht ls lt := by
    obtain ⟨b,rfl⟩ := xml_hit s hs
    obtain ⟨c,rfl⟩ := xml_hit t ht
    rw [xml_label] at ls lt
    exact congrArg label (Option.some.inj (ls.trans lt.symm))
  xmlNotString _ _ _ _ h := h.elim
  wellTyped s h y hit := by
    obtain ⟨b,rfl⟩ := xml_hit s h
    rw [xml_label] at hit
    exact ⟨(assigned_label choice b).trans (Option.some.inj hit),True.intro,True.intro⟩
  illTyped s h miss := by
    obtain ⟨b,rfl⟩ := xml_hit s h
    rw [xml_label] at miss
    contradiction
  axioms := (conditions choice).axioms
  schemaNames := (conditions choice).schemaNames
  schemaAxioms := (conditions choice).schemaAxioms
  resource := (conditions choice).resource
  domain := (conditions choice).domain
  range := (conditions choice).range
  subPropRefl := (conditions choice).subPropRefl
  subPropTrans := (conditions choice).subPropTrans
  subProp := (conditions choice).subProp
  classResource := (conditions choice).classResource
  subClassRefl := (conditions choice).subClassRefl
  subClassTrans := (conditions choice).subClassTrans
  subClass := (conditions choice).subClass
  member := (conditions choice).member
  literal := (conditions choice).literal
  expanded := (conditions choice).expanded
  faithful := (conditions choice).faithful
  plainValue _ h := h.elim
  namesDatatype := (conditions choice).namesDatatype
  extension := (conditions choice).extension
  valid t ht x hit := by
    rcases ht with old | ⟨name,_⟩
    · obtain ⟨d,den,_⟩ := hit
      change t.datatype = unknown at old
      rw [old] at den
      exact (unrecognised d den).elim
    · obtain ⟨d,_,lex⟩ := hit
      obtain ⟨b,rfl,text⟩ := (read_iff t.text x).mp lex
      obtain ⟨s,u⟩ := t
      change u = rdfXMLLiteral at name
      change s = label b at text
      subst s u
      exact assigned_label choice b
  invalid t ht d den miss := by
    rcases ht with old | ⟨_,b,text⟩
    · change t.datatype = unknown at old
      rw [old] at den
      exact (unrecognised d den).elim
    · have hit : dm.lexical d t.text = some (.inr b) :=
        (read_iff ..).mpr ⟨b,rfl,text⟩
      rw [miss] at hit
      contradiction
  datatype := (conditions choice).datatype

theorem corrected_witness (choice : Bool) :
    DInterpretation dm canonical scope .corrected expanded (assigned choice) embed :=
  ⟨correctedXml,(witness choice).2.1,coverage,expanded_conditions choice⟩

/-- Both mandated literals acquire their own denotation regardless of
the value chosen for the unrecognised datatype. -/
theorem supplied_values (choice b : Bool) :
    expanded.typed ⟨label b,rdfXMLLiteral⟩ ∧
    (assigned choice).typed ⟨label b,rdfXMLLiteral⟩ = b ∧
    (assigned choice).typed ⟨label b,unknown⟩ = choice :=
  ⟨coverage rfl rdfXMLLiteral (.inr true) rfl _ (.inr b)
    ((read_iff ..).mpr ⟨b,rfl,rfl⟩),assigned_label choice b,rfl⟩

/-- The original graph remains satisfied with either choice. -/
theorem corrected_input (s : String) (choice : Bool) :
    DInterpretation dm canonical scope .corrected expanded (assigned choice) embed ∧
    Satisfies expanded (assigned choice) (input s) ∧
    (assigned choice).typed ⟨s,unknown⟩ = choice ∧
    TypeOf model ((assigned choice).typed ⟨s,unknown⟩) rdfsLiteral :=
  ⟨corrected_witness choice,
    ⟨(Vocabulary.covers_singleton _).mpr ⟨.inl (.inl (by decide)),
      .inl (.inl (by change rdfValue ∈ rdfNames; decide)),.inl rfl⟩,
      fun _ => false,fun _ _ => ⟨True.intro,True.intro⟩⟩,rfl,True.intro⟩

private def correctedMap : DatatypeMap Carrier canonical scope .corrected :=
  ⟨dm,correctedXml,(witness false).2.1⟩

/-- Once the external URI standard admits the two example URNs and
the required RDF and RDFS names, the example also witnesses consistency
with the syntax side conditions. -/
theorem consistent (σ : Syntax) (ok : ∀ u, vocab.iri u → σ.Reference u) (s : String) :
    Consistent σ correctedMap.regime (· = input s) := by
  refine ⟨expanded,model,assigned false,⟨ok,fun _ h => h.elim,?_⟩,
    ⟨embed,corrected_witness false⟩,?_⟩
  · rintro t (old | ⟨xmlName,_⟩)
    · exact ok _ (.inr (.inr (.inl old)))
    · apply ok
      rw [xmlName]
      exact .inl (.inl (by decide))
  · rintro _ rfl
    exact (corrected_input s false).2.1

#print axioms consistent
#print axioms corrected_witness
#print axioms supplied_values
#print axioms corrected_input
#print axioms omitted_xml
#print axioms witness
#print axioms unknown_may_be_literal
#print axioms two_values
#print axioms alias_reading

end L4Factoidal.RDF.Spec2004.DatatypeTests
