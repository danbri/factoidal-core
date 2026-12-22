/-
OWL 2 RDF-Based Semantics (2012), §§3–5, Definitions 4.1–4.5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Real_Numbers.2C_Decimal_Numbers.2C_and_Integers
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/#dtype_interp

Use the RDF language referenced by the Recommendation. The external
datatype meanings and syntax standards are parameters. All the
interpretation conditions below are predicates on a common universe.
-/
import L4Factoidal.RDF.Spec2004Entailment
import L4Factoidal.OWL.RdfBased.DatatypeMaps
import L4Factoidal.OWL.RdfBased.Names

namespace L4Factoidal.OWL.RdfBased.Rdf2004
open L4Factoidal.RDF Spec2004 RL
open L4Factoidal.RDFS (rdfsLiteral)
open DatatypeMaps (Reference Map Admissible RealisesValues)
open VocabularyTables (datatypeNames)

def realName : WfIri := ⟨"http://www.w3.org/2002/07/owl#real",rfl⟩

/-- Parameters shared by all interpretations at a fixed datatype map.
The entries of the RDF and facet maps must name the same datatypes
with the same value spaces and lexical maps. The reference supplies
the externally specified meanings of §3.3. Additional entries are allowed.

RDF 2004 §5.1 requires nonempty lexical spaces. OWL 2 §4.1 restates
the components as sets and requires owl:real, which has no lexical
forms (Structural Specification §4.1). We use the OWL 2 requirements
on the spaces and the RDF 2004 interpretation conditions. -/
structure Specification (A : Type) where
  /-- §2.1 uses absolute RFC 3987 IRIs with optional fragments. -/
  absoluteIRI : WfIri → Prop
  languageTag : String → Prop
  canonical : String → Prop
  reading : Reading
  scope : XmlScope A
  data : Data A
  xml : data.Xml canonical (scope.excluded data reading)
  ref : Reference A
  map : Map A
  standard : Admissible ref map
  entries : ∀ u, data.entry u = none ↔ map u = none
  meaning : ∀ u d, map u = some d → ∃ k, data.entry u = some k ∧
    (∀ x, data.value k x ↔ d.value x) ∧ ∀ s, data.lexical k s = d.lexical s
  schemaIncludes : ∀ u ∈ datatypeNames, u.val.startsWith "http://www.w3.org/2001/XMLSchema#" →
    ∀ x, (ref.meaning u).value x → scope.schema x
  strings : ∀ s x, (ref.meaning xsdString).lexical s = some x → x = data.plain ⟨s,none⟩
  real : ∀ s, (ref.meaning realName).lexical s = none

variable {A : Type} {D : Specification A} {v : Vocabulary} {i : RDF.Interp}
  {l : Assignment i} {p : Parameters i} {embed : A → i.idom} {multiple : Bool}

/-- Use the name condition of OWL 2 §2.1 in the underlying RDF
syntax. The lexical text of literals is unchanged. -/
def Specification.syntaxRules (D : Specification A) : Spec2004.Syntax :=
  ⟨D.absoluteIRI,D.languageTag⟩

/-- Agreement at every standard name, even when D contains extra datatypes. -/
theorem Specification.standard_entry (D : Specification A) (u : WfIri) (hu : u ∈ datatypeNames) :
    ∃ k, D.data.entry u = some k ∧ (∀ x, D.data.value k x ↔ (D.ref.meaning u).value x) ∧
      ∀ s, D.data.lexical k s = (D.ref.meaning u).lexical s := by
  obtain ⟨d,hd,agree⟩ := D.standard u hu
  obtain ⟨k,hk,val,lex⟩ := D.meaning u d hd
  exact ⟨k,hk,fun x => (val x).trans (agree.1 x),fun s => (lex s).trans (agree.2.1 s)⟩

/-- Combining the two different lexical-space requirements literally
would make every interpretation obligation vacuous. -/
theorem Specification.real_empty (D : Specification A) : ¬ D.data.InhabitedSpaces := by
  obtain ⟨k,hk,_,lex⟩ := D.standard_entry realName (by decide)
  intro inhabited
  obtain ⟨s,x,read⟩ := (inhabited _ _ hk).1
  rw [lex,D.real] at read
  contradiction

/-- §4.2. RDF 2004 leaves unrecognised typed literals open. OWL 2
excludes their denotations from LV. An alias for a mapped datatype
is recognised even when the alias itself has no entry in D. -/
structure Interpretation (D : Specification A) (multiple : Bool) (v : Vocabulary)
    (l : Assignment i) (p : Parameters i) (embed : A → i.idom) : Prop where
  syntaxValid : v.Valid D.syntaxRules
  names : Names.required v.iri
  rdf : DConditions D.data v l embed
  coverage : D.data.LiteralCoverage D.reading v
  values : RealisesValues D.ref D.map v.iri i p embed
  unrecognised : ∀ t, v.typed t → (¬ ∃ d, D.data.Denotes v i t.datatype d) →
    ¬ TypeOf i (l.typed t) rdfsLiteral
  mode : p.tuples.isSome = multiple
  tables : SemanticTables i p

/-- Definition 4.3. Coverage is checked before using totalised denotations. -/
def Satisfies (D : Specification A) (multiple : Bool) (v : Vocabulary)
    (l : Assignment i) (p : Parameters i) (embed : A → i.idom) (g : Graph2004) : Prop :=
  Interpretation D multiple v l p embed ∧ Spec2004.Satisfies v l g

/-- Definition 4.4. Even the empty collection needs an interpretation.
Blank-node assignments are existential per graph, inside the universal. -/
def Consistent (D : Specification A) (multiple : Bool) (gs : Collection) : Prop :=
  ∃ v, ∃ i : RDF.Interp, ∃ l : Assignment i, ∃ p embed, Interpretation D multiple v l p embed ∧
    ∀ g, gs g → Spec2004.Satisfies v l g

/-- Definition 4.5. Quantify over all eligible vocabularies, with
exactly the same interpretation and vocabulary for the conclusions. -/
def Entails (D : Specification A) (multiple : Bool) (gs hs : Collection) : Prop :=
  ∀ v (i : RDF.Interp) (l : Assignment i) p embed, Interpretation D multiple v l p embed →
    (∀ g, gs g → Spec2004.Satisfies v l g) → ∀ h, hs h → Spec2004.Satisfies v l h

variable {g h : Graph2004} {gs hs ks : Collection}

/-- Every RDFS consequence with the same IRI and XML conditions is an
OWL 2 RDF-Based consequence, with or without the tuple extension. -/
theorem of_rdfs (ent : Spec2004.Entails D.syntaxRules (rdfs D.canonical) gs g) :
    Entails D multiple gs (· = g) := by
  rintro v i l p e model sat _ rfl
  exact ent v i l model.syntaxValid (model.rdf.rdfs D.xml) sat

theorem Satisfies.valid (sat : Satisfies D multiple v l p embed g) : g.Valid D.syntaxRules :=
  sat.1.syntaxValid.graph sat.2.1

theorem consistent_singleton :
    Consistent D multiple (· = g) ↔ ∃ v, ∃ i : RDF.Interp, ∃ l : Assignment i, ∃ p embed,
      Satisfies D multiple v l p embed g := by
  simp [Consistent,Satisfies]

/-- Binary collections can be combined with a fresh renaming. Ordinary
union would require a shared blank-node assignment and can be stronger. -/
theorem consistent_merge {j : Graph2004} (m : g.IsMerge h j) :
    Consistent D multiple (· = j) ↔ Consistent D multiple (fun k => k = g ∨ k = h) := by
  constructor
  · rintro ⟨v,i,l,p,e,sem,sat⟩
    have pair := m.satisfies.mp (sat j rfl)
    refine ⟨v,i,l,p,e,sem,?_⟩
    rintro _ (rfl | rfl)
    · exact pair.1
    · exact pair.2
  · rintro ⟨v,i,l,p,e,sem,sat⟩
    refine ⟨v,i,l,p,e,sem,?_⟩
    rintro _ rfl
    exact m.satisfies.mpr ⟨sat g (.inl rfl),sat h (.inr rfl)⟩

theorem Entails.trans (left : Entails D multiple gs hs) (right : Entails D multiple hs ks) :
    Entails D multiple gs ks :=
  fun v i l p e sem sat => right v i l p e sem (left v i l p e sem sat)

theorem Entails.preserves (ent : Entails D multiple gs hs) (sat : Consistent D multiple gs) :
    Consistent D multiple hs := by
  obtain ⟨v,i,l,p,e,sem,all⟩ := sat
  exact ⟨v,i,l,p,e,sem,ent v i l p e sem all⟩

/-- Dropping the optional clauses preserves the RDF interpretation
and leaves the required vocabulary intact. -/
theorem Interpretation.forget_tuples (sem : Interpretation D multiple v l p embed) :
    Interpretation D false v l {p with tuples := none} embed :=
  ⟨sem.syntaxValid,sem.names,sem.rdf,sem.coverage,
    ⟨sem.values.covers,sem.values.facetsInVocabulary,sem.values.faithful,
      sem.values.values,sem.values.numbers,sem.values.space,sem.values.restrictions⟩,
    sem.unrecognised,rfl,sem.tables.forget_tuples⟩

theorem Consistent.forget_tuples (sat : Consistent D multiple gs) : Consistent D false gs := by
  obtain ⟨v,i,l,p,e,sem,all⟩ := sat
  exact ⟨v,i,l,_,e,sem.forget_tuples,all⟩

theorem Entails.with_tuples (ent : Entails D false gs hs) : Entails D true gs hs :=
  fun v i l _ e sem => ent v i l _ e sem.forget_tuples

theorem Interpretation.literal_iff (sem : Interpretation D multiple v l p embed)
    {t : Typed} (typed : v.typed t) :
    TypeOf i (l.typed t) rdfsLiteral ↔ ∃ x, D.data.Reads v i t x := by
  constructor
  · intro mem
    obtain ⟨d,hd⟩ := Classical.byContradiction (fun h => sem.unrecognised t typed h mem)
    obtain ⟨x,hx⟩ := (sem.rdf.known_iff typed hd).mp mem
    exact ⟨x,d,hd,hx⟩
  · rintro ⟨x,read⟩
    exact sem.rdf.reads_literal typed read

/-- For recognised lexical forms the bare string and explicitly typed
xsd:string can have the same value without being the same RDF term. -/
theorem Interpretation.string_value (sem : Interpretation D multiple v l p embed)
    {s : String} {x : A} (plain : v.plain ⟨s,none⟩) (typed : v.typed ⟨s,xsdString⟩)
    (read : (D.ref.meaning xsdString).lexical s = some x) :
    l.typed ⟨s,xsdString⟩ = l.plain ⟨s,none⟩ := by
  obtain ⟨k,hk,_,lex⟩ := D.standard_entry xsdString (by decide)
  rw [sem.rdf.valid _ typed x ⟨k,sem.rdf.denotes hk,(lex s).trans read⟩,
    D.strings _ _ read,sem.rdf.plainValue _ plain]

/-- Under the W3C correction to RDF Semantics §5.1 the target typed
literal is automatically in the vocabulary. This is an entailment
between distinct singleton graphs, without identifying their terms. -/
theorem plain_entails_string {s : String} {x : A} (corrected : D.reading = .corrected)
    (read : (D.ref.meaning xsdString).lexical s = some x) (subj : Subject) (r : WfIri) :
    Entails D multiple
      (· = Graph2004.singleton ⟨subj,r,.plain ⟨s,none⟩⟩)
      (· = Graph2004.singleton ⟨subj,r,.typed ⟨s,xsdString⟩⟩) := by
  rintro v i l p e sem sat _ rfl
  obtain ⟨names,a,holds⟩ := sat _ rfl
  obtain ⟨k,hk,_,lex⟩ := D.standard_entry xsdString (by decide)
  have typed := sem.coverage corrected _ _ hk s x ((lex s).trans read)
  obtain ⟨sub,pred,plain⟩ := names _ rfl
  refine ⟨(Vocabulary.covers_singleton _).mpr ⟨sub,pred,typed⟩,a,?_⟩
  rintro t (eq : t = ⟨subj,r,.typed ⟨s,xsdString⟩⟩)
  subst t
  refine ⟨(holds _ rfl).1,?_⟩
  change i.iext (i.iIri r) (denotSubject i a subj) (l.typed ⟨s,xsdString⟩)
  rw [sem.string_value plain typed read]
  exact (holds _ rfl).2

/-- A data property edge forces its object into LV (Table 5.1).
An ill-typed literal by itself carries no such requirement. -/
theorem no_invalid_data_edge (D : Specification A) (multiple : Bool)
    {r : WfIri} {s : Subject} {t : Typed} {d : A}
    (entry : D.data.entry t.datatype = some d) (bad : D.data.lexical d t.text = none)
    (decl : g ⟨.iri r,rdfType,.iri owlDatatypeProperty⟩)
    (edge : g ⟨s,r,.typed t⟩) : ¬ Consistent D multiple (· = g) := by
  intro consistent
  obtain ⟨v,i,l,p,e,sem,cover,a,holds⟩ := consistent_singleton.mp consistent
  exact sem.rdf.invalid t (cover _ edge).2.2 d (sem.rdf.denotes entry) bad
    ((sem.tables.vocabulary.parts.dataProperty (i.iIri r) (holds _ decl).2).2
      (denotSubject i a s) (l.typed t) (holds _ edge).2)

#print axioms Specification.real_empty
#print axioms of_rdfs
#print axioms consistent_merge
#print axioms Entails.preserves
#print axioms Entails.with_tuples
#print axioms Interpretation.literal_iff
#print axioms Interpretation.string_value
#print axioms plain_entails_string
#print axioms no_invalid_data_edge
end L4Factoidal.OWL.RdfBased.Rdf2004
