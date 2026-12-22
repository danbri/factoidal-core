/-
Constructing a literal assignment in OWL 2 RDF-Based Semantics §4.2.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/#dtype_interp

The carrier, extensions and external datatype meanings can be
arbitrary. For a model existence proof one may choose the vocabulary.
Use all valid IRIs, a supplied set of plain literals and all well-typed
forms at mapped datatype names. This construction does not constrain
the vocabulary of other interpretations in an entailment question.
-/
import L4Factoidal.OWL.RdfBased.Rdf2004

namespace L4Factoidal.OWL.RdfBased.Model
open L4Factoidal.RDF Spec2004 L4Factoidal.RDFS

variable {A : Type} {D : Rdf2004.Specification A} {P : Plain → Prop}
    {i : RDF.Interp} {p : Parameters i} {e : A → i.idom} {multiple : Bool}

def scope (D : Rdf2004.Specification A) (P : Plain → Prop) : Vocabulary where
  iri := D.syntaxRules.Reference
  plain := P
  typed t := ∃ d x, D.data.entry t.datatype = some d ∧ D.data.lexical d t.text = some x

def assignment (D : Rdf2004.Specification A) (e : A → i.idom) : Assignment i where
  plain a := e (D.data.plain a)
  typed t := (((D.data.entry t.datatype).bind fun d =>
    D.data.lexical d t.text).map e).getD i.idomWit

/-- Obligations on resources, extensions and value meanings alone.
There is no choice of typed literal denotations in these hypotheses.
The syntax fields allow maps extending the 33 required datatype names. -/
structure Ground (D : Rdf2004.Specification A) (P : Plain → Prop)
    (i : RDF.Interp) (e : A → i.idom) : Prop where
  names : Names.required D.syntaxRules.Reference
  rdfNames : ∀ u, rdfVocabulary u → D.syntaxRules.Reference u
  schemaNames : ∀ u, rdfsVocabulary u → D.syntaxRules.Reference u
  expanded : ∀ u d, D.data.entry u = some d → D.syntaxRules.Reference u
  plainSyntax : ∀ a, P a → a.Valid D.syntaxRules
  plain : ∀ a, P a → TypeOf i (e (D.data.plain a)) rdfsLiteral
  properties : ∀ q x y, i.iext q x y → TypeOf i q rdfProperty
  axioms : GraphDen.Satisfies i rdfAxioms
  schemaAxioms : GraphDen.Satisfies i rdfsAxioms
  member : ∀ x, TypeOf i x rdfsContainerMembershipProperty →
    i.iext (i.iIri rdfsSubPropertyOf) x (i.iIri rdfsMember)
  faithful : ∀ x y, D.data.Active (scope D P) x → D.data.Active (scope D P) y → e x = e y → x = y
  named : ∀ u d, D.data.entry u = some d → i.iIri u = e d
  datatype : ∀ u d, D.data.entry u = some d → TypeOf i (i.iIri u) rdfsDatatype

/-- A resource interpretation with all the OWL table and datatype
conditions. RDF literal assignments are derived in Completion. -/
structure Carrier (D : Rdf2004.Specification A) (P : Plain → Prop)
    (multiple : Bool) (i : RDF.Interp) (p : Parameters i) (e : A → i.idom) : Prop
    extends Ground D P i e where
  values : DatatypeMaps.RealisesValues D.ref D.map D.syntaxRules.Reference i p e
  mode : p.tuples.isSome = multiple
  tables : SemanticTables i p

namespace Carrier

theorem literal_coverage (D : Rdf2004.Specification A) (P : Plain → Prop) :
    D.data.LiteralCoverage D.reading (scope D P) :=
  fun _ _ d entry _ x read => ⟨d,x,entry,read⟩

theorem typed {t : Typed} {d x : A} (entry : D.data.entry t.datatype = some d)
    (read : D.data.lexical d t.text = some x) :
    (assignment (i := i) D e).typed t = e x := by simp [assignment,entry,read]

variable (h : Carrier D P multiple i p e)
include h

theorem valid : (scope D P).Valid D.syntaxRules := by
  refine ⟨fun _ m => m,h.plainSyntax,?_⟩
  rintro t ⟨d,_,entry,_⟩
  exact h.expanded t.datatype d entry

/-- The two maps in a Specification agree on their value spaces.
Therefore the RDF typed extension follows from the OWL value law. -/
theorem extension (u : WfIri) (d : A) (entry : D.data.entry u = some d) (y : i.idom) :
    icext i y (i.iIri u) ↔ ∃ x, D.data.value d x ∧ e x = y := by
  cases eq : D.map u with
  | none =>
    rw [(D.entries u).mpr eq] at entry
    contradiction
  | some k =>
    obtain ⟨w,hw,same,_⟩ := D.meaning u k eq
    have eqd := Option.some.inj (hw.symm.trans entry)
    subst w
    rw [h.values.values u k eq y]
    exact exists_congr fun x => and_congr (same x).symm Iff.rfl

/-- Even if another IRI co-denotes this datatype, the underlying
datatype entity must be the same. -/
theorem unique {u : WfIri} {d w : A} (entry : D.data.entry u = some d)
    (den : D.data.Denotes (scope D P) i u w) : w = d := by
  obtain ⟨_,v,hv,eq⟩ := den
  rw [h.named v w hv,h.named u d entry] at eq
  exact h.faithful _ _ (.inr ⟨v,w,hv,.inl rfl⟩) (.inr ⟨u,d,entry,.inl rfl⟩) eq

omit h in
theorem xml_read {t : String} {y : i.idom} (read : D.data.xml (i := i) e t = some y) :
    ∃ d x, D.data.entry rdfXMLLiteral = some d ∧ D.data.lexical d t = some x ∧ e x = y := by
  obtain ⟨d,hd⟩ := D.xml.present
  unfold Data.xml at read
  rw [hd] at read
  obtain ⟨x,hx,eq⟩ := Option.map_eq_some_iff.mp read
  exact ⟨d,x,hd,hx,eq⟩

theorem rdf : Rdf (scope D P) (assignment D e)
    (fun y => TypeOf i y rdfsLiteral) (D.data.xml e) where
  names := h.rdfNames
  properties := h.properties
  plain := h.plain
  distinct a b ha hb eq := D.data.plain_injective a b (h.faithful _ _
    (.inl ⟨a,ha,rfl⟩) (.inl ⟨b,hb,rfl⟩) eq)
  xmlInjective := by
    intro s t y _ _ hs ht
    obtain ⟨d,x,hd,hx,rfl⟩ := xml_read (D := D) (i := i) (e := e) hs
    obtain ⟨k,z,hk,hz,eq⟩ := xml_read (D := D) (i := i) (e := e) ht
    have same := Option.some.inj (hk.symm.trans hd)
    subst k
    have eqv := h.faithful _ _ (.inr ⟨_,_,hd,.inr (D.data.inSpace _ _ hd _ _ hz)⟩)
      (.inr ⟨_,_,hd,.inr (D.data.inSpace _ _ hd _ _ hx)⟩) eq
    subst z
    exact D.xml.injective _ hd _ _ _ hx hz
  xmlNotString := by
    intro s t y _ ht read eq
    obtain ⟨d,x,hd,hx,rfl⟩ := xml_read (D := D) (i := i) (e := e) read
    have mem := D.data.inSpace _ _ hd _ _ hx
    have eqv := h.faithful _ _ (.inr ⟨_,_,hd,.inr mem⟩) (.inl ⟨_,ht,rfl⟩) eq
    exact D.xml.strings _ hd t (eqv ▸ mem)
  wellTyped := by
    intro t _ y read
    obtain ⟨d,x,hd,hx,rfl⟩ := xml_read (D := D) (i := i) (e := e) read
    have ok := (h.extension _ _ hd (e x)).mpr ⟨x,D.data.inSpace _ _ hd _ _ hx,rfl⟩
    exact ⟨typed (t := ⟨t,rdfXMLLiteral⟩) hd hx,
      (h.tables.vocabulary.parts.datatype _ (h.datatype _ _ hd)).2 _ ok,ok⟩
  illTyped := by
    rintro t ⟨d,x,hd,hx⟩ bad
    change D.data.entry rdfXMLLiteral = some d at hd
    change D.data.lexical d t = some x at hx
    simp [Data.xml,hd,hx] at bad
  axioms := h.axioms

#print axioms extension
#print axioms unique
#print axioms rdf
end Carrier
end L4Factoidal.OWL.RdfBased.Model
