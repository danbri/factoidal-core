/-
RDF Semantics (2004), §§1.4–1.5 and 5.1. OWL 2 RDF-Based Semantics
(2012), Definitions 4.2–4.5.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/#gddenot
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/#xsdstringlitnote
https://www.w3.org/2001/sw/RDFCore/errata#rdf-mt
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Definition 4.5 quantifies over every vocabulary containing the
required names. Definition 4.3 invokes RDF graph satisfaction for
that same vocabulary, which requires coverage of every name in the
graph. A vocabulary need not include every plain literal. Even the
corrected D-interpretation condition adds well-typed literals,
without adding all plain literals with corresponding values.

These results concern the explicit vocabulary requirements of the
model theory. The informative rule xsd 1b in RDF Semantics §7.4
also suggests replacing a typed string by the plain literal. The
two spellings can denote the same string when both are covered.
Requiring that additional plain spelling in every vocabulary would
preclude the restriction proved here. OWL 2 §4.2 requires LV to
contain the plain literals in V and the datatype value spaces. It
does not infer vocabulary membership from value-space membership.
-/
import L4Factoidal.OWL.RdfBased.Rdf2004

namespace L4Factoidal.OWL.RdfBased.PlainVocabulary
open L4Factoidal.RDF Spec2004

variable {A : Type} {D : Rdf2004.Specification A} {multiple : Bool}
  {v : Vocabulary} {i : RDF.Interp} {l : Assignment i} {p : Parameters i}
  {embed : A → i.idom} {gs hs : Collection} {g h : Graph2004}

/-- Only the plain part of the vocabulary changes. In particular,
the typed literals required by the datatype map remain in scope. -/
def narrow (v : Vocabulary) (plain : Plain → Prop) : Vocabulary :=
  ⟨v.iri,plain,v.typed⟩

theorem restrict (model : Rdf2004.Interpretation D multiple v l p embed)
    {plain : Plain → Prop} (sub : ∀ a, plain a → v.plain a) :
    Rdf2004.Interpretation D multiple (narrow v plain) l p embed := by
  have valid : (narrow v plain).Valid D.syntaxRules :=
    ⟨model.syntaxValid.1,fun a ha => model.syntaxValid.2.1 a (sub a ha),model.syntaxValid.2.2⟩
  have active (x : A) (mem : D.data.Active (narrow v plain) x) : D.data.Active v x := by
    rcases mem with ⟨a,ha,val⟩ | mapped
    · exact .inl ⟨a,sub a ha,val⟩
    · exact .inr mapped
  let r := model.rdf
  have rdf : Rdf (narrow v plain) l (fun x => TypeOf i x RDFS.rdfsLiteral)
      (D.data.xml (i := i) embed) :=
    ⟨r.names,r.properties,fun a ha => r.plain a (sub a ha),
      fun a b ha hb => r.distinct a b (sub a ha) (sub b hb),r.xmlInjective,
      fun s t y hs ht => r.xmlNotString s t y hs (sub _ ht),
      r.wellTyped,r.illTyped,r.axioms⟩
  have schema : Rdfs (narrow v plain) l (D.data.xml (i := i) embed) :=
    ⟨rdf,r.schemaNames,r.schemaAxioms,r.resource,r.domain,r.range,r.subPropRefl,
      r.subPropTrans,r.subProp,r.classResource,r.subClassRefl,r.subClassTrans,r.subClass,
      r.member,r.literal⟩
  have data : DConditions D.data (narrow v plain) l embed :=
    ⟨schema,r.expanded,fun x y hx hy => r.faithful x y (active x hx) (active y hy),
      fun a ha => r.plainValue a (sub a ha),r.namesDatatype,r.extension,
      r.valid,r.invalid,r.datatype⟩
  exact ⟨valid,model.names,data,model.coverage,model.values,model.unrecognised,
    model.mode,model.tables⟩

def occurs (gs : Collection) (a : Plain) : Prop :=
  ∃ g, gs g ∧ g.vocabulary.plain a

/-- A consistent premise collection has a model whose vocabulary
includes exactly its plain literals. The assignments and all datatype
values can be retained from any given model. -/
theorem minimal (sat : Rdf2004.Consistent D multiple gs) :
    ∃ v, ∃ i : RDF.Interp, ∃ l : Assignment i, ∃ p embed,
      Rdf2004.Interpretation D multiple v l p embed ∧
      (∀ g, gs g → Spec2004.Satisfies v l g) ∧ v.plain = occurs gs := by
  obtain ⟨v,i,l,p,e,model,all⟩ := sat
  have sub : ∀ a, occurs gs a → v.plain a := by
    rintro a ⟨g,hg,mem⟩
    exact (Vocabulary.covers_iff.mp (all g hg).1).2.1 a mem
  refine ⟨_,i,l,p,e,restrict model sub,?_,rfl⟩
  intro g hg
  obtain ⟨cover,truth⟩ := all g hg
  obtain ⟨iri,_,typed⟩ := Vocabulary.covers_iff.mp cover
  exact ⟨Vocabulary.covers_iff.mpr ⟨iri,fun _ mem => ⟨g,hg,mem⟩,typed⟩,truth⟩

/-- Necessary condition for entailment from consistent premises.
A restriction to vocabularies covering both sides in advance would
change the quantifier in Definition 4.5 and invalidate this argument. -/
theorem necessary (sat : Rdf2004.Consistent D multiple gs)
    (ent : Rdf2004.Entails D multiple gs hs) {a : Plain} (mem : occurs hs a) :
    occurs gs a := by
  obtain ⟨v,i,l,p,e,model,all,eq⟩ := minimal sat
  obtain ⟨h,hh,has⟩ := mem
  rw [← eq]
  exact (Vocabulary.covers_iff.mp (ent v i l p e model all h hh).1).2.1 _ has

theorem missing (sat : Rdf2004.Consistent D multiple (· = g))
    {a : Plain} (absent : ¬ g.vocabulary.plain a) (present : h.vocabulary.plain a) :
    ¬ Rdf2004.Entails D multiple (· = g) (· = h) := by
  intro ent
  obtain ⟨_,rfl,mem⟩ := necessary sat ent (a := a) ⟨h,rfl,present⟩
  exact absent mem

/-- A projection always admits a preimage omitting any particular bare
string. The explicitly typed spelling projects to the same object. -/
theorem omitting_preimage (pg : g.Projectable) (s : String) :
    ∃ (g' : Graph2004) (pg' : g'.Projectable),
      g'.project pg' = g.project pg ∧ ¬ g'.vocabulary.plain ⟨s,none⟩ := by
  let g' : Graph2004 := fun t => t.o ≠ .plain ⟨s,none⟩ ∧
    ∃ ok : t.o.Projectable, t.project ok ∈ g.project pg
  have pg' : g'.Projectable := fun _ mem => mem.2.choose
  refine ⟨g',pg',?_,?_⟩
  · apply GraphDen.ext
    intro t
    constructor
    · rintro ⟨u,mem,rfl⟩
      exact mem.2.choose_spec
    · rintro hit
      obtain ⟨⟨x,q,o⟩,mem,rfl⟩ := Graph2004.mem_project_iff.mp hit
      by_cases eq : o = .plain ⟨s,none⟩
      · subst o
        have ok : (Object.typed ⟨s,xsdString⟩).Projectable := by
          simp only [Object.Projectable]
          decide
        exact ⟨⟨x,q,.typed ⟨s,xsdString⟩⟩,⟨by simp,ok,hit⟩,rfl⟩
      · exact ⟨⟨x,q,o⟩,⟨eq,pg _ mem,hit⟩,rfl⟩
  · rintro ⟨t,mem,eq⟩
    exact mem.1 eq

/-- Given premise models for all preimages, a bare string in the
conclusion prevents a universal claim about preimage pairs. The
conclusion graph itself can be kept fixed. -/
theorem projection_limit (pg : g.Projectable) {s : String}
    (present : h.vocabulary.plain ⟨s,none⟩)
    (models : ∀ (u : Graph2004) (pu : u.Projectable), u.project pu = g.project pg →
      Rdf2004.Consistent D multiple (· = u)) :
    ∃ (u : Graph2004) (pu : u.Projectable), u.project pu = g.project pg ∧
      Rdf2004.Consistent D multiple (· = u) ∧ ¬ Rdf2004.Entails D multiple (· = u) (· = h) := by
  obtain ⟨u,pu,eq,absent⟩ := omitting_preimage pg s
  have sat := models u pu eq
  exact ⟨u,pu,eq,sat,missing sat absent present⟩

#print axioms omitting_preimage
#print axioms projection_limit
#print axioms restrict
#print axioms minimal
#print axioms necessary
#print axioms missing
end L4Factoidal.OWL.RdfBased.PlainVocabulary
