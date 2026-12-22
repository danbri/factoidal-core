/-
RDF Concepts §§6.1–6.6 and RDF Semantics §0.3, 10 February 2004.
https://www.w3.org/TR/2004/REC-rdf-concepts-20040210/
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/

A plain literal has an optional language tag. A typed literal always
has a datatype URI reference. They are separate syntactic categories
even when an interpretation gives them the same denotation.
-/
import L4Factoidal.RDF.Interpretation

namespace L4Factoidal.RDF.Spec2004

structure Plain where
  text : String
  language : Option String
  deriving DecidableEq, Repr

structure Typed where
  text : String
  datatype : WfIri
  deriving DecidableEq, Repr

inductive Object where
  | iri (i : WfIri)
  | bnode (b : BNodeId)
  | plain (l : Plain)
  | typed (l : Typed)
  deriving DecidableEq, Repr

structure Statement where
  s : RDF.Subject
  p : WfIri
  o : Object
  deriving DecidableEq, Repr

/-- Concepts §6.2. Graphs are sets, using a common blank node scope. -/
abbrev Graph2004 := Statement → Prop

namespace Graph2004

def Subset (g h : Graph2004) : Prop := ∀ t, g t → h t
def union (g h : Graph2004) : Graph2004 := fun t => g t ∨ h t
def singleton (t : Statement) : Graph2004 := fun u => u = t

theorem ext {g h : Graph2004} (same : ∀ t, g t ↔ h t) : g = h :=
  funext fun t => propext (same t)

theorem union_self (g : Graph2004) : union g g = g :=
  ext fun _ => ⟨fun h => h.elim id id, Or.inl⟩

theorem union_comm (g h : Graph2004) : union g h = union h g := ext fun _ => or_comm

end Graph2004

/-- Semantics §0.3. Blank nodes are outside the set of names. -/
structure Vocabulary where
  iri : WfIri → Prop
  plain : Plain → Prop
  typed : Typed → Prop

/-- Only URI references in subject, predicate and object positions
contribute URI names. Occurrence solely inside a typed literal does
not place the datatype reference in the vocabulary. -/
def Graph2004.vocabulary (g : Graph2004) : Vocabulary where
  iri i := ∃ t, g t ∧ (t.s = .iri i ∨ t.p = i ∨ t.o = .iri i)
  plain l := ∃ t, g t ∧ t.o = .plain l
  typed l := ∃ t, g t ∧ t.o = .typed l

namespace Vocabulary

def Subset (v w : Vocabulary) : Prop :=
  (∀ i, v.iri i → w.iri i) ∧ (∀ l, v.plain l → w.plain l) ∧ (∀ l, v.typed l → w.typed l)

def CoversSubject (v : Vocabulary) : RDF.Subject → Prop
  | .iri i => v.iri i
  | .bnode _ => True

def CoversObject (v : Vocabulary) : Object → Prop
  | .iri i => v.iri i
  | .bnode _ => True
  | .plain l => v.plain l
  | .typed l => v.typed l

def CoversStatement (v : Vocabulary) (t : Statement) : Prop :=
  v.CoversSubject t.s ∧ v.iri t.p ∧ v.CoversObject t.o

def Covers (v : Vocabulary) (g : Graph2004) : Prop :=
  ∀ t, g t → v.CoversStatement t

variable {v w : Vocabulary} {g h : Graph2004}

theorem covers_iff : v.Covers g ↔ g.vocabulary.Subset v := by
  constructor
  · intro cover
    refine ⟨?_,?_,?_⟩
    · rintro i ⟨t,ht,hs | hp | ho⟩
      · have hit := (cover t ht).1
        rw [hs] at hit
        exact hit
      · exact hp ▸ (cover t ht).2.1
      · have hit := (cover t ht).2.2
        rw [ho] at hit
        exact hit
    · rintro l ⟨t,ht,ho⟩
      have hit := (cover t ht).2.2
      rw [ho] at hit
      exact hit
    · rintro l ⟨t,ht,ho⟩
      have hit := (cover t ht).2.2
      rw [ho] at hit
      exact hit
  · rintro ⟨iri,plain,typed⟩ t ht
    refine ⟨?_,iri _ ⟨t,ht,.inr (.inl rfl)⟩,?_⟩
    · cases hs : t.s with
      | iri i => exact iri i ⟨t,ht,.inl hs⟩
      | bnode => trivial
    · cases ho : t.o with
      | iri i => exact iri i ⟨t,ht,.inr (.inr ho)⟩
      | bnode => trivial
      | plain l => exact plain l ⟨t,ht,ho⟩
      | typed l => exact typed l ⟨t,ht,ho⟩

theorem covers_own (g : Graph2004) : g.vocabulary.Covers g :=
  covers_iff.mpr ⟨fun _ => id, fun _ => id, fun _ => id⟩

theorem Covers.mono (cover : v.Covers g) (sub : h.Subset g) : v.Covers h :=
  fun t ht => cover t (sub t ht)

theorem Covers.weaken (cover : v.Covers g) (sub : v.Subset w) : w.Covers g := by
  obtain ⟨hi,hp,ht⟩ := covers_iff.mp cover
  exact covers_iff.mpr ⟨fun i h => sub.1 i (hi i h), fun l h => sub.2.1 l (hp l h),
    fun l h => sub.2.2 l (ht l h)⟩

theorem covers_union : v.Covers (g.union h) ↔ v.Covers g ∧ v.Covers h :=
  ⟨fun both => ⟨fun t ht => both t (.inl ht), fun t ht => both t (.inr ht)⟩,
   fun ⟨left,right⟩ t ht => ht.elim (left t) (right t)⟩

theorem covers_singleton (t : Statement) :
    v.Covers (Graph2004.singleton t) ↔ v.CoversStatement t :=
  ⟨fun cover => cover t rfl, fun hit _ eq => (show _ = t from eq) ▸ hit⟩

end Vocabulary

/-! ## Abstract syntax conditions -/

/-- External standards used by Concepts §§6.4–6.5. The first predicate
tests whether §6.4 encoding gives an absolute RFC 2396 URI with optional
fragment. OWL 2 RDF-Based Semantics §2.1 supplies its RFC 3987 IRI
condition instead. The second tests the RFC 3066 language tag grammar.
The shared WfIri carrier alone does not certify §6.4. -/
structure Syntax where
  absolute : WfIri → Prop
  languageTag : String → Prop

def Syntax.Reference (σ : Syntax) (i : WfIri) : Prop :=
  (∀ c ∈ i.val.toList, 0x20 ≤ c.toNat ∧ (c.toNat < 0x7f ∨ 0x9f < c.toNat)) ∧
  σ.absolute i

/-- Language tags in abstract syntax have already been normalised.
NFC for the Unicode lexical form is a recommendation only. -/
def Plain.Valid (l : Plain) (σ : Syntax) : Prop :=
  ∀ tag ∈ l.language, σ.languageTag tag ∧ langTagCanonical tag = true

/-- A lexical form outside the datatype's lexical space is allowed by
the syntax, even if no corresponding literal value exists (§6.5.2). -/
def Typed.Valid (l : Typed) (σ : Syntax) : Prop := σ.Reference l.datatype

def Vocabulary.Valid (v : Vocabulary) (σ : Syntax) : Prop :=
  (∀ i, v.iri i → σ.Reference i) ∧ (∀ l, v.plain l → l.Valid σ) ∧
  (∀ l, v.typed l → l.Valid σ)

def Graph2004.Valid (g : Graph2004) (σ : Syntax) : Prop := g.vocabulary.Valid σ

/-! ## Partial comparison with the shared RDF term representation -/

/-- The shared carrier reserves two datatype names for tagged literals.
They can occur as ordinary datatype references in 2004 syntax. -/
def Object.Projectable : Object → Prop
  | .plain ⟨_,some tag⟩ => langTagCanonical tag = true
  | .typed l => l.datatype ≠ rdfLangString ∧ l.datatype ≠ rdfDirLangString
  | _ => True

def Object.project : (o : Object) → o.Projectable → RDF.Term
  | .iri i, _ => .iri i
  | .bnode b, _ => .bnode b
  | .plain ⟨s,none⟩, _ => .literal (Literal.string s)
  | .plain ⟨s,some tag⟩, h =>
    .literal ⟨⟨s,rdfLangString,some tag,none⟩, by simpa [literalWf, Projectable] using h⟩
  | .typed l, h =>
    .literal ⟨⟨l.text,l.datatype,none,none⟩, by simpa [literalWf, Projectable] using h⟩

def Statement.project (t : Statement) (h : t.o.Projectable) : RDF.Triple :=
  ⟨t.s,t.p,t.o.project h⟩

def Graph2004.Projectable (g : Graph2004) : Prop := ∀ t, g t → t.o.Projectable

/-- Direct image of a set of statements. A proof for every member is
required, so unrepresentable statements cannot silently disappear. -/
def Graph2004.project (g : Graph2004) (ok : g.Projectable) : GraphDen :=
  ⟨fun u => ∃ t, ∃ ht : g t, t.project (ok t ht) = u⟩

theorem Graph2004.mem_project_iff {g : Graph2004} {ok : g.Projectable} {t : RDF.Triple} :
    t ∈ g.project ok ↔ ∃ s, ∃ h : g s, s.project (ok s h) = t := Iff.rfl

/-- A bare string and a string carrying an explicit datatype are
distinct RDF 2004 terms with the same shared representation. Term
inequality is compatible with their denoting the same literal value. -/
theorem Object.string_collision (s : String) :
    (.plain ⟨s,none⟩ : Object) ≠ .typed ⟨s,xsdString⟩ ∧
    (Object.plain ⟨s,none⟩).project True.intro =
      (Object.typed ⟨s,xsdString⟩).project (by simp only [Projectable]; decide) :=
  ⟨by simp, rfl⟩

/-- For a partial inverse, interpret a shared xsd:string as a bare
plain literal. The left inverse law below states the exact restriction. -/
def Object.recover : RDF.Term → Option Object
  | .iri i => some (.iri i)
  | .bnode b => some (.bnode b)
  | .tripleTerm .. => none
  | .literal l =>
    match l.val.direction, l.val.langTag with
    | some _, _ => none
    | none, some tag => some (.plain ⟨l.val.lexicalForm,some tag⟩)
    | none, none =>
      if l.val.datatype = xsdString then some (.plain ⟨l.val.lexicalForm,none⟩)
      else some (.typed ⟨l.val.lexicalForm,l.val.datatype⟩)

def Object.Unambiguous : Object → Prop
  | .typed l => l.datatype ≠ xsdString
  | _ => True

theorem Object.recover_project {o : Object} (ok : o.Projectable) :
    recover (o.project ok) = some o ↔ o.Unambiguous := by
  cases o with
  | iri | bnode => exact iff_true_intro rfl
  | plain l =>
    obtain ⟨s,_ | tag⟩ := l <;> exact iff_true_intro rfl
  | typed l =>
    obtain ⟨s,d⟩ := l
    by_cases h : d = xsdString <;> simp [project,recover,Unambiguous,h]

theorem Statement.project_injective {s t : Statement} (hs : s.o.Projectable)
    (ht : t.o.Projectable) (us : s.o.Unambiguous) (ut : t.o.Unambiguous)
    (eq : s.project hs = t.project ht) : s = t := by
  have obj := congrArg (fun u : RDF.Triple => Object.recover u.o) eq
  change Object.recover (s.o.project hs) = Object.recover (t.o.project ht) at obj
  rw [(Object.recover_project hs).mpr us, (Object.recover_project ht).mpr ut] at obj
  exact Statement.mk.injEq .. |>.mpr ⟨congrArg RDF.Triple.s eq,
    congrArg RDF.Triple.p eq, Option.some.inj obj⟩

def Graph2004.Unambiguous (g : Graph2004) : Prop := ∀ t, g t → t.o.Unambiguous

theorem Graph2004.project_injective {g h : Graph2004} (pg : g.Projectable) (ph : h.Projectable)
    (ug : g.Unambiguous) (uh : h.Unambiguous) (eq : g.project pg = h.project ph) : g = h := by
  apply ext
  intro t
  constructor
  · intro hg
    have mem : t.project (pg t hg) ∈ h.project ph := eq ▸
      (show t.project (pg t hg) ∈ g.project pg from ⟨t,hg,rfl⟩)
    obtain ⟨u,hu,e⟩ := mem
    exact Statement.project_injective _ _ (uh u hu) (ug t hg) e ▸ hu
  · intro hh
    have mem : t.project (ph t hh) ∈ g.project pg := eq ▸
      (show t.project (ph t hh) ∈ h.project ph from ⟨t,hh,rfl⟩)
    obtain ⟨u,hu,e⟩ := mem
    exact Statement.project_injective _ _ (ug u hu) (uh t hh) e ▸ hu

#print axioms Vocabulary.covers_iff
#print axioms Object.string_collision
#print axioms Object.recover_project
#print axioms Graph2004.project_injective

end L4Factoidal.RDF.Spec2004
