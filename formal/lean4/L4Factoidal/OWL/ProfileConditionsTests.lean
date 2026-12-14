/-
OWL 2 Profiles §§2–4 and OWL 2 Conformance §3.2.6.
Axiom closure, source annotations, and independent input ontologies
have different scopes. DL conditions remain a premise for membership.
-/
import L4Factoidal.OWL.ProfileRefinement

namespace L4Factoidal.OWL.Profiles.Profile.Tests
open L4Factoidal.RDF Struct Struct.Imports

private def dep : WfIri := ⟨"urn:dependency", rfl⟩
private def note : WfIri := ⟨nsRdfs ++ "comment", rfl⟩
private def flag : WfLiteral := ⟨⟨"true", xsdBoolean, none, none⟩, rfl⟩
private def ratio : WfLiteral := ⟨⟨"1/3", ⟨nsOwl ++ "rational", rfl⟩, none, none⟩, rfl⟩

private def importer : Ontology := { imports := [dep] }
private def imported (l : WfLiteral) : Ontology :=
  { iri := some dep, annotations := [.mk [.mk [] note (.lit l)] note (.iri dep)] }

/-- Two documents, an import edge, and no axioms. Only the ontology
annotation of the imported document contains the literal. -/
def bundle (l : WfLiteral) : DL.Family Bool where
  doc i := if i then (imported l).written else importer.written
  resolve i := if i = dep then some true else none
  apart := by
    intro i j a b x ha
    cases i <;> simp [importer, imported, Ontology.written] at ha

private theorem both (l : WfLiteral) (i : Bool) : Closure (bundle l).edge false i := by
  cases i
  · exact .self
  · exact .step .self ⟨dep, by simp [bundle, Ontology.written, importer], by simp [bundle]⟩

private theorem cover (l : WfLiteral) :
    ({} : Ontology).written.axioms = (bundle l).axiomSet false := by
  funext a
  apply propext
  constructor
  · intro h
    contradiction
  · rintro ⟨i, _, ha⟩
    cases i <;> simp [bundle, importer, imported, Ontology.written] at ha

private theorem docs (l : WfLiteral) (d : DL.Source) :
    (∃ o ∈ [importer, imported l], o.written = d) ↔
      ∃ i, Closure (bundle l).edge false i ∧ (bundle l).doc i = d := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left]
  constructor
  · rintro (e | e)
    · exact ⟨false, .self, e⟩
    · exact ⟨true, both l true, e⟩
  · rintro ⟨i, _, e⟩
    cases i
    · exact Or.inl e
    · exact Or.inr e

def supported : Profile → List String
  | .el => elDatatypes
  | .ql => qlDatatypes
  | .rl => rlDatatypes

private theorem importer_ok (p : Profile) : p.annotations importer.written := by
  cases p <;> simp [annotations, EL.Annotations, QL.Annotations, RL.Annotations,
    Profiles.Annotations, NamedAnnotations, AnnotationRules.source_iff, importer, Ontology.written]

private theorem imported_iff (p : Profile) (l : WfLiteral) :
    p.annotations (imported l).written ↔ LiteralAllowed (· ∈ supported p) l := by
  have iri (allowed : String → Prop) :
      AnnotationRules.allowedValue allowed (Structural.valueId (.iri dep)) := trivial
  have named : AnnotationRules.noAnonymous (Structural.valueId (.iri dep)) := trivial
  have lit : AnnotationRules.noAnonymous (Structural.valueId (.lit l)) := trivial
  cases p <;> simp [annotations, EL.Annotations, QL.Annotations, RL.Annotations,
    Profiles.Annotations, NamedAnnotations, AnnotationRules.source_iff, imported, Ontology.written,
    AnnotationRules.tree_iff, AnnotationRules.literal_iff, iri, named, lit, supported]

theorem imported_literal_iff (p : Profile) (l : WfLiteral) :
    p.Restrictions (bundle l) false ↔ LiteralAllowed (· ∈ supported p) l := by
  constructor
  · intro h
    exact (imported_iff p l).mp (h.annotations _ (both l true))
  · intro ok
    constructor
    · rw [← cover]
      cases p <;> simp [grammar, EL.AxiomSet, QL.AxiomSet, RL.AxiomSet, Ontology.written]
    · intro i _
      cases i
      · exact importer_ok p
      · exact (imported_iff p l).mpr ok
    · rw [← cover]
      cases p <;> simp [global, EL.RangeRestriction, Ontology.written]

theorem membership_iff {V : Type} (D : DS.DatatypeMap V) (p : Profile) (l : WfLiteral) :
    p.Conditions (bundle l) D false ↔
    (bundle l).Conditions D false ∧ LiteralAllowed (· ∈ supported p) l := by
  rw [← imported_literal_iff]
  exact ⟨fun h => ⟨h.dl, h.profile⟩, fun h => ⟨h.1, h.2⟩⟩

theorem excluded {V : Type} (D : DS.DatatypeMap V) :
    ¬ el.Conditions (bundle flag) D false ∧ ¬ ql.Conditions (bundle flag) D false ∧
    ¬ rl.Conditions (bundle ratio) D false := by
  have noFlag : ¬ LiteralAllowed (· ∈ elDatatypes) flag := by
    simp [LiteralAllowed, flag]
    decide +kernel
  have noRatio : ¬ LiteralAllowed (· ∈ rlDatatypes) ratio := by
    simp [LiteralAllowed, ratio]
    decide +kernel
  simp only [membership_iff]
  exact ⟨fun h => noFlag h.2, fun h => noFlag h.2, fun h => noRatio h.2⟩

/-- ProfileRefinement applies without assuming any particular map. -/
theorem exact_sources (p : Profile) (l : WfLiteral) :
    p.check (axiomUnion [importer, imported l]) [importer, imported l] = true ↔
      LiteralAllowed (· ∈ supported p) l :=
  (p.check_union_iff (docs l)).trans (imported_literal_iff p l)

/-- Using the merged axiom collection as the only source produces a
false positive whenever the imported literal is forbidden. -/
theorem lost_annotation (p : Profile) (l : WfLiteral)
    (bad : ¬ LiteralAllowed (· ∈ supported p) l) :
    let xs := [importer, imported l]
    let merged := axiomUnion xs
    p.check merged [merged] = true ∧ p.check merged xs = false := by
  constructor
  · cases p <;> rfl
  · exact Bool.eq_false_iff.mpr (fun h => bad ((exact_sources p l).mp h))

/-- Present the same sources in reverse order with a duplicate. Both
the axiom closure and the source enumeration still meet the hypotheses. -/
theorem reordered_membership {V : Type} (D : DS.DatatypeMap V) (p : Profile) (l : WfLiteral)
    (dl : (bundle l).Conditions D false) :
    p.check {} [imported l, importer, imported l] = true ↔
      p.Conditions (bundle l) D false := by
  apply p.check_iff_conditions (cover l) _ dl
  intro d
  rw [← docs l d]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  grind

/-- Reordering and duplicating input documents preserves the result
for arbitrary sources, including those with axioms and annotations. -/
theorem source_set (p : Profile) {xs ys : List Ontology}
    (same : ∀ o, o ∈ xs ↔ o ∈ ys) :
    p.check (axiomUnion xs) xs = p.check (axiomUnion ys) ys := by
  have ax : (axiomUnion xs).written.axioms = (axiomUnion ys).written.axioms := by
    funext a
    exact propext (by simp [axiomUnion, Ontology.written, same])
  apply Bool.eq_iff_iff.mpr
  simp only [check, Bool.and_eq_true, checkFragment_iff, ax, List.all_eq_true, same]

private def verdict (xs : List Ontology) :=
  let u := axiomUnion xs
  (el.check u xs, ql.check u xs, rl.check u xs)

#guard verdict [importer, imported flag] == (false, false, true)
#guard verdict [imported flag, importer, imported flag] == (false, false, true)
#guard verdict [importer, imported ratio] == (true, true, false)
#guard verdict [imported ratio, importer, imported ratio] == (true, true, false)
#guard verdict [importer, imported (Literal.string "ok")] == (true, true, true)
#guard verdict [axiomUnion [importer, imported flag]] == (true, true, true)
#guard verdict [axiomUnion [importer, imported ratio]] == (true, true, true)

-- EL §2.2.6 can fail at an importing root even when the local
-- productions pass at every source. An additional range in the
-- importer can also discharge an obligation of the imported source.
private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def t : WfIri := ⟨"urn:t", rfl⟩
private def c : ClassExpr := .cls ⟨"urn:C", rfl⟩
private def chain : Axiom := .subObjectPropertyOf [] (.chain [.prop p, .prop q]) (.prop t)
private def need : Axiom := .objectPropertyRange [] (.prop t) c
private def haveRange : Axiom := .objectPropertyRange [] (.prop q) c
private def localDoc (xs : List Axiom) : Ontology := { importer with axioms := xs }
private def remoteDoc (xs : List Axiom) : Ontology := { iri := some dep, axioms := xs }
private def elCheck (xs : List Ontology) : Bool := el.check (axiomUnion xs) xs

#guard elCheck [remoteDoc [chain]]
#guard elCheck [remoteDoc [need]]
#guard !elCheck [localDoc [chain], remoteDoc [need]]
#guard !elCheck [remoteDoc [chain, need]]
#guard elCheck [localDoc [haveRange], remoteDoc [chain, need]]
#guard elCheck [remoteDoc [chain, need], localDoc [haveRange], remoteDoc [chain, need]]
#guard !elCheck [localDoc [haveRange], { imported flag with axioms := [chain, need] }]

#print axioms imported_literal_iff
#print axioms membership_iff
#print axioms excluded
#print axioms exact_sources
#print axioms lost_annotation
#print axioms reordered_membership
#print axioms source_set

end L4Factoidal.OWL.Profiles.Profile.Tests
