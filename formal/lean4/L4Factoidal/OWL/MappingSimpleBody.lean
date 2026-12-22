/-
OWL 2 Mapping to RDF Graphs (2012), §3.2, Tables 10–18.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

A sufficient condition for failure, independent of parsing order.
If a body has no annotations or expression, compound or frame heads,
each remaining triple needs its own single-triple Table 16 reading.
This condition allows blank nodes, including anonymous individuals.
-/
import L4Factoidal.OWL.MappingSpec

namespace L4Factoidal.OWL.Mapping.SimpleBody
open L4Factoidal.RDF Struct Axioms

def Plain (t : Triple) : Prop :=
  t.p ∉ [owlPropertyChainAxiom, owlDisjointUnionOf, owlHasKey] ∧
  match t.s with
  | .iri _ => t.p ∉ [owlComplementOf, owlUnionOf, owlIntersectionOf, owlOneOf]
  | .bnode _ => t.p ≠ owlInverseOf ∧
      (t.p = rdfType → t.o ∈ [Term.iri owlNamedIndividual, Term.iri owlAnnotation])

structure Simple (g : GraphDen) (d : Declarations) : Prop where
  plain : ∀ t ∈ g, Plain t
  noAP : ∀ t ∈ g, ¬ d .annotationProperty t.p

variable {g u : GraphDen} {a z : Assignments} {d : Declarations} {r : Occurrence}
  {t : Triple} {s : GraphDen}

theorem Simple.noAnnotations (h : Simple g d) {out : ANN.State}
    (run : ANN.Run (d .annotationProperty) (ANN.start g) out) : out = ANN.start g := by
  cases run with
  | done => rfl
  | next step _ =>
    cases step with
    | take ok _ => exact False.elim (h.noAP _ ok.1 ok.2.1)

theorem Simple.exhausted (h : Simple g d) (a : Assignments) :
    Expressions.Exhausted a g := by
  intro f a' rule sub
  cases rule with
  | inverse pat =>
    cases pat
    exact (h.plain _ (sub (Eq.refl _))).2.1 rfl
  | data pat =>
    rcases pat.typed with hx | hx <;>
      exact absurd ((h.plain _ (sub hx)).2.2 rfl) (by simp only [typeTriple]; decide)
  | cls pat =>
    rcases pat.type_mem with hx | hx <;>
      exact absurd ((h.plain _ (sub hx)).2.2 rfl) (by simp only [typeTriple]; decide)

theorem Simple.fixed (h : Simple g d) (run : Expressions.Run a g z u) :
    a = z ∧ g = u := by
  cases run with
  | done => exact ⟨rfl,rfl⟩
  | step _ rule sub _ _ => exact False.elim (h.exhausted _ _ _ rule sub)

private theorem noCompound (rule : Compound a r s) : ¬ Plain r.main := by
  cases rule <;> simp +decide [Plain, typeTriple]

private theorem noLegacy (rule : Legacy a r s) : ¬ Plain r.main := by
  cases rule <;> simp [Plain]

private theorem Simple.noExtra (h : Simple g d) {m : Pattern} (sub : m.triples ⊆ g) :
    m.extra = ∅ := by
  have inc : m.extra ⊆ g := fun _ hx => sub (.inr (.inr hx))
  generalize eq : m.extra = e at inc
  unfold Pattern.extra at eq
  split at eq <;> subst e
  · have ty := h.plain _ ((reifies_iff ..).mp inc).1
    exact absurd (ty.2.2 rfl) (by simp +decide)
  · rfl

/-- In particular no side triple can be silently consumed with another row. -/
theorem Simple.binary (h : Simple g d) {ann : ANN.Store} {ordinary legacy : Result}
    (ax : Axioms.Run a ann g ordinary u) (last : LegacyRun a u legacy) (mem : t ∈ g) :
    ∃ body, Binary a ⟨t,body⟩ := by
  by_cases kept : t ∈ u
  · obtain ⟨_,_,rule,_,sub,_⟩ := last.accounted kept
    exact (noLegacy rule (h.plain _ (ax.subset (sub (.inl rfl))))).elim
  obtain ⟨m,tab,inside,sub,_⟩ := ax.accounted mem kept
  rcases tab with ⟨body,side⟩ | co
  · have eq : t = m.row.main := by
      simpa [Pattern.triples, side, h.noExtra sub] using inside
    rw [eq]
    exact ⟨m.row.body, body⟩
  · exact (noCompound co (h.plain _ (sub (.inl rfl)))).elim

/-- Neither a declaration nor a Table 18 enumeration can use a blank
subject. Retain the alternatives of class and property assertions. -/
def Orphan (a : Assignments) (t : Triple) : Prop :=
  (match t.s with | .iri _ => False | .bnode _ => True) ∧
  (t.p = owlOneOf ∨ (t.p = rdfType ∧
    (match t.o with | .iri i => a.CE (.iri i) = none | _ => False) ∧
    t.o ∈ [Term.iri owlNamedIndividual, Term.iri owlAnnotation])) ∧
  a.OPE (.iri t.p) = none ∧ a.DPE (.iri t.p) = none

theorem noBinary (rule : Binary a r) : ¬ Orphan a r.main := by
  cases rule with
  | characteristic ch _ => cases ch <;> simp +decide [Orphan, typeTriple, characteristicType]
  | classAssertion x hy =>
    rename_i y c
    cases y <;> simp +decide [Orphan, Subject.toTerm, hy]
  | objectPropertyAssertion _ _ hy => simp [Orphan, hy]
  | dataPropertyAssertion _ _ hy _ => simp [Orphan, hy]
  | annotationProperty h => cases h <;> simp [Orphan]
  | _ => simp +decide [Orphan, typeTriple]

def Failure (g : GraphDen) (imported : Declarations) : Prop :=
  ∃ h, Header.Unique g h ∧
    let body := declarationResidual (h.residual g)
    let decl := AllDecl body imported
    Simple body decl ∧ ∃ t ∈ body, Orphan (initial decl) t

theorem Failure.no_parses {o : StructuralOntology} (f : Failure g d) : ¬ Parses g d o := by
  rintro ⟨der, _⟩
  obtain ⟨h, unique, simple, t, mem, bad⟩ := f
  have eq := unique.2 der.header der.prepared.unique.1
  subst h
  have expr := der.expressions
  rw [simple.noAnnotations der.prepared.run] at expr
  obtain ⟨aEq, gEq⟩ := simple.fixed expr
  have ax := der.axioms
  have last := der.compatibility
  rw [← gEq, ← aEq] at ax
  rw [← aEq] at last
  obtain ⟨_, rule⟩ := simple.binary ax last mem
  exact noBinary rule bad

#print axioms Simple.binary
#print axioms Failure.no_parses
end L4Factoidal.OWL.Mapping.SimpleBody
