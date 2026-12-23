/-
OWL 2 Direct Semantics, Tables 4 and 10, §§2.3–2.5.
https://www.w3.org/TR/2009/REC-owl2-direct-semantics-20091027/
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

New-Feature-ObjectQCR-002. The axioms below transcribe the two
Functional-Style Syntax documents from third_party/testing/owl/all.rdf.
The declarations are retained. The reading assumes the displayed
structural objects and the usual agreement of the chosen datatype map
with the standard for the edition. No parsing, mapping or DL profile
result is inferred here.
-/
import L4Factoidal.OWL.DirectMaximum
import L4Factoidal.OWL.DirectEditions

namespace L4Factoidal.OWL.DS
open L4Factoidal.RDF Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}

/-- Bridge, OWL 2 Direct Semantics Tables 4 and 10.
Says: explicit inequality excludes a second qualified filler in Direct Semantics.
Does not say: a distinct spelling alone proves inequality. -/
theorem Interpretation.qualified_complement (I : Interpretation v Obj Data)
    {p : ObjPropExpr} {c : ClassExpr} {x a b : Obj}
    (limit : I.expr (.maxCard 1 p (some c)) x)
    (left : I.op p x a) (right : I.op p x b) (member : I.expr c b)
    (apart : a ≠ b) : I.expr (.complement c) a := by
  rw [Interpretation.expr]
  exact fun also => apart ((I.objectMaxOne_qualified p c x).mp limit a b left also right member)

namespace ObjectQCR002

def woman : WfIri := ⟨"http://example.org/Woman",rfl⟩
def fatherOf : WfIri := ⟨"http://example.org/fatherOf",rfl⟩
def peter : WfIri := ⟨"http://example.org/Peter",rfl⟩
def stewie : WfIri := ⟨"http://example.org/Stewie",rfl⟩
def meg : WfIri := ⟨"http://example.org/Meg",rfl⟩

/-- The six axioms common to the premise and the negative control. -/
def common : Ontology := fun a =>
  a = .declaration [] .objectProperty fatherOf ∨
  a = .declaration [] .cls woman ∨
  a = .objectPropertyAssertion [] (.prop fatherOf) (.named peter) (.named stewie) ∨
  a = .objectPropertyAssertion [] (.prop fatherOf) (.named peter) (.named meg) ∨
  a = .classAssertion [] (.cls woman) (.named meg) ∨
  a = .classAssertion [] (.maxCard 1 (.prop fatherOf) (some (.cls woman))) (.named peter)

def premise : Ontology := fun a =>
  common a ∨ a = .differentIndividuals [] [.named stewie,.named meg]

def conclusion : Ontology := fun a =>
  a = .declaration [] .cls woman ∨
  a = .classAssertion [] (.complement (.cls woman)) (.named stewie)

/-- One vocabulary containing the five names and the required built-ins.
Neither graph uses a data literal. -/
def vocabulary (D : DatatypeMap V) : Vocabulary D :=
  { Vocabulary.minimal D with
    classes c := c = woman ∨ (Vocabulary.minimal D).classes c
    objects p := p = fatherOf ∨ (Vocabulary.minimal D).objects p
    individuals a := a = .named peter ∨ a = .named stewie ∨ a = .named meg
    hasThing := .inr (Vocabulary.minimal D).hasThing
    hasNothing := .inr (Vocabulary.minimal D).hasNothing
    hasTopObject := .inr (Vocabulary.minimal D).hasTopObject
    hasBottomObject := .inr (Vocabulary.minimal D).hasBottomObject }

/-- Invariant.
Says: the supplied vocabulary covers both sets of structural axioms.
Does not say: a reader recovers these axioms from the original documents. -/
theorem in_scope (D : DatatypeMap V) :
    (∀ a, premise a → Scope.axiom (vocabulary D) a) ∧
    (∀ a, conclusion a → Scope.axiom (vocabulary D) a) := by
  constructor
  · rintro _ ((rfl | rfl | rfl | rfl | rfl | rfl) | rfl) <;>
      simp [Scope.axiom,Scope.expr,Scope.prop,vocabulary]
  · rintro _ (rfl | rfl) <;> simp [Scope.axiom,Scope.expr,vocabulary]

/-- Invariant.
Says: none of the three axiom sets uses a key.
Does not say: both editions always give the same key semantics. -/
private theorem keyFree :
    FirstEdition.KeyFree common ∧ FirstEdition.KeyFree premise ∧ FirstEdition.KeyFree conclusion := by
  simp [FirstEdition.KeyFree,premise,common,conclusion]

variable (v : Vocabulary D)

/-- Bridge, OWL 2 Direct Semantics Tables 4 and 10.
Says: both Direct editions entail the complement assertion from these axioms.
Does not say: An RDF graph must contain a complement witness. -/
theorem consequence :
    Entails v premise conclusion ∧ FirstEdition.Entails v premise conclusion := by
  suffices ent : Entails v premise conclusion from
    ⟨ent,(FirstEdition.keyFree_entails keyFree.2.1 keyFree.2.2).mpr ent⟩
  rintro o d I ⟨σ,sat⟩
  have left := sat _ (.inl (.inr (.inr (.inl rfl))))
  have right := sat _ (.inl (.inr (.inr (.inr (.inl rfl)))))
  have member := sat _ (.inl (.inr (.inr (.inr (.inr (.inl rfl))))))
  have limit := sat _ (.inl (.inr (.inr (.inr (.inr (.inr rfl))))))
  have different := sat _ (.inr rfl)
  refine ⟨σ,?_⟩
  rintro _ (rfl | rfl)
  · trivial
  · have distinct : Individual.named stewie ≠ Individual.named meg :=
      fun eq => (by decide +kernel : stewie ≠ meg) (Individual.named.inj eq)
    exact (I.reassign σ).qualified_complement
      (x := I.named peter) (a := I.named stewie) (b := I.named meg)
      (p := .prop fatherOf) (c := .cls woman) limit left right member
      (different (.named stewie) (by simp) (.named meg) (by simp) distinct)

/-- Meg alone inhabits Woman. Peter and Stewie may coincide. In the
control, Stewie and Meg coincide instead. The data domain extends
the chosen value space and can be infinite. -/
private def exampleModel (together : Bool) : Interpretation v Bool (Option V) where
  objNonempty := ⟨false⟩
  defaultData := none
  embed := some
  injective _ _ := Option.some.inj
  cls c x := c = thing ∨ c = woman ∧ x = true
  obj p _ _ := p = topObject ∨ p = fatherOf
  dp p _ _ := p = topData
  named i := if i = meg then true else if i = stewie then together else false
  anonymous _ := false
  datatype t y := t = rdfsLiteral ∨ ∃ a, D.space t a ∧ some a = y
  isNamed _ := True
  thing _ := .inl rfl
  nothing _ h := h.elim (by decide +kernel) (fun e => (by decide +kernel : nothing ≠ woman) e.1)
  topObject _ _ := .inl rfl
  bottomObject _ _ := by decide +kernel
  topData _ _ := rfl
  bottomData _ _ := by decide +kernel
  literalTop _ := .inl rfl
  agrees _ ht _ := or_iff_right (fun eq => D.excludesLiteral (eq ▸ ht))
  named_mem _ _ := trivial

/-- Invariant.
Says: both assignments satisfy the six shared axioms.
Does not say: the two children must denote different objects. -/
private theorem shared (together : Bool) : (exampleModel v together).Satisfies common := by
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
  · trivial
  · trivial
  · exact .inr rfl
  · exact .inr rfl
  · rw [Interpretation.holds, Interpretation.expr]
    exact .inr ⟨rfl,rfl⟩
  · apply ((exampleModel v together).objectMaxOne_qualified (.prop fatherOf) (.cls woman) _).mpr
    have single : ∀ x, (exampleModel v together).expr (.cls woman) x → x = true := by
      intro x h
      rw [Interpretation.expr] at h
      exact (h.resolve_left (by decide +kernel : woman ≠ thing)).2
    exact fun y z _ hy _ hz => (single y hy).trans (single z hz).symm

/-- Bridge, OWL 2 Direct Semantics Tables 4 and 10.
Says: the premise has a Direct model under both editions at the given map.
Does not say: every model identifies Peter with Stewie. -/
theorem consistent : Satisfiable v premise ∧ FirstEdition.Satisfiable v premise := by
  have ok : (exampleModel v false).Satisfies premise := by
    rintro a (h | rfl)
    · exact shared v false a h
    · intro x hx y hy ne
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact (ne rfl).elim | exact (by decide : false ≠ true) | exact (by decide : true ≠ false)
  exact ⟨⟨_,_,_,Interpretation.satisfies_model _ ok⟩,
    ⟨_,_,_,(FirstEdition.keyFree_model _ keyFree.2.1).mpr (Interpretation.satisfies_model _ ok)⟩⟩

/-- Bridge, OWL 2 Direct Semantics Tables 4 and 10.
Says: removing DifferentIndividuals permits a countermodel in both editions.
Does not say: distinct individual names always co-refer. -/
theorem without_difference :
    ¬ Entails v common conclusion ∧ ¬ FirstEdition.Entails v common conclusion := by
  suffices no : ¬ Entails v common conclusion from
    ⟨no,fun h => no ((FirstEdition.keyFree_entails keyFree.1 keyFree.2.2).mp h)⟩
  intro ent
  obtain ⟨σ,sat⟩ := ent _ _ _ (Interpretation.satisfies_model _ (shared v true))
  have bad := sat _ (.inr rfl)
  rw [Interpretation.holds, Interpretation.expr, Interpretation.expr] at bad
  exact bad (.inr ⟨rfl,rfl⟩)

#print axioms Interpretation.qualified_complement
#print axioms in_scope
#print axioms consequence
#print axioms consistent
#print axioms without_difference
end ObjectQCR002
end L4Factoidal.OWL.DS
