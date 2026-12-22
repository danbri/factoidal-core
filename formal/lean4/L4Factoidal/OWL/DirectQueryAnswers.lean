/-
OWL 2 Conformance §2.2.2 and Direct Semantics §§2.3–2.5 (2012).
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/#Query_Answering_Tool
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/#Inference_Problems

Use the class, object and data assertion fragment of DirectQueries
with all its object and data variables free. The scoped interface
Context.Answers restricts tuples to the vocabulary. Enumeration of
terms occurring in the premise is a separate question. The two arities
count declared variable slots. An unused slot imposes no condition on
its component beyond scope. Each fixed tuple of individual names and
literals gives an ontology by simultaneous substitution. Answerhood is entailment
of that ontology. The question of existentially quantifying the variables
in each model is stated separately by BCQ.Answer.
-/
import L4Factoidal.OWL.DirectQueries
import L4Factoidal.OWL.ToolConformance

namespace L4Factoidal.OWL.DS.BCQ
open L4Factoidal.RDF Struct

structure Tuple (n m : Nat) where
  objects : Fin n → WfIri
  values : Fin m → WfLiteral

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D} {n m : Nat}

def Tuple.over (v : Vocabulary D) (t : Tuple n m) : Prop :=
  (∀ i, v.individuals (.named (t.objects i))) ∧ ∀ j, v.literals (t.values j)

def ObjectTerm.subst (t : Tuple n m) : ObjectTerm n → Individual
  | .individual a => a
  | .var i => .named (t.objects i)

def DataTerm.subst (t : Tuple n m) : DataTerm m → WfLiteral
  | .literal l => l
  | .var j => t.values j

def Atom.subst (t : Tuple n m) : Atom n m → Axiom
  | .cls c s => .classAssertion [] (.cls c) (s.subst t)
  | .obj p s u => .objectPropertyAssertion [] (.prop p) (s.subst t) (u.subst t)
  | .data p s l => .dataPropertyAssertion [] p (s.subst t) (l.subst t)

def Query.subst (q : Query n m) (t : Tuple n m) : DS.Ontology :=
  fun ax => ∃ a, q.conjuncts a ∧ a.subst t = ax

theorem Query.subst_finite (q : Query n m) (t : Tuple n m) :
    ∃ xs : List Axiom, ∀ ax, q.subst t ax ↔ ax ∈ xs := by
  obtain ⟨as, enumerates⟩ := q.finite
  exact ⟨as.map (Atom.subst t), fun ax => by simp only [subst, List.mem_map, enumerates]⟩

theorem Query.subst_scope {q : Query n m} {t : Tuple n m} (hq : q.over v) (ht : t.over v) :
    ∀ ax, q.subst t ax → Scope.axiom v ax := by
  have obj (s : ObjectTerm n) (ok : s.over v) : v.individuals (s.subst t) := by
    cases s with
    | individual _ => exact ok
    | var i => exact ht.1 i
  have val (u : DataTerm m) (ok : u.over v) : v.literals (u.subst t) := by
    cases u with
    | literal _ => exact ok
    | var i => exact ht.2 i
  rintro _ ⟨a,ha,rfl⟩
  have ok := hq a ha
  cases a <;> simp only [Atom.subst, Atom.over, Scope.axiom, Scope.expr, Scope.prop] at ok ⊢
  · exact ⟨ok.1,obj _ ok.2⟩
  · exact ⟨ok.1,obj _ ok.2.1,obj _ ok.2.2⟩
  · exact ⟨ok.1,obj _ ok.2.1,val _ ok.2.2⟩

variable (I : Interpretation v Obj Data) (t : Tuple n m)

theorem Atom.subst_iff (a : Atom n m) :
    I.holds (a.subst t) ↔ a.holds I (I.named ∘ t.objects) (I.literal ∘ t.values) := by
  have obj (s : ObjectTerm n) :
      I.individual (s.subst t) = s.denote I (I.named ∘ t.objects) := by cases s <;> rfl
  have val (u : DataTerm m) :
      I.literal (u.subst t) = u.denote I (I.literal ∘ t.values) := by cases u <;> rfl
  cases a <;> simp only [subst, Interpretation.holds, Interpretation.expr,
    Interpretation.op, holds, obj, val]

/-- A single interpretation of the anonymous constants is shared by
all atoms, even when some of the substituted axioms coincide. -/
theorem Query.model_subst_iff (q : Query n m) :
    I.Model (q.subst t) ↔ ∃ σ, ∀ a, q.conjuncts a →
      a.holds (I.reassign σ) (I.named ∘ t.objects) (I.literal ∘ t.values) := by
  apply exists_congr
  intro σ
  constructor
  · intro h a ha
    exact (a.subst_iff (I.reassign σ) t).mp (h _ ⟨a,ha,rfl⟩)
  · rintro h _ ⟨a,ha,rfl⟩
    exact (a.subst_iff (I.reassign σ) t).mpr (h a ha)

/-- Raw truth condition underlying Context.Answers. As with DS.Entails,
the arguments must be over the vocabulary for an OWL reading.
Keep the tuple fixed across models. Anonymous assignments and
object and data domains may differ from one model to the next. -/
def Query.answers (v : Vocabulary D) (O : DS.Ontology) (q : Query n m) : Tuple n m → Prop :=
  Conformance.Query.Answers (Entails v) O q.subst

theorem Query.answers_iff (q : Query n m) (O : DS.Ontology) :
    q.answers v O t ↔ ∀ (o d : Type) (J : Interpretation v o d), J.Model O →
      ∃ σ, ∀ a, q.conjuncts a →
        a.holds (J.reassign σ) (J.named ∘ t.objects) (J.literal ∘ t.values) := by
  simp only [answers, Conformance.Query.Answers, Entails, model_subst_iff]

/-- Fixed anonymous constants would be interpreted by BCQ.TrueIn using
the given interpretation. For queries without them we may forget the
answer tuple and existentially quantify all variables. -/
def ObjectTerm.rigid : ObjectTerm n → Prop
  | .individual (.anon _) => False
  | _ => True

def Atom.rigid : Atom n m → Prop
  | .cls _ s | .data _ s _ => s.rigid
  | .obj _ s u => s.rigid ∧ u.rigid

theorem answer_of_tuple {q : Query n m} {O : DS.Ontology}
    (rigid : ∀ a, q.conjuncts a → a.rigid) (ans : q.answers v O t) : Answer v O q := by
  intro o d J model
  obtain ⟨σ,all⟩ := (q.answers_iff t O).mp ans o d J model
  let x := J.named ∘ t.objects
  have stable (s : ObjectTerm n) (ok : s.rigid) :
      s.denote (J.reassign σ) x = s.denote J x := by
    cases s with
    | var _ => rfl
    | individual i => cases i <;> first | rfl | contradiction
  refine ⟨x,J.literal ∘ t.values,?_⟩
  intro a ha
  have h := all a ha
  have ok := rigid a ha
  cases a with
  | cls c s =>
    rw [Atom.holds, ← stable s ok]
    exact h
  | obj p s u =>
    rw [Atom.holds, ← stable s ok.1, ← stable u ok.2]
    exact h
  | data p s u =>
    rw [Atom.holds, ← stable s ok]
    cases u <;> exact h

#print axioms Query.subst_finite
#print axioms Query.subst_scope
#print axioms Atom.subst_iff
#print axioms Query.model_subst_iff
#print axioms Query.answers_iff
#print axioms answer_of_tuple
end L4Factoidal.OWL.DS.BCQ

namespace L4Factoidal.OWL.DS.Context
variable {V : Type} {standard : DatatypeMap V} (C : Context standard)
  {n m : Nat}

/-- Only named individuals and literals over this vocabulary can be
returned as components. No distinctness condition is imposed. -/
abbrev Tuple (n m : Nat) := { t : BCQ.Tuple n m // t.over C.vocab }

def instantiate (q : C.Query n m) (t : C.Tuple n m) : C.Theory :=
  ⟨q.val.subst t.val, BCQ.Query.subst_scope q.property t.property⟩

def Answers (O : C.Theory) (q : C.Query n m) : C.Tuple n m → Prop :=
  Conformance.Query.Answers C.Consequence O (C.instantiate q)

theorem answers_iff (O : C.Theory) (q : C.Query n m) (t : C.Tuple n m) :
    C.Answers O q t ↔ q.val.answers C.vocab O.val t.val := Iff.rfl

/-- Co-denoting names or literals are interchangeable in an answer.
Term tuples remain distinct as syntax. The equalities are only needed
in premise models, so they may follow from the ontology itself. -/
theorem answers_congr {O : C.Theory} (q : C.Query n m) {s t : C.Tuple n m}
    (agree : ∀ (o d : Type) (J : Interpretation C.vocab o d), J.Model O.val →
      (∀ i, J.named (s.val.objects i) = J.named (t.val.objects i)) ∧
      (∀ j, J.literal (s.val.values j) = J.literal (t.val.values j))) :
    C.Answers O q s ↔ C.Answers O q t := by
  rw [C.answers_iff, C.answers_iff, BCQ.Query.answers_iff, BCQ.Query.answers_iff]
  refine forall_congr' fun o => forall_congr' fun d => forall_congr' fun J =>
    forall_congr' fun h => ?_
  obtain ⟨names, values⟩ := agree o d J h
  have namedEq : J.named ∘ s.val.objects = J.named ∘ t.val.objects := funext names
  have literalEq : J.literal ∘ s.val.values = J.literal ∘ t.val.values := funext values
  rw [namedEq, literalEq]

theorem answer_of_tuple {O : C.Theory} {q : C.Query n m} {t : C.Tuple n m}
    (rigid : ∀ a, q.val.conjuncts a → a.rigid) (h : C.Answers O q t) :
    C.Answer O q :=
  BCQ.answer_of_tuple t.val rigid ((C.answers_iff O q t).mp h)

#print axioms answers_iff
#print axioms answers_congr
#print axioms answer_of_tuple
end L4Factoidal.OWL.DS.Context
