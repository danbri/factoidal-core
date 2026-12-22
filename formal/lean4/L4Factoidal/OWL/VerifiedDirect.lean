/-
A client of OWL 2 Direct Semantics (2012) and Conformance §2.2.1.
A successful retrieval gives a logical projection for each family.
Try the existing checker first. When it is undecided, seek a certificate
on the same inputs. Keep the selected proof separate from its rendering
as a response. A recorded failure always takes precedence.
-/
import L4Factoidal.OWL.MappingVerification
import L4Factoidal.OWL.Conformance
import L4Factoidal.OWL.XmlLiteralCheck

namespace L4Factoidal.OWL.Mapping.Resolve.Verified
open L4Factoidal.RDF Struct Conformance

/-- Keep checks that use a specific datatype map distinct from
certificates valid for arbitrary maps. -/
inductive Additional (xs : List Axiom) : Option (List Axiom) → Type where
  | general {goal} (e : Verification.Evidence xs goal) : Additional xs goal
  | xml (h : XmlLiteralCheck.check xs = true) : Additional xs none

namespace Additional
variable {xs : List Axiom} {goal : Option (List Axiom)}

def answer : Additional xs goal → Bool
  | .general e => e.answer
  | .xml .. => false

def description : Additional xs goal → String
  | .general e => e.description
  | .xml .. => "L4Factoidal.OWL.XmlLiteralCheck.check"

def objects : Additional xs goal → Option Nat
  | .general e => e.objects
  | .xml .. => none

def requires {V : Type} (D : DS.DatatypeMap V) : Additional xs goal → Prop
  | .general _ => True
  | .xml .. => DS.XmlLiteral.Injective D

def solve (limits : Finite.Limits) (xs : List Axiom) (goal : Option (List Axiom)) :
    Option (Additional xs goal) :=
  (Verification.solve limits xs goal).map .general <|>
    match goal with
    | none => if h : XmlLiteralCheck.check xs then some (.xml h) else none
    | some _ => none

end Additional

structure Report (xs : List Axiom) (goal : Option (List Axiom)) where
  prior : Direct.Evidence
  extra : Option (Additional xs goal)

variable {xs : List Axiom} {goal : Option (List Axiom)}

def Report.answer (r : Report xs goal) : Option Bool :=
  r.prior.answer <|> r.extra.map (·.answer)

def Report.description (r : Report xs goal) : String :=
  if r.prior.answer.isSome then r.prior.description
  else (r.extra.map (·.description)).getD r.prior.description

def Report.objects (r : Report xs goal) : Option Nat :=
  if r.prior.answer.isSome then none else r.extra.bind (·.objects)

def Report.response (r : Report xs goal) : Option Conformance.Failure → Answer
  | some _ => .error
  | none => (r.answer.map Answer.definite).getD .unknown

theorem Report.retains (r : Report xs goal) {b : Bool} (h : r.prior.answer = some b) :
    r.answer = some b ∧ r.description = r.prior.description ∧ r.objects = none := by
  simp [answer,description,objects,h]

private theorem Report.of_answer (r : Report xs goal) {P : Bool → Prop}
    (base : ∀ {b}, r.prior.answer = some b → P b)
    (more : ∀ e ∈ r.extra, P e.answer)
    {b : Bool} (ans : r.answer = some b) : P b := by
  cases h : r.prior.answer with
  | some a =>
    rw [(r.retains h).1] at ans
    cases ans
    exact base h
  | none =>
    cases he : r.extra with
    | none => simp [answer,h,he] at ans
    | some e =>
      have eq : e.answer = b := by simpa [answer,h,he] using ans
      exact eq ▸ more e he

private theorem Report.permitted (r : Report xs goal) (failure : Option Conformance.Failure)
    {P : Prop} (definite : ∀ {b}, r.answer = some b → (b = true ↔ P)) :
    (r.response failure).permitted P failure := by
  cases failure with
  | some f => exact (error_required _ _ _).mpr rfl
  | none =>
    cases h : r.answer with
    | some b =>
      rw [response,h]
      exact (sound_definite P b).mpr (definite h)
    | none =>
      rw [response,h]
      exact ⟨(unknown_iff _ _).mpr rfl, by simp⟩

/-- An unprocessed import list is never treated as a complete closure. -/
def check (limits : Finite.Limits) (p : Ontology) (q : Option Ontology) :
    Report p.axioms (q.map (·.axioms)) :=
  let prior := match q with
    | none => Direct.consistency p
    | some d => Direct.entailment p d
  let extra :=
    if prior.answer.isNone && p.imports.isEmpty && q.all (·.imports.isEmpty)
    then Additional.solve limits p.axioms (q.map (·.axioms))
    else none
  ⟨prior,extra⟩

variable {V : Type} {D : DS.DatatypeMap V}

private theorem imports_of_extra {limits : Finite.Limits} {p : Ontology} {q : Option Ontology}
    {e} (mem : e ∈ (check limits p q).extra) :
    p.imports = [] ∧ ∀ d ∈ q, d.imports = [] := by
  cases q <;> simp only [check] at mem <;> split at mem
  · rename_i h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨h.1.2, by simp⟩
  · contradiction
  · rename_i h
    simp only [Bool.and_eq_true, Option.all, List.isEmpty_iff] at h
    exact ⟨h.1.2, by simpa using h.2⟩
  · contradiction

/-- A definite answer about written axioms also certifies that no
imports were ignored. This applies to standalone readings and to a
logical projection produced by the family resolver. -/
theorem consistency_written (v : DS.Vocabulary D) {limits : Finite.Limits}
    {p : Ontology} (scope : StructuralCheck.InScope v p)
    (laws : (Direct.consistency p).requires D)
    (extra : ∀ e ∈ (check limits p none).extra, e.requires D)
    {b : Bool} (ans : (check limits p none).answer = some b) :
    p.imports = [] ∧ (b = true ↔ DS.Satisfiable v p.written.axioms) := by
  refine Report.of_answer _ (P := fun b => p.imports = [] ∧
    (b = true ↔ DS.Satisfiable v p.written.axioms)) ?_ ?_ ans
  · exact fun h => DirectCheck.consistency_structure_sound v scope laws h
  · intro e mem
    refine ⟨(imports_of_extra mem).1, ?_⟩
    cases e with
    | general e => exact Verification.consistency_sound v e
    | xml h => exact iff_of_false Bool.false_ne_true (XmlLiteralCheck.sound v scope (extra _ mem) h)

theorem entailment_written (v : DS.Vocabulary D) {limits : Finite.Limits}
    {p q : Ontology} (sp : StructuralCheck.InScope v p) (sq : StructuralCheck.InScope v q)
    (laws : (Direct.entailment p q).requires D)
    {b : Bool} (ans : (check limits p (some q)).answer = some b) :
    p.imports = [] ∧ q.imports = [] ∧
      (b = true ↔ DS.Entails v p.written.axioms q.written.axioms) := by
  refine Report.of_answer _ (P := fun b => p.imports = [] ∧ q.imports = [] ∧
    (b = true ↔ DS.Entails v p.written.axioms q.written.axioms)) ?_ ?_ ans
  · exact fun h => Direct.entailment_sound v sp laws h
  · intro e mem
    obtain ⟨hp,hq⟩ := imports_of_extra mem
    refine ⟨hp, hq q rfl, ?_⟩
    cases e with
    | general e => exact Verification.entailment_sound v e sq

variable {standard : DS.DatatypeMap V}
  (C : DS.Context standard) (limits : Finite.Limits)
  {r s : Retrieval} {start other : WfIri}

theorem consistency (p : Resolve.Result r start) (scope : StructuralCheck.InScope C.vocab p.logical)
    (laws : (Direct.consistency p.logical).requires C.map)
    (extra : ∀ e ∈ (check limits p.logical none).extra, e.requires C.map)
    (failure : Option Conformance.Failure) :
    ((check limits p.logical none).response failure).permitted
      (C.Consistent (p.theory C scope)) failure := by
  apply Report.permitted
  intro b h
  change b = true ↔ DS.Satisfiable C.vocab (p.family.axiomSet p.root)
  rw [← p.logical_eq]
  exact (consistency_written C.vocab scope laws extra h).2

theorem entailment (p : Resolve.Result r start) (q : Resolve.Result s other)
    (sp : StructuralCheck.InScope C.vocab p.logical) (sq : StructuralCheck.InScope C.vocab q.logical)
    (laws : (Direct.entailment p.logical q.logical).requires C.map) (failure : Option Conformance.Failure) :
    ((check limits p.logical (some q.logical)).response failure).permitted
      (C.Consequence (p.theory C sp) (q.theory C sq)) failure := by
  apply Report.permitted
  intro b h
  change b = true ↔ DS.Entails C.vocab (p.family.axiomSet p.root) (q.family.axiomSet q.root)
  rw [← p.logical_eq, ← q.logical_eq]
  exact (entailment_written C.vocab sp sq laws h).2.2

#print axioms consistency_written
#print axioms entailment_written
#print axioms Report.retains
#print axioms consistency
#print axioms entailment
end L4Factoidal.OWL.Mapping.Resolve.Verified
