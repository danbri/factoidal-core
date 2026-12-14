/-
Compose the standalone RDF mapping clients with two sound,
incomplete OWL 2 Direct Semantics clients. General evidence takes
precedence. Only a datatype-dependent answer adds map requirements.

A successful read witnesses Maps for the supplied graph. The reasoning
claim concerns the written axioms of that witness, at a fixed vocabulary.
These theorems neither decide DL eligibility nor assert uniqueness of
all parses. Absence of evidence has no semantic polarity.
-/
import L4Factoidal.OWL.MappingChecked
import L4Factoidal.OWL.MappingFamilySemantics
import L4Factoidal.OWL.StructuralCheck
import L4Factoidal.OWL.DatatypeCheck

namespace L4Factoidal.OWL.Mapping.DirectCheck
open L4Factoidal.RDF Struct Struct.Structural

/-- Apply this to `Checked.populated` when the written documents have
already been standardised apart. The resulting link gives access to
the model, DL and profile theorems without a new parsing assumption.
It does not turn the standalone decision procedures below into
reasoners over import closures. -/
theorem linked {Id : Type} {F : Index Id} {fetch : WfIri → Option GraphDen}
    {start : WfIri} {root : Id} {docs : Id → Ontology}
    (mapped : F.Populated fetch start root (fun o => (docs o).denote axiomId annotationId))
    (apart : Imports.Apart DL.uses (fun o => (docs o).written.axioms)) :
    F.Linked fetch start root (fun o => (docs o).denote axiomId annotationId)
      ⟨fun o => (docs o).written, F.resolve, apart⟩ :=
  ⟨mapped, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

#print axioms linked

inductive Evidence where
  | general (e : StructuralCheck.Evidence)
  | conditional (e : DatatypeCheck.Evidence)
  deriving DecidableEq, Repr

def Evidence.answer : Evidence → Option Bool
  | .general e => e.answer
  | .conditional e => e.answer

/-- Keep evidence labels identical to the Functional-Style Syntax probe. -/
def Evidence.description : Evidence → String
  | .general e => reprStr e
  | .conditional e => reprStr e

variable {V : Type} {D : DS.DatatypeMap V}

def Evidence.requires (D : DS.DatatypeMap V) : Evidence → Prop
  | .general _ => True
  | .conditional e => e.requires D

theorem Evidence.joint (e : Evidence) (tags : DS.Strings.Tags) :
    e.requires (DS.Time.witness tags) := by
  cases e with
  | general => exact True.intro
  | conditional c => exact c.joint tags

private def observe (e : StructuralCheck.Evidence) (more : Unit → DatatypeCheck.Evidence) :
    Evidence :=
  if e = .unknown then
    let c := more ()
    if c = .unknown then .general .unknown else .conditional c
  else .general e

def consistency (o : Ontology) : Evidence :=
  observe (StructuralCheck.consistency o) fun _ => DatatypeCheck.consistency o

def entailment (p q : Ontology) : Evidence :=
  observe (StructuralCheck.entailment p q) fun _ => DatatypeCheck.entailment p q

private theorem observe_sound {e : StructuralCheck.Evidence} {more : Unit → DatatypeCheck.Evidence}
    {b : Bool} {P : Prop} (laws : (observe e more).requires D)
    (h : (observe e more).answer = some b)
    (general : e.answer = some b → P)
    (conditional : (more ()).requires D → (more ()).answer = some b → P) : P := by
  simp only [observe] at laws h
  by_cases generalUnknown : e = .unknown
  · rw [if_pos generalUnknown] at laws h
    by_cases bothUnknown : more () = .unknown
    · rw [if_pos bothUnknown] at h
      contradiction
    · rw [if_neg bothUnknown] at laws h
      exact conditional laws h
  · rw [if_neg generalUnknown] at h
    exact general h

variable (v : DS.Vocabulary D) {b : Bool}

theorem consistency_structure_sound {o : Ontology} (scope : StructuralCheck.InScope v o)
    (laws : (consistency o).requires D) (h : (consistency o).answer = some b) :
    o.imports = [] ∧ (b = true ↔ DS.Satisfiable v o.written.axioms) :=
  observe_sound laws h (StructuralCheck.consistency_sound v scope)
    (DatatypeCheck.consistency_sound v)

theorem entailment_structure_sound {p q : Ontology} (scope : StructuralCheck.InScope v p)
    (laws : (entailment p q).requires D) (h : (entailment p q).answer = some b) :
    p.imports = [] ∧ q.imports = [] ∧
      (b = true ↔ DS.Entails v p.written.axioms q.written.axioms) :=
  observe_sound laws h (StructuralCheck.entailment_sound v scope)
    (DatatypeCheck.entailment_sound v)

variable (fetch : WfIri → Option GraphDen)

theorem consistency_sound {g : List Triple} {o : Ontology}
    (read : NamedCheck.read g = some o) (scope : StructuralCheck.InScope v o)
    (laws : (consistency o).requires D) (h : (consistency o).answer = some b) :
    Maps fetch (.ofList g) (ofDeclarations []) (o.denote axiomId annotationId) ∧
      (b = true ↔ DS.Satisfiable v o.written.axioms) :=
  ⟨NamedCheck.read_sound read fetch, (consistency_structure_sound v scope laws h).2⟩

/-- Premise scope is the hypothesis used by StructuralCheck for keys.
Eligibility of both documents under a chosen conformance regime is separate. -/
theorem entailment_sound {g k : List Triple} {p q : Ontology}
    (premise : NamedCheck.read g = some p) (goal : NamedCheck.read k = some q)
    (scope : StructuralCheck.InScope v p) (laws : (entailment p q).requires D)
    (h : (entailment p q).answer = some b) :
    Maps fetch (.ofList g) (ofDeclarations []) (p.denote axiomId annotationId) ∧
    Maps fetch (.ofList k) (ofDeclarations []) (q.denote axiomId annotationId) ∧
      (b = true ↔ DS.Entails v p.written.axioms q.written.axioms) :=
  ⟨NamedCheck.read_sound premise fetch, NamedCheck.read_sound goal fetch,
    (entailment_structure_sound v scope laws h).2.2⟩

theorem checked_consistency_sound {g : List Triple} {o : Ontology}
    (read : Checked.read g = some o) (scope : StructuralCheck.InScope v o)
    (laws : (consistency o).requires D) (h : (consistency o).answer = some b) :
    Maps fetch (.ofList g) (ofDeclarations []) (o.denote axiomId annotationId) ∧
      (b = true ↔ DS.Satisfiable v o.written.axioms) :=
  ⟨Checked.read_sound read fetch, (consistency_structure_sound v scope laws h).2⟩

/-- Premise scope is the hypothesis used by StructuralCheck for keys.
Eligibility of both documents under a chosen conformance regime is separate. -/
theorem checked_entailment_sound {g k : List Triple} {p q : Ontology}
    (premise : Checked.read g = some p) (goal : Checked.read k = some q)
    (scope : StructuralCheck.InScope v p) (laws : (entailment p q).requires D)
    (h : (entailment p q).answer = some b) :
    Maps fetch (.ofList g) (ofDeclarations []) (p.denote axiomId annotationId) ∧
    Maps fetch (.ofList k) (ofDeclarations []) (q.denote axiomId annotationId) ∧
      (b = true ↔ DS.Entails v p.written.axioms q.written.axioms) :=
  ⟨Checked.read_sound premise fetch, Checked.read_sound goal fetch,
    (entailment_structure_sound v scope laws h).2.2⟩

#print axioms checked_consistency_sound
#print axioms checked_entailment_sound
#print axioms Evidence.joint
#print axioms consistency_structure_sound
#print axioms entailment_structure_sound
#print axioms consistency_sound
#print axioms entailment_sound

end L4Factoidal.OWL.Mapping.DirectCheck
