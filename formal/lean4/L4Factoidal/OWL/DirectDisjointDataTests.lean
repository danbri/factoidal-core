/-
New-Feature-DisjointDataProperties-002 in third_party/testing/owl/all.rdf.
The two axiom closures transcribe the Functional-Style Syntax, including
all three declarations. A bare string expands to rdf:PlainLiteral with
a trailing @ under Structural Specification §5.7.

https://www.w3.org/TR/2009/REC-owl2-direct-semantics-20091027/
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Literals

The Direct Semantics results concern the displayed structural inputs.
Agreement of the map with the edition is a premise of their W3C reading.
No parser, RDF mapping, profile or DL classification is assessed here.
-/
import L4Factoidal.OWL.DirectDisjointData
import L4Factoidal.OWL.StringSemantics

namespace L4Factoidal.OWL.DS.DisjointDataProperties002
open L4Factoidal.RDF Struct

def name : WfIri := ⟨"http://example.org/hasName",rfl⟩
def address : WfIri := ⟨"http://example.org/hasAddress",rfl⟩
def zip : WfIri := ⟨"http://example.org/hasZip",rfl⟩
def peter : WfIri := ⟨"http://example.org/Peter",rfl⟩
def griffin : WfIri := ⟨"http://example.org/Peter_Griffin",rfl⟩
def petre : WfIri := ⟨"http://example.org/Petre",rfl⟩

def properties := [name,address,zip]
def people : List Individual := [.named peter,.named griffin,.named petre]
def text := Strings.plain "Peter Griffin"

/-- Both the original premise and the control assert these six axioms. -/
def common : Ontology := fun a =>
  a = .declaration [] .dataProperty name ∨
  a = .declaration [] .dataProperty address ∨
  a = .declaration [] .dataProperty zip ∨
  a = .dataPropertyAssertion [] name (.named peter) text ∨
  a = .dataPropertyAssertion [] address (.named griffin) text ∨
  a = .dataPropertyAssertion [] zip (.named petre) text

def premise : Ontology := fun a =>
  common a ∨ a = .disjointDataProperties [] properties

def conclusion : Ontology := (· = .differentIndividuals [] people)

def adjacent : Ontology := fun a =>
  common a ∨ a = .disjointDataProperties [] [name,address] ∨
    a = .disjointDataProperties [] [address,zip]

variable {V : Type} {D : DatatypeMap V}

def vocabulary (D : DatatypeMap V) : Vocabulary D :=
  { Vocabulary.minimal D with
    data p := p ∈ properties ∨ (Vocabulary.minimal D).data p
    individuals i := i ∈ people
    hasTopData := .inr (Vocabulary.minimal D).hasTopData
    hasBottomData := .inr (Vocabulary.minimal D).hasBottomData }

theorem denotation (laws : Strings.Laws D) :
    D.value text = some (laws.encode (.text "Peter Griffin")) :=
  laws.value_plain (s := "Peter Griffin") (by decide +kernel)

theorem in_scope (laws : Strings.Laws D) :
    (∀ a, premise a → Scope.axiom (vocabulary D) a) ∧
    (∀ a, conclusion a → Scope.axiom (vocabulary D) a) ∧
    (∀ a, adjacent a → Scope.axiom (vocabulary D) a) := by
  have lit : ∃ w, D.value text = some w := ⟨_,denotation laws⟩
  have shared : ∀ a, common a → Scope.axiom (vocabulary D) a := by
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [Scope.axiom,vocabulary,properties,people,Vocabulary.literals,lit]
  refine ⟨?_,?_,?_⟩
  · rintro a (h | rfl)
    · exact shared a h
    · exact fun _ hp => .inl hp
  · rintro _ rfl
    exact fun _ hi => hi
  · rintro a (h | rfl | rfl)
    · exact shared a h
    all_goals simp [Scope.axiom,vocabulary,properties]

/-- Select one assertion for each of the three source expressions. -/
private def via : Individual → WfIri
  | .named i => if i = peter then name else if i = griffin then address else zip
  | .anon _ => zip

variable (v : Vocabulary D)

/-- The group forces all three pairs to differ, including the first
and last. The value used by the proof is the decoded string. -/
theorem consequence (laws : Strings.Laws D) :
    Entails v premise conclusion ∧ FirstEdition.Entails v premise conclusion := by
  refine group_data_different v (P := premise) (ps := properties) (ann := [])
    (ys := people) (w := laws.encode (.text "Peter Griffin")) via (.inr rfl) ?_ ?_ ?_
  · intro y hy
    simp only [people,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl <;> decide +kernel
  · intro y hy z hz ne
    simp only [people,List.mem_cons,List.not_mem_nil,or_false] at hy hz
    rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
      first | exact (ne rfl).elim | decide +kernel
  · intro y hy
    refine ⟨[],text,.inl ?_,denotation laws⟩
    simp only [people,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inr (.inr (.inr (.inr (.inl rfl))))
    · exact .inr (.inr (.inr (.inr (.inr rfl))))

/-- Use property IRIs as labels for objects in a particular model.
Only the control identifies the sources of hasZip and hasName. -/
private def owner (merge : Bool) (p : WfIri) : WfIri :=
  if merge = true ∧ p = zip then name else p

private def exampleModel (merge : Bool) : Interpretation v WfIri (Option V) where
  objNonempty := ⟨name⟩
  defaultData := none
  embed := some
  injective _ _ := Option.some.inj
  cls c _ := c = thing
  obj p _ _ := p = topObject
  dp p x _ := p = topData ∨ p ≠ bottomData ∧ x = owner merge p
  named i := owner merge (via (.named i))
  anonymous _ := name
  datatype t y := t = rdfsLiteral ∨ ∃ a, D.space t a ∧ some a = y
  isNamed _ := True
  thing _ := rfl
  nothing _ := by decide +kernel
  topObject _ _ := rfl
  bottomObject _ _ := by decide +kernel
  topData _ _ := .inl rfl
  bottomData _ _ h := h.elim (by decide +kernel) (fun e => e.1 rfl)
  literalTop _ := .inl rfl
  agrees _ ht _ := or_iff_right (fun eq => D.excludesLiteral (eq ▸ ht))
  named_mem _ _ := trivial

private theorem shared (merge : Bool) : (exampleModel v merge).Satisfies common := by
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
  · trivial
  · trivial
  · trivial
  all_goals exact .inr ⟨by decide +kernel,rfl⟩

private theorem separated (merge : Bool) (ps : List WfIri)
    (ordinary : ∀ p ∈ ps, p ≠ topData)
    (apart : ∀ p ∈ ps, ∀ q ∈ ps, p ≠ q → owner merge p ≠ owner merge q) :
    (exampleModel v merge).holds (.disjointDataProperties [] ps) := by
  intro p hp q hq ne x w both
  have left := (both.1.resolve_left (ordinary p hp)).2
  have right := (both.2.resolve_left (ordinary q hq)).2
  exact apart p hp q hq ne (left.symm.trans right)

private theorem keyFree :
    FirstEdition.KeyFree premise ∧ FirstEdition.KeyFree adjacent ∧ FirstEdition.KeyFree conclusion := by
  simp [FirstEdition.KeyFree,premise,common,adjacent,conclusion]

/-- For each map the object labels and their property extensions realise
all the structural assertions. Scope of the literal is given above. -/
theorem consistent : Satisfiable v premise ∧ FirstEdition.Satisfiable v premise := by
  have ok : (exampleModel v false).Satisfies premise := by
    rintro a (h | rfl)
    · exact shared v false a h
    · exact separated v false properties (by decide +kernel) (by decide +kernel)
  exact ⟨⟨_,_,_,Interpretation.satisfies_model _ ok⟩,
    ⟨_,_,_,(FirstEdition.keyFree_model _ keyFree.1).mpr (Interpretation.satisfies_model _ ok)⟩⟩

/-- With just the two adjacent pairs, Peter and Petre may coincide. -/
theorem adjacent_insufficient :
    ¬ Entails v adjacent conclusion ∧ ¬ FirstEdition.Entails v adjacent conclusion := by
  suffices no : ¬ Entails v adjacent conclusion from
    ⟨no,fun h => no ((FirstEdition.keyFree_entails keyFree.2.1 keyFree.2.2).mp h)⟩
  have ok : (exampleModel v true).Satisfies adjacent := by
    rintro a (h | rfl | rfl)
    · exact shared v true a h
    · exact separated v true [name,address] (by decide +kernel) (by decide +kernel)
    · exact separated v true [address,zip] (by decide +kernel) (by decide +kernel)
  intro ent
  obtain ⟨σ,sat⟩ := ent _ _ _ (Interpretation.satisfies_model _ ok)
  have bad := sat _ rfl
  have ne : Individual.named peter ≠ Individual.named petre :=
    fun eq => (by decide +kernel : peter ≠ petre) (Individual.named.inj eq)
  exact bad (.named peter) (by simp [people]) (.named petre) (by simp [people]) ne rfl

#print axioms denotation
#print axioms in_scope
#print axioms consequence
#print axioms consistent
#print axioms adjacent_insufficient
end L4Factoidal.OWL.DS.DisjointDataProperties002
