/-
OWL 2 Direct Semantics §§2.3–2.5. Conditional conclusions for the
complete logical readings of WebOnt-miscellaneous-202, 203 and 204.

The input is an import-free structural document. Both the set of
axioms and the sharing of one anonymous subject are checked. XML
canonicality, self-contained content and namespace safety remain
explicit hypotheses on the lexical forms returned by the reader.
-/
import L4Factoidal.OWL.DirectXmlFunctional
import L4Factoidal.OWL.JointLiteralScopeTests
import L4Factoidal.OWL.EmptyWitness
import L4Factoidal.OWL.Structure

namespace L4Factoidal.OWL.JointXmlReadingTests
open L4Factoidal.RDF Struct DS RdfBased.JointDatatypes
open JointLiteralScope.Tests (diagram first203 second203 first204 second204 fp203 fp204)

def fp202 : WfIri :=
  ⟨"http://www.w3.org/2002/03owlt/miscellaneous/consistent202#fp",rfl⟩

open DS.XmlLiteral (xml)

/-! ## Exact logical input, independent of order and multiplicity -/

private inductive Key where
  | decl (p : WfIri)
  | func (p : WfIri)
  | member (c : WfIri) (b : String)
  | data (p : WfIri) (b : String) (l : WfLiteral)
  deriving DecidableEq

private def expand : Key → Axiom
  | .decl p => .declaration [] .dataProperty p
  | .func p => .functionalDataProperty [] p
  | .member c b => .classAssertion [] (.cls c) (.anon b)
  | .data p b l => .dataPropertyAssertion [] p (.anon b) l

private def key : Axiom → Option Key
  | .declaration [] .dataProperty p => some (.decl p)
  | .functionalDataProperty [] p => some (.func p)
  | .classAssertion [] (.cls c) (.anon b) => some (.member c b)
  | .dataPropertyAssertion [] p (.anon b) l => some (.data p b l)
  | _ => none

private theorem key_iff (a : Axiom) (k : Key) : key a = some k ↔ a = expand k := by
  constructor
  · unfold key
    split <;> intro h <;> cases h <;> rfl
  · rintro rfl
    cases k <;> rfl

private def keys (f : WfIri) (b : String) (forms : List String) : List Key :=
  .decl f :: .func f :: .member thing b :: forms.map fun s => .data f b (xml s)

def input (f : WfIri) (b : String) (forms : List String) : Struct.Ontology :=
  { axioms := (keys f b forms).map expand }

private def same (xs : List Axiom) (ks : List Key) : Bool :=
  (xs.all fun a => ks.any fun k => decide (key a = some k)) &&
  (ks.all fun k => xs.any fun a => decide (key a = some k))

private theorem same_iff (xs : List Axiom) (ks : List Key) :
    same xs ks = true ↔ ∀ a, a ∈ xs ↔ a ∈ ks.map expand := by
  simp only [same,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq,key_iff]
  constructor
  · rintro ⟨f,g⟩ a
    constructor
    · intro ha
      obtain ⟨k,hk,eq⟩ := f a ha
      exact List.mem_map.mpr ⟨k,hk,eq.symm⟩
    · intro ha
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,hx,rfl⟩ := g k hk
      exact hx
  · intro h
    constructor
    · intro a ha
      obtain ⟨k,hk,eq⟩ := List.mem_map.mp ((h a).mp ha)
      exact ⟨k,hk,eq.symm⟩
    · intro k hk
      exact ⟨_,(h _).mpr (List.mem_map.mpr ⟨k,hk,rfl⟩),rfl⟩

/-- Check the logical input only. IRI, version and ontology annotations
contribute no logical axioms. Imported axioms must not be overlooked. -/
def check (f : WfIri) (forms : List String) (p : Struct.Ontology) : Bool :=
  p.imports.isEmpty && p.axioms.any fun a =>
    match key a with
    | some (.member _ b) => same p.axioms (keys f b forms)
    | _ => false

theorem check_iff (f : WfIri) (forms : List String) (p : Struct.Ontology) :
    check f forms p = true ↔ p.imports = [] ∧
      ∃ b, p.written.axioms = (input f b forms).written.axioms := by
  simp only [check,Bool.and_eq_true,List.isEmpty_iff,List.any_eq_true]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨a,_,hit⟩
    split at hit
    · rename_i _ b _
      exact ⟨b,funext fun x => propext ((same_iff _ _).mp hit x)⟩
    · contradiction
  · rintro ⟨b,eq⟩
    have h : ∀ a, a ∈ p.axioms ↔ a ∈ (keys f b forms).map expand :=
      fun a => iff_of_eq (congrFun eq a)
    refine ⟨expand (.member thing b),(h _).mpr ?_,(same_iff _ _).mpr h⟩
    exact List.mem_map.mpr ⟨.member thing b,by simp [keys],rfl⟩

def check202 := check fp202 [diagram]
def check203 := check fp203 [first203,second203]
def check204 := check fp204 [first204,second204]

theorem check_input (f : WfIri) (b : String) (ss : List String) :
    check f ss (input f b ss) = true :=
  (check_iff _ _ _).mpr ⟨rfl,b,rfl⟩

#guard check202 (input fp202 "a" [diagram,diagram])
#guard check203 (input fp203 "b" [second203,first203,second203])
#guard check204 (input fp204 "c" [second204,first204])
#guard !check202 (input fp203 "a" [diagram])
#guard !check203 (input fp203 "b" [first203,first203])
#guard !check204 (input fp204 "c" [first204,second204,diagram])
#guard !check202 { (input fp202 "a" [diagram]) with imports := [fp203] }
#guard !check202 { axioms := [.classAssertion [] (.cls thing) (.anon "a"),
  .dataPropertyAssertion [] fp202 (.anon "b") (xml diagram),
  .declaration [] .dataProperty fp202,.functionalDataProperty [] fp202] }
#guard !check202 { axioms := [.classAssertion [] (.cls thing) (.anon "a"),
  .dataPropertyAssertion [] fp202 (.anon "a") (Literal.string diagram),
  .declaration [] .dataProperty fp202,.functionalDataProperty [] fp202] }

/-! ## A general consistency criterion -/

private theorem axiom_iff (f : WfIri) (b : String) (ss : List String) (a : Axiom) :
    (input f b ss).written.axioms a ↔
      a = .declaration [] .dataProperty f ∨ a = .functionalDataProperty [] f ∨
      a = .classAssertion [] (.cls thing) (.anon b) ∨
      ∃ s ∈ ss, a = .dataPropertyAssertion [] f (.anon b) (xml s) := by
  simp only [input,Struct.Ontology.written,keys,List.map_cons,List.map_map,List.mem_cons,
    List.mem_map,Function.comp_apply,expand]
  simp only [eq_comm]

private theorem criterion {A : Type} {D : DatatypeMap A} (v : Vocabulary D)
    (inj : XmlLiteral.Injective D) {f : WfIri} (ht : f ≠ topData) (hb : f ≠ bottomData)
    (b : String) {ss : List String} (scope : ∀ s ∈ ss, v.literals (xml s)) :
    Satisfiable v (input f b ss).written.axioms ↔ ∀ x ∈ ss, ∀ y ∈ ss, x = y := by
  have eq : (input f b ss).written.axioms = XmlLiteral.functional f (.anon b) (· ∈ ss) :=
    funext fun a => propext (axiom_iff f b ss a)
  rw [eq]
  exact XmlLiteral.functional_iff (EmptyWitness.interpretation v) inj ht hb _ scope

variable (o : Options)

private noncomputable abbrev vocab := DL.allNames (direct o)

theorem classify {f : WfIri} (ht : f ≠ topData) (hb : f ≠ bottomData)
    {ss : List String} (accepted : ∀ s ∈ ss, o.xml.lexical s)
    {p : Struct.Ontology} (h : check f ss p = true) :
    (∀ a ∈ p.axioms, Scope.axiom (vocab o) a) ∧
    (Satisfiable (vocab o) p.written.axioms ↔ ∀ x ∈ ss, ∀ y ∈ ss, x = y) := by
  obtain ⟨_,b,eq⟩ := (check_iff _ _ _).mp h
  have laws : XmlLiteral.Laws o.xml (fun x => ∃ a, x = Sum.inl a) (direct o) := by
    unfold direct RdfBased.Assembly.Input.joint
    apply XmlLiteral.laws
  have scope (s : String) (hs : s ∈ ss) : (vocab o).literals (xml s) :=
    (laws.domain s).mpr (accepted s hs)
  change (∀ a, p.written.axioms a → Scope.axiom (vocab o) a) ∧ _
  rw [eq]
  refine ⟨?_,criterion _ laws.injective ht hb b scope⟩
  intro a ha
  rcases (axiom_iff _ _ _ a).mp ha with rfl | rfl | rfl | ⟨s,hs,rfl⟩
  · exact True.intro
  · exact True.intro
  · rw [Scope.axiom,Scope.expr]
    exact ⟨True.intro,True.intro⟩
  · exact ⟨True.intro,True.intro,scope s hs⟩

theorem case202 (ok : o.xml.lexical diagram) {p : Struct.Ontology} (h : check202 p = true) :
    (∀ a ∈ p.axioms, Scope.axiom (vocab o) a) ∧ Satisfiable (vocab o) p.written.axioms := by
  have all : ∀ t ∈ [diagram], o.xml.lexical t := by simp [ok]
  have out := classify o (f := fp202) (by decide) (by decide) all h
  exact ⟨out.1,out.2.mpr (by simp)⟩

theorem case203 (left : o.xml.lexical first203) (right : o.xml.lexical second203)
    {p : Struct.Ontology} (h : check203 p = true) :
    (∀ a ∈ p.axioms, Scope.axiom (vocab o) a) ∧ ¬ Satisfiable (vocab o) p.written.axioms := by
  have all : ∀ t ∈ [first203,second203], o.xml.lexical t := by simp [left,right]
  have out := classify o (f := fp203) (by decide) (by decide) all h
  exact ⟨out.1,fun sat => (by decide +kernel : first203 ≠ second203)
    (out.2.mp sat first203 (by simp) second203 (by simp))⟩

theorem case204 (left : o.xml.lexical first204) (right : o.xml.lexical second204)
    {p : Struct.Ontology} (h : check204 p = true) :
    (∀ a ∈ p.axioms, Scope.axiom (vocab o) a) ∧ ¬ Satisfiable (vocab o) p.written.axioms := by
  have all : ∀ t ∈ [first204,second204], o.xml.lexical t := by simp [left,right]
  have out := classify o (f := fp204) (by decide) (by decide) all h
  exact ⟨out.1,fun sat => (by decide +kernel : first204 ≠ second204)
    (out.2.mp sat first204 (by simp) second204 (by simp))⟩

#print axioms check_iff
#print axioms check_input
#print axioms classify
#print axioms case202
#print axioms case203
#print axioms case204
end L4Factoidal.OWL.JointXmlReadingTests
