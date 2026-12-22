/-
OWL Test Cases (10 February 2004), normative §4.
https://www.w3.org/TR/2004/REC-owl-test-20040210/#conformance
OWL Semantics and Abstract Syntax, §§4.2 and 5.3.
https://www.w3.org/TR/2004/REC-owl-semantics-20040210/mapping.html#OWL_DL_RDF_graphs
https://www.w3.org/TR/2004/REC-owl-semantics-20040210/rdfs.html#RDF_graph_imports_closure

The syntax, Web snapshot, datatype map and interpretation relations are
parameters. This keeps the 2004 RDF and abstract-syntax carriers open.
In particular no OWL 2 reverse mapping or profile test is used here.
-/
import L4Factoidal.OWL.ConformanceSpec

namespace L4Factoidal.OWL.Conformance.OWL2004

variable {Doc Graph Abstract Map Direct Full : Type}

/-- RDF processing at a fixed time. The graph retrieved at a URI, if
any, has already undergone RDF/XML processing. Network reporting
belongs to the checker. Graph identities respect blank-node scope. -/
structure Web (Graph : Type) where
  imports : Graph → String → Prop
  retrieve : String → Option Graph

namespace Web
variable (w : Web Graph) (g : Graph)

/-- Import closure is a collection of graphs. -/
def Closed (K : Graph → Prop) : Prop :=
  ∀ x, K x → ∀ u, w.imports x u → ∀ y, w.retrieve u = some y → K y

inductive Closure (w : Web Graph) (root : Graph) : Graph → Prop where
  | here : Closure w root root
  | step {x u y} : Closure w root x → w.imports x u → w.retrieve u = some y → Closure w root y

theorem closed : w.Closed (w.Closure g) := fun _ p _ h _ e => .step p h e

theorem least {K : Graph → Prop} (hk : w.Closed K) (root : K g) {y : Graph}
    (p : w.Closure g y) : K y := by
  induction p with
  | here => exact root
  | step _ h e ih => exact hk _ ih _ h _ e

end Web

/-- Abstract ranges over the collections of ontologies, axioms and
facts in §4.2 of Semantics and Abstract Syntax. 'form' relates the
closure to a transformation result with the stated relaxation for
non-negative integer cardinalities. A semantic correspondence may be
given separately from the syntactic transformation. -/
structure Syntax (Doc Graph Abstract : Type) where
  web : Web Graph
  rdfXml : Doc → Option Graph
  form : (Graph → Prop) → Abstract → Prop
  separated : Abstract → Prop
  dl : Abstract → Prop
  liteRestrictions : Abstract → Prop
  corresponds : Doc → Abstract → Prop

namespace Syntax
variable (s : Syntax Doc Graph Abstract) (d : Doc)

def IsFull : Prop := ∃ g, s.rdfXml d = some g

def Reading (o : Abstract) : Prop :=
  s.dl o ∧ s.separated o ∧ ∃ g, s.rdfXml d = some g ∧ s.form (s.web.Closure g) o

def IsDL : Prop := ∃ o, s.Reading d o
def IsLite : Prop := ∃ o, s.Reading d o ∧ s.liteRestrictions o

theorem lite_dl (h : s.IsLite d) : s.IsDL d := by
  obtain ⟨o,ok,_⟩ := h
  exact ⟨o,ok⟩

theorem dl_full (h : s.IsDL d) : s.IsFull d := by
  obtain ⟨_,_,_,g,read,_⟩ := h
  exact ⟨g,read⟩

/-- §4.1.1. The 2004 document classes overlap. -/
def inLanguage : Language → Prop
  | .lite => s.IsLite d
  | .dl => s.IsDL d
  | .full => s.IsFull d
  | .el | .ql | .rl => False

theorem edition {l : Language} (h : s.inLanguage d l) :
    Edition.owl2004.hasLanguage l := by
  cases l <;> simp_all [inLanguage,Edition.hasLanguage]

inductive Verdict where
  | lite | dl | full | other
  deriving DecidableEq, Repr

/-- §4.2.1. Exactly one word, using the most restrictive language. -/
def Correct : Verdict → Prop
  | .lite => s.IsLite d
  | .dl => s.IsDL d ∧ ¬ s.IsLite d
  | .full => s.IsFull d ∧ ¬ s.IsDL d
  | .other => ¬ s.IsFull d

theorem unique : ∃ v, s.Correct d v ∧ ∀ u, s.Correct d u → u = v := by
  by_cases l : s.IsLite d
  · have dl := s.lite_dl d l
    have f := s.dl_full d dl
    exact ⟨.lite,l,by intro u; cases u <;> simp [Correct,dl,l,f]⟩
  by_cases dl : s.IsDL d
  · have f := s.dl_full d dl
    exact ⟨.dl,⟨dl,l⟩,by intro u; cases u <;> simp [Correct,dl,l,f]⟩
  by_cases f : s.IsFull d
  · exact ⟨.full,⟨f,dl⟩,by intro u; cases u <;> simp [Correct,dl,l,f]⟩
  · exact ⟨.other,f,by intro u; cases u <;> simp [Correct,dl,l,f]⟩

def SyntaxChecker (result : Doc → Verdict) : Prop := ∀ x, s.Correct x (result x)

/-- The two SHOULD clauses. The namespace exception uses the
2004 RDF Schema for OWL, independently of any implementation list. -/
def Warnings (uses : Graph → String → Prop) (inSchema : String → Prop)
    (network warnURI warnNetwork : Doc → Prop) : Prop :=
  (∀ g, s.rdfXml d = some g → ∀ u, uses g u →
    u.startsWith "http://www.w3.org/2002/07/owl#" → ¬ inSchema u → warnURI d) ∧
  (network d → warnNetwork d)

end Syntax

/-- I and J range over candidate interpretations. Admissibility is
relative to the datatype map and includes the vocabulary conditions. -/
structure Semantics (Graph Abstract Map Direct Full : Type) where
  direct : Map → Direct → Prop
  satisfies : Direct → Abstract → Prop
  full : Map → Full → Prop
  satisfiesGraph : Full → Graph → Prop
  supports : Map → String → Prop

inductive Theory where
  | direct | rdfCompatible
  deriving DecidableEq, Repr

variable (s : Syntax Doc Graph Abstract) (m : Semantics Graph Abstract Map Direct Full)
  (T : Map) (d : Doc)

/-- §4.1.2. This predicate is queried on a document in the relevant
input class. The two notions need not agree on the same DL document. -/
def Consistent : Theory → Prop
  | .direct => ∃ i o, m.direct T i ∧ s.corresponds d o ∧ s.separated o ∧ m.satisfies i o
  | .rdfCompatible => ∃ j g K, m.full T j ∧ s.rdfXml d = some g ∧
      s.web.Closed K ∧ K g ∧ ∀ x, K x → m.satisfiesGraph j x

theorem full_iff :
    Consistent s m T d .rdfCompatible ↔ ∃ j g, m.full T j ∧ s.rdfXml d = some g ∧
      ∀ x, s.web.Closure g x → m.satisfiesGraph j x := by
  constructor
  · rintro ⟨j,g,_,ok,read,closed,root,sat⟩
    exact ⟨j,g,ok,read,fun x p => sat x (s.web.least g closed root p)⟩
  · rintro ⟨j,g,ok,read,sat⟩
    exact ⟨j,g,_,ok,read,s.web.closed g,.here,sat⟩

/-- The four consistency checker classes named in §4.2.2. -/
inductive Level where
  | lite | dl | full | completeLite
  deriving DecidableEq, Repr

def Level.language : Level → Language
  | .lite | .completeLite => .lite
  | .dl => .dl
  | .full => .full

def Level.theory : Level → Theory
  | .lite | .completeLite | .dl => .direct
  | .full => .rdfCompatible

inductive Response where
  | consistent | inconsistent | unknown
  deriving DecidableEq, Repr

def Response.Sound (P : Prop) : Response → Prop
  | .consistent => P
  | .inconsistent => ¬ P
  | .unknown => True

structure Run where
  cpu : Nat
  memory : Nat
  networkError : Prop

/-- A checker interface is a mathematical parameter. It may expose
the required information in documentation. Unsupported datatype
warnings are optional and place no restriction on the result. -/
structure Checker (Doc : Type) where
  accepts : Doc → Prop
  advertised : String → Prop
  theory : Theory
  result : Doc → Run → Response

variable (c : Checker Doc) (l : Level)

/-- Sufficient finite resources are allowed to depend on the document.
A response below that threshold still has to be sound. -/
def Terminates (c : Checker Doc) (d : Doc) : Prop :=
  ∃ cpu mem, ∀ r, cpu ≤ r.cpu → mem ≤ r.memory → ¬ r.networkError → c.result d r ≠ .unknown

def Required (l : Level) (u : String) : Prop :=
  u = "http://www.w3.org/2001/XMLSchema#integer" ∨
  u = "http://www.w3.org/2001/XMLSchema#string" ∨
  (l = .full ∧ u = "http://www.w3.org/1999/02/22-rdf-syntax-ns#XMLLiteral")

structure Conforms (s : Syntax Doc Graph Abstract) (m : Semantics Graph Abstract Map Direct Full)
    (T : Map) (c : Checker Doc) (l : Level) : Prop where
  declared : c.theory = l.theory
  support : ∀ u, Required l u → m.supports T u
  reports : ∀ u, c.advertised u ↔ m.supports T u
  accepts : ∀ x, s.inLanguage x l.language → c.accepts x
  sound : ∀ x, s.inLanguage x l.language → ∀ r,
    Response.Sound (Consistent s m T x l.theory) (c.result x r)
  complete : l = .completeLite → ∀ x, s.IsLite x → Terminates c x

/-- Keep recommendations independent of mandatory conformance. -/
def Recommendations (warn : Doc → Run → Prop) : Prop :=
  ∀ x, s.inLanguage x l.language → ∀ r,
    (r.networkError → warn x r) ∧ c.result x r ≠ .unknown

theorem dl_is_lite (h : Conforms s m T c .dl) : Conforms s m T c .lite where
  declared := h.declared
  support := by
    rintro u (x | x | ⟨e,_⟩)
    · exact h.support u (.inl x)
    · exact h.support u (.inr (.inl x))
    · cases e
  reports := h.reports
  accepts x ok := h.accepts x (s.lite_dl x ok)
  sound x ok := h.sound x (s.lite_dl x ok)
  complete e := nomatch e

theorem complete_correct (h : Conforms s m T c .completeLite) (ok : s.IsLite d) :
    ∃ cpu mem, ∀ r : Run, cpu ≤ r.cpu → mem ≤ r.memory → ¬ r.networkError →
      (c.result d r = .consistent ↔ Consistent s m T d .direct) ∧
      (c.result d r = .inconsistent ↔ ¬ Consistent s m T d .direct) := by
  obtain ⟨cpu,mem,enough⟩ := h.complete rfl d ok
  refine ⟨cpu,mem,?_⟩
  intro r a b clear
  have good := h.sound d ok r
  have sure := enough r a b clear
  cases eq : c.result d r <;> simp [eq,Response.Sound,Level.theory] at good sure ⊢ <;> simp [good]

#print axioms Syntax.unique
#print axioms full_iff
#print axioms dl_is_lite
#print axioms complete_correct

end L4Factoidal.OWL.Conformance.OWL2004
