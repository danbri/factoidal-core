/-
Finite observations of OWL 2 test metadata. Each list represents a
relation by membership. All five projections have set semantics.
-/
import L4Factoidal.OWL.TestApplicability

namespace L4Factoidal.OWL.Conformance.TestMetadata

structure Records (I : Type) where
  tests : List I
  yes : List (I × Semantics)
  no : List (I × Semantics)
  links : List (I × I)
  statuses : List (I × Status)

namespace Records
variable {I : Type} (r : Records I)

def assertions : Assertions I where
  test x := x ∈ r.tests
  positive x s := (x,s) ∈ r.yes
  negative x s := (x,s) ∈ r.no
  link x y := (x,y) ∈ r.links
  status x t := (x,t) ∈ r.statuses

def edges := r.links ++ r.links.map Prod.swap

theorem mem_edges (x y : I) :
    (x,y) ∈ r.edges ↔ r.assertions.Edge x y := by
  simp only [edges,List.mem_append,List.mem_map,assertions,Assertions.Edge]
  apply or_congr_right
  constructor
  · rintro ⟨⟨a,b⟩,h,e⟩
    cases e
    exact h
  · exact fun h => ⟨(y,x),h,rfl⟩

variable [DecidableEq I]

def marked : Bool :=
  r.tests.all fun x => [Semantics.direct,.rdfBased].all fun s =>
    decide ((x,s) ∈ r.yes ↔ (x,s) ∉ r.no)

theorem marked_iff : r.marked = true ↔ r.assertions.Marked := by
  simp only [marked,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h x t s
    exact h x t s (by cases s <;> simp)
  · exact fun h x t s _ => h x t s

def functional {B : Type} [DecidableEq B] (xs : List (I × B)) : Bool :=
  xs.all fun a => xs.all fun b => decide (a.1 = b.1 → a.2 = b.2)

theorem functional_iff {B : Type} [DecidableEq B] (xs : List (I × B)) :
    functional xs = true ↔ Functional (fun x y => (x,y) ∈ xs) := by
  simp only [functional, List.all_eq_true, decide_eq_true_eq]
  constructor
  · exact fun h x y z l k => h (x,y) l (x,z) k rfl
  · rintro h ⟨x,y⟩ l ⟨z,w⟩ k eq
    change x = z at eq
    subst z
    exact h l k

def compatible : Bool :=
  ((r.yes.all fun p => decide (p ∉ r.no)) && functional r.edges) &&
  ((r.edges.all fun e => r.no.all fun p =>
    decide (p.1 = e.1 → e.1 ∈ r.tests → (e.2,p.2) ∉ r.no)) && functional r.statuses)

theorem compatible_iff : r.compatible = true ↔ r.assertions.Compatible := by
  simp only [compatible, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, functional_iff]
  constructor
  · rintro ⟨⟨signs,f⟩,partner,status⟩
    refine ⟨fun x s => signs (x,s),
      fun x y z l k => f ((r.mem_edges x y).mpr l) ((r.mem_edges x z).mpr k),
      ?_,status⟩
    exact fun x y s t e n => partner (x,y) ((r.mem_edges x y).mpr e) (x,s) n rfl t
  · intro c
    refine ⟨⟨?_,?_⟩,?_,c.status⟩
    · rintro ⟨x,s⟩
      exact fun p => c.signs p
    · exact fun x y z l k => c.functional ((r.mem_edges x y).mp l) ((r.mem_edges x z).mp k)
    · rintro ⟨x,y⟩ edge ⟨z,s⟩ no eq t
      change z = x at eq
      subst z
      exact c.partner t ((r.mem_edges x y).mp edge) no

theorem extension_iff : r.compatible = true ↔
    ∃ m, r.assertions.Realises (fun x => (x,false)) m :=
  r.compatible_iff.trans r.assertions.compatible_iff

def supplied (x : I) (s : Semantics) : Bool :=
  r.edges.any fun e => decide (e.1 = x ∧ e.2 ∈ r.tests ∧
    (e.2,s) ∈ r.yes ∧ (e.2,s) ∉ r.no)

theorem supplied_iff (x : I) (s : Semantics) :
    r.supplied x s = true ↔ r.assertions.Supplied x s := by
  simp only [supplied, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨z,y⟩,edge,eq,t,p,n⟩
    change z = x at eq
    subst z
    exact ⟨y,t,(r.mem_edges x y).mp edge,p,n⟩
  · rintro ⟨y,t,edge,p,n⟩
    exact ⟨(x,y),(r.mem_edges x y).mpr edge,rfl,t,p,n⟩

def provided : Bool :=
  r.no.all fun p => decide (p.1 ∉ r.tests) || r.supplied p.1 p.2

theorem provided_iff : r.provided = true ↔ r.assertions.ProvidesAlternatives := by
  simp only [provided, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, supplied_iff]
  constructor
  · exact fun h x t s n => (h (x,s) n).resolve_left (fun missing => missing t)
  · rintro h ⟨x,s⟩ n
    by_cases t : x ∈ r.tests
    · exact Or.inr (h x t s n)
    · exact Or.inl t

theorem same_facts {t : Records I} (eq : r.assertions = t.assertions) :
    r.compatible = t.compatible ∧ r.provided = t.provided := by
  constructor <;> apply Bool.eq_iff_iff.mpr <;> simp only [compatible_iff,provided_iff,eq]

#print axioms functional_iff
#print axioms marked_iff
#print axioms compatible_iff
#print axioms extension_iff
#print axioms supplied_iff
#print axioms provided_iff
#print axioms same_facts
end Records
end L4Factoidal.OWL.Conformance.TestMetadata
