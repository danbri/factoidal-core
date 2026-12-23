/-
A graph blank, a pattern label and a variable can share a spelling
in data structures. The scoping relation controls actual identities.
-/
import L4Factoidal.SPARQL.ScopingGraph

namespace L4Factoidal.SPARQL.GraphAlgebra.ScopeTests
open L4Factoidal.RDF BgpSpec

private def p : WfIri := ⟨"urn:p",rfl⟩
private def edge (b : BNodeId) : Triple := ⟨.bnode b,p,.iri p⟩
private def data (b : BNodeId) : GraphDen := {edge b}
private def query (b : BNodeId) : Expression :=
  .bgp (.ofList [⟨.blank b,.inl p,.var b⟩])

private theorem used (a b : BNodeId) : (data a).Mentions b ↔ b = a := by
  simp [data,GraphDen.Mentions,tripleBnodes,edge,subjectBnodes,termBnodes]

private theorem copy (a b : BNodeId) : (data a).IsRenaming (data b) := by
  refine ⟨fun _ => b,fun x hx y hy _ => ((used _ _).mp hx).trans ((used _ _).mp hy).symm,?_⟩
  apply GraphDen.ext
  intro t
  simp [GraphDen.mem_rename,data,edge,GraphDen.renameTriple,GraphDen.renameSubject,
    GraphDen.renameTerm,eq_comm]

/-- On a one-node input this characterises all single-node copies,
including attempts to reuse a dataset blank or a pattern label. This
checks Scope alone. The draft requires blank-free algebra input. -/
theorem scope_iff (ed : Edition) (a b label : BNodeId) :
    Scope ed (.single (data a)) (query label) (data b) ↔
    b ≠ a ∧ (ed = .rec11 → b ≠ label) := by
  have occurs (x : BNodeId) : (query label).UsesBlank x ↔ x = label := by
    simp [query,Expression.UsesBlank,Pattern.usesBlank,eq_comm]
  constructor
  · intro h
    have mem := (used b b).mpr rfl
    exact ⟨fun eq => h.fresh b mem ((used a b).mpr eq),
      fun v eq => h.labels v b mem ((occurs b).mpr eq)⟩
  · rintro ⟨fresh,labelFresh⟩
    refine ⟨copy a b,?_,?_⟩
    · intro x hx ha
      exact fresh (((used b x).mp hx).symm.trans ((used a x).mp ha))
    · intro v x hx hl
      exact labelFresh v (((used b x).mp hx).symm.trans ((occurs x).mp hl))

/-- A blank that occurs only inside a nested triple term cannot be
reused as a result blank node. Test both subject and object positions. -/
theorem nested (x y : BNodeId) (f : BNodeId → BNodeId) :
    let t : Triple := ⟨.iri p,p,.tripleTerm (.iri p) p (.tripleTerm (.bnode x) p (.bnode y))⟩
    ∀ b, (({t} : GraphDen).rename f).Mentions b ↔ b = f x ∨ b = f y := by
  intro t b
  rw [GraphDen.mentions_rename]
  have usedHere (z : BNodeId) : ({t} : GraphDen).Mentions z ↔ z = x ∨ z = y := by
    simp [GraphDen.Mentions,t,tripleBnodes,subjectBnodes,termBnodes]
  simp only [usedHere]
  constructor
  · rintro ⟨_,rfl | rfl,h⟩
    · exact .inl h.symm
    · exact .inr h.symm
  · rintro (h | h)
    · exact ⟨x,.inl rfl,h.symm⟩
    · exact ⟨y,.inr rfl,h.symm⟩

theorem draft_requires_replacement (g : GraphDen) (label : BNodeId) :
    ¬ Admissible .wd12 g (query label) := by
  intro ok
  apply ok.2.2.2 rfl label
  simp [query,Expression.UsesBlank,Pattern.usesBlank]

#print axioms draft_requires_replacement
#print axioms scope_iff
#print axioms nested
end L4Factoidal.SPARQL.GraphAlgebra.ScopeTests
