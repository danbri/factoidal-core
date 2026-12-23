/-
Tests of the compositional graph algebra. No query parser, variable
encoding or representation of a multiset as rows is used here.
-/
import L4Factoidal.SPARQL.GraphAlgebra

namespace L4Factoidal.SPARQL.GraphAlgebra.Tests
open L4Factoidal.RDF BagSpec BgpSpec BgpSpec.Semantics

private def empty : Mapping := ⟨fun _ => none,[],by simp⟩
private def unitBGP : Expression := .bgp ∅
private def twice : Expression := .combine .union unitBGP unitBGP
private def exampleQuery : Expression :=
  .combine (.leftJoin (fun _ => none)) twice unitBGP

private theorem one {g : GraphDen} {ed : Edition} {a : Bag} (h : Eval ed g unitBGP a) :
    a.card empty = 1 := by
  rcases (empty_answers g a).mp h empty with h | h
  · exact h.2
  · exact (h.1 (fun _ => rfl)).elim

private theorem two {g : GraphDen} {ed : Edition} {a : Bag} (h : Eval ed g twice a) :
    a.card empty = 2 := by
  obtain ⟨b,c,hb,hc,u⟩ := h
  change BagSpec.Union b c a at u
  rw [u,one hb,one hc]

/-- An empty BGP contributes one empty mapping, even on a graph with
no triples. Its union with itself supplies two left occurrences. -/
theorem optional_error (g : GraphDen) (a b : Bag)
    (old : Eval .rec11 g exampleQuery a) (draft : Eval .wd12 g exampleQuery b) :
    a.card empty = 0 ∧ b.card empty = 2 := by
  obtain ⟨x,y,_,hy,u⟩ := old
  obtain ⟨x',y',hx',_,v⟩ := draft
  change LeftJoin .rec11 (fun _ => none) x y a at u
  change LeftJoin .wd12 (fun _ => none) x' y' b at v
  obtain ⟨_,_,_,_,p,d,w⟩ := u
  obtain ⟨_,_,_,_,p',d',w'⟩ := v
  have drop : ¬ Retained .rec11 (fun _ => none) y empty := by
    intro retain
    have merged : Merge empty empty empty := by simp [Merge,empty]
    have fail : (none : Option Bool) = some false :=
      retain empty (by rw [one hy]; decide) empty merged
    contradiction
  have keep : Retained .wd12 (fun _ => none) y' empty := by
    intro _ _ _ _
    exact nofun
  simp [w empty,w' empty,p empty,p' empty,(d empty).2 drop,(d' empty).1 keep,two hx']

theorem both_exist :
    ∃ a b, Eval .rec11 ∅ exampleQuery a ∧ Eval .wd12 ∅ exampleQuery b ∧ a ≠ b := by
  have hp : unitBGP.Finite := ⟨[],fun _ h => h.elim⟩
  have finite : exampleQuery.Finite := ⟨⟨hp,hp⟩,hp⟩
  have hg : ∃ ts : List Triple, ∀ t ∈ (∅ : GraphDen), t ∈ ts := ⟨[],fun _ h => h.elim⟩
  obtain ⟨a,h⟩ := Eval.exists_result .rec11 finite hg
  obtain ⟨b,k⟩ := Eval.exists_result .wd12 finite hg
  refine ⟨a,b,h,k,?_⟩
  rintro rfl
  obtain ⟨noneLeft,twoLeft⟩ := optional_error ∅ _ _ h k
  omega

private def blank (id : BNodeId) : Expression :=
  .bgp (.ofList [⟨.blank id,.inr "p",.blank id⟩])

/-- A repeated blank label inside one pattern is legal. Reusing
that label in distinct BGPs fails the source scoping condition. -/
theorem labels (b c : BNodeId) :
    (Expression.combine .join (blank b) (blank c)).SeparateLabels ↔ b ≠ c := by
  simp [blank,Expression.SeparateLabels,Expression.UsesBlank,Pattern.usesBlank]
  exact not_congr eq_comm

#print axioms optional_error
#print axioms both_exist
#print axioms labels
end L4Factoidal.SPARQL.GraphAlgebra.Tests
