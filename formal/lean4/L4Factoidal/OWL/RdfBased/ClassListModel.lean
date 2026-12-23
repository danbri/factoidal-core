/-
Ground facts for the collection assignment. This proof uses the
specific denotations of seven of the collection cells in one model.
No such denotation is required of other OWL interpretations.
-/
import L4Factoidal.OWL.RdfBased.ClassListCheck
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListVocabulary
import L4Factoidal.OWL.RdfBased.Model.Expanded.Relations

namespace L4Factoidal.OWL.RdfBased.ClassListCheck
open L4Factoidal.RDF RL Model.Expanded

variable {M : Family} (lit : WfLiteral → U M) (a : BnodeAssignment (U M))
local notation "J" => ClassList.interp lit

private theorem basic_holds : GraphDen.HoldsAll J a (.ofList basic) := by
  have h := (ClassList.vocabulary lit false).classes
  have top := h.thing.1
  have bot := h.nothing.1
  have full := h.thing.2
  -- These class predicates are unchanged by the collection denotations.
  have r := Model.Expanded.relations lit
  intro t ht
  simp only [GraphDen.mem_ofList,basic,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (h.cls.2 _).mpr top
  · exact full _
  · exact top
  · exact full _
  · exact full _
  · exact full _
  · exact (r.subClassOf _ _).mpr ⟨top,top,fun _ h => h⟩
  · exact (r.equivalentClass _ _).mpr ⟨top,top,fun _ => Iff.rfl⟩
  · exact (ClassList.disjointUnion lit (cls 4) (cls 14)).mpr (.inr (.inl ⟨rfl,.inl rfl⟩))
  · exact (h.cls.2 _).mpr bot
  · exact ((Model.Expanded.boolean lit).complementOf _ _).mpr
      ⟨bot,top,fun x => iff_of_false (h.nothing.2 x) (fun ne => ne (full x))⟩
  · exact (r.disjointWith _ _).mpr ⟨top,bot,fun x _ hx => h.nothing.2 x hx⟩

private theorem step (i j : Model.Point) (lo : 34 ≤ i.val) (hi : i.val < 39)
    (next : j.val = i.val + 1) :
    ClassList.Cell (M := M) (.base i) ∧ (J).iext ((J).iIri rdfRest) (.base i) (.base j) :=
  ⟨⟨lo,Nat.le_of_lt hi⟩,ClassList.rest_of lit _ _ (.inl ⟨lo,hi,next⟩)⟩

private theorem connected {c t : WfIri} (pair : (c,t) ∈ cells) :
    ClassList.Cell ((J).iIri c) ∧ (J).iext ((J).iIri rdfRest) ((J).iIri c) ((J).iIri t) := by
  simp only [cells,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at pair
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact step lit 34 35 (by decide) (by decide) rfl
  · exact step lit 35 36 (by decide) (by decide) rfl
  · exact step lit 36 37 (by decide) (by decide) rfl
  · exact step lit 37 38 (by decide) (by decide) rfl
  · exact step lit 38 39 (by decide) (by decide) rfl
  · exact ⟨(by decide : ClassList.position 39),
      ClassList.rest_of lit (cls 14) Model.Expanded.nil (.inr ⟨.inl rfl,rfl⟩)⟩

private theorem cell_holds {c t : WfIri} (pair : (c,t) ∈ cells) :
    GraphDen.HoldsAll J a (.ofList (cellFacts c t)) := by
  obtain ⟨cell,edge⟩ := connected lit pair
  intro tr ht
  simp only [GraphDen.mem_ofList,cellFacts,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact ClassList.universal lit ((J).iIri c)
  · exact ClassList.first_of lit _ (cls 4) (.inl ⟨cell,rfl⟩)
  · exact edge
  · exact (ClassList.inter lit (cls 4) _).mpr (.inl ⟨rfl,.inr cell⟩)
  · exact (ClassList.union lit (cls 4) _).mpr (.inr (.inl ⟨rfl,.inl cell⟩))

private theorem singleton_holds : GraphDen.HoldsAll J a (.ofList singleton) := by
  have h := (ClassList.vocabulary lit false).classes
  have bot := h.nothing.1
  have r := Model.Expanded.relations lit
  intro t ht
  simp only [GraphDen.mem_ofList,singleton,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ClassList.universal lit (cls 15)
  · exact ClassList.first_of lit (cls 15) (cls 5) (.inr ⟨rfl,rfl⟩)
  · exact ClassList.rest_of lit (cls 15) Model.Expanded.nil (.inr ⟨.inr rfl,rfl⟩)
  · exact (ClassList.inter lit (cls 5) (cls 15)).mpr (.inr ⟨rfl,.inl rfl⟩)
  · exact (ClassList.union lit (cls 5) (cls 15)).mpr (.inl ⟨rfl,.inr rfl⟩)
  · exact (ClassList.disjointUnion lit (cls 5) (cls 15)).mpr (.inl ⟨rfl,.inr rfl⟩)
  · exact (r.disjointWith _ _).mpr ⟨bot,bot,fun x hx _ => h.nothing.2 x hx⟩
  · exact h.thing.2 _
  · exact bot
  · exact (r.subClassOf _ _).mpr ⟨bot,bot,fun _ h => h⟩
  · exact (r.equivalentClass _ _).mpr ⟨bot,bot,fun _ => Iff.rfl⟩

theorem sound : GraphDen.HoldsAll J a (.ofList facts) := by
  intro tr ht
  rw [GraphDen.mem_ofList,facts,List.mem_append,List.mem_append] at ht
  rcases ht with (base | one) | rest
  · exact basic_holds lit a tr base
  · exact singleton_holds lit a tr one
  · obtain ⟨⟨c,t⟩,pair,mem⟩ := List.mem_flatMap.mp rest
    exact cell_holds lit a pair tr mem

#print axioms sound
end L4Factoidal.OWL.RdfBased.ClassListCheck
