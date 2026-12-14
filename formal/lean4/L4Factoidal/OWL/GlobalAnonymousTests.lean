/-
OWL 2 Structural Specification, Second Edition (2012), §11.2.
The three worked anonymous-individual graphs and boundary cases.
-/
import L4Factoidal.OWL.GlobalAnonymous

namespace L4Factoidal.OWL.Struct.DL.Anon.Tests
open Structural L4Factoidal.RDF

private def anns : Annotations := fun _ => False
private def child : ObjPropExpr := .prop ⟨"urn:hasChild", rfl⟩
private def francis : WfIri := ⟨"urn:Francis", rfl⟩
private def meg : WfIri := ⟨"urn:Meg", rfl⟩
private def chris : WfIri := ⟨"urn:Chris", rfl⟩
private def stewie : WfIri := ⟨"urn:Stewie", rfl⟩

inductive Family : AxiomId → Prop where
  | parent : Family (.objectPropertyAssertion anns child (.named francis) (.anon "a1"))
  | first : Family (.objectPropertyAssertion anns child (.anon "a1") (.named meg))
  | second : Family (.objectPropertyAssertion anns child (.anon "a1") (.named chris))
  | third : Family (.objectPropertyAssertion anns child (.anon "a1") (.named stewie))

private theorem isolated (x y : String) : ¬ Edge Family x y := by
  rintro ⟨a, h, j⟩
  cases h <;> simp [Joins] at j

/-- The prose following the list calls this a positive example. But F
contains only _:a1, and all four assertions attach it to named individuals.
Just the first two suffice to violate the printed final bullet. -/
theorem francis_discrepancy :
    (∀ a, Family a → Positions a) ∧ Forest Family ∧ Unique Family ∧
      ¬ NamedBound Family ∧ ¬ Anonymous Family := by
  have fail : ¬ NamedBound Family := by
    intro bound
    have one := isolated_bound bound (isolated "a1")
    have bad := one _ _ ⟨.parent, francis, .inr ⟨rfl, rfl⟩⟩ ⟨.first, meg, .inl ⟨rfl, rfl⟩⟩
    cases bad
  refine ⟨?_, fun x y e => (isolated x y e).elim, ?_, fail, fun h => fail h.2.2.2⟩
  · intro a ha
    cases ha <;> exact ⟨trivial, trivial⟩
  · exact fun x y a _ ha _ => (isolated x y ⟨a, ha⟩).elim

/-- Add one fresh anonymous leaf. Now the component has a vertex
with no attachment. The printed condition is existential per tree. -/
def WithLeaf (a : AxiomId) : Prop :=
  Family a ∨ a = .objectPropertyAssertion anns child (.anon "a1") (.anon "a2")

private theorem leaf_edge {x y : String} (e : Edge WithLeaf x y) :
    (x = "a1" ∧ y = "a2") ∨ (x = "a2" ∧ y = "a1") := by
  obtain ⟨a, h | rfl, j⟩ := e
  · exact (isolated x y ⟨a, h, j⟩).elim
  · simpa only [Joins, Individual.anon.injEq, eq_comm, and_comm] using j

theorem francis_with_leaf : Anonymous WithLeaf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro a (h | rfl)
    · exact francis_discrepancy.1 a h
    · exact ⟨trivial, trivial⟩
  · intro x y e path
    cases path with
    | refl => rcases leaf_edge e with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> contradiction
    | step _ last =>
      apply last.2
      rcases leaf_edge e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases leaf_edge last.1 with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [h]
  · rintro x y a b ⟨ha | rfl, j⟩ ⟨hb | rfl, k⟩
    · exact (isolated x y ⟨a, ha, j⟩).elim
    · exact (isolated x y ⟨a, ha, j⟩).elim
    · exact (isolated x y ⟨b, hb, k⟩).elim
    · rfl
  · have free : ∀ x, x ≠ "a1" → AtMostOne (Attachment WithLeaf x) := by
      rintro x ne a b ⟨h | rfl, i, j⟩ _
      · cases h <;> simp [Joins, Ne.symm ne] at j
      · simp [Joins] at j
    intro x
    by_cases h : x = "a1"
    · subst x
      exact ⟨"a2", .step .refl ⟨_, .inr rfl, .inl ⟨rfl, rfl⟩⟩, free _ (by decide)⟩
    · exact ⟨x, .refl, free x h⟩

variable {ax : AxiomId → Prop} {p q : ObjPropExpr} {x y z : String}

theorem loop (h : ax (.objectPropertyAssertion anns p (.anon x) (.anon x))) :
    ¬ Anonymous ax :=
  fun ok => ok.2.1 x x ⟨_, h, .inl ⟨rfl, rfl⟩⟩ .refl

/-- The hasSibling triangle, even in the presence of other axioms. -/
theorem triangle (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a : ax (.objectPropertyAssertion anns p (.anon x) (.anon y)))
    (b : ax (.objectPropertyAssertion anns p (.anon y) (.anon z)))
    (c : ax (.objectPropertyAssertion anns p (.anon z) (.anon x))) : ¬ Anonymous ax := by
  intro h
  apply h.2.1 x y ⟨_, a, .inl ⟨rfl, rfl⟩⟩
  exact .step (.step .refl ⟨⟨_, c, .inr ⟨rfl, rfl⟩⟩, by simp [xy, Ne.symm yz]⟩)
    ⟨⟨_, b, .inr ⟨rfl, rfl⟩⟩, by simp [Ne.symm xz, Ne.symm yz]⟩

/-- The hasChild and hasDaughter example. -/
theorem parallel (ne : p ≠ q)
    (a : ax (.objectPropertyAssertion anns p (.anon x) (.anon y)))
    (b : ax (.objectPropertyAssertion anns q (.anon x) (.anon y))) : ¬ Anonymous ax := by
  intro h
  have eq := h.2.2.1 x y _ _ ⟨a, .inl ⟨rfl, rfl⟩⟩ ⟨b, .inl ⟨rfl, rfl⟩⟩
  cases eq
  exact ne rfl

theorem reversed (ne : x ≠ y)
    (a : ax (.objectPropertyAssertion anns p (.anon x) (.anon y)))
    (b : ax (.objectPropertyAssertion anns q (.anon y) (.anon x))) : ¬ Anonymous ax := by
  intro h
  have eq := h.2.2.1 x y _ _ ⟨a, .inl ⟨rfl, rfl⟩⟩ ⟨b, .inr ⟨rfl, rfl⟩⟩
  cases eq
  exact ne rfl

theorem different_annotations {as bs : Annotations} (ne : as ≠ bs)
    (a : ax (.objectPropertyAssertion as p (.anon x) (.anon y)))
    (b : ax (.objectPropertyAssertion bs p (.anon x) (.anon y))) : ¬ Anonymous ax := by
  intro h
  have eq := h.2.2.1 x y _ _ ⟨a, .inl ⟨rfl, rfl⟩⟩ ⟨b, .inl ⟨rfl, rfl⟩⟩
  cases eq
  exact ne rfl

/-- Two written copies of a single named link are just one attachment. -/
theorem repeated_link (i : WfIri) :
    Anonymous (images axiomId [.objectPropertyAssertion [] p (.named i) (.anon x),
      .objectPropertyAssertion [] p (.named i) (.anon x)]) := by
  let a := Axiom.objectPropertyAssertion [] p (.named i) (.anon x)
  have eq : images axiomId [a, a] = fun k => k = axiomId a := by
    funext k
    simp [images, image, members, eq_comm]
  rw [eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ rfl
    exact ⟨trivial, trivial⟩
  · rintro _ _ ⟨_, rfl, j⟩
    simp [a, axiomId, Joins] at j
  · exact fun _ _ _ _ h k => h.1.trans k.1.symm
  · exact fun u => ⟨u, .refl, fun _ _ h k => h.1.trans k.1.symm⟩

private def one (a : Axiom) : AxiomId → Prop := fun k => k = axiomId a

private theorem class_assertion (c : ClassExpr) (i : Individual) :
    Anonymous (one (.classAssertion [] c i)) ↔ Position.InClass ClassPositions (classId c) := by
  refine ⟨fun h => (h.1 _ rfl).2, fun h => ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ rfl
    exact ⟨trivial, h⟩
  · rintro _ _ ⟨_, rfl, j⟩
    exact False.elim j
  · rintro _ _ _ _ ⟨rfl, j⟩
    exact False.elim j
  · intro u
    refine ⟨u, .refl, ?_⟩
    rintro _ _ ⟨rfl, _, j⟩
    exact False.elim j

/-- The rolled-up form printed after the four assertions passes. -/
theorem rolled_up :
    Anonymous (one (.classAssertion [] (.someValuesFrom child (.intersection
      [.hasValue child (.named meg), .hasValue child (.named chris),
       .hasValue child (.named stewie)])) (.named francis))) := by
  rw [class_assertion, Position.inClass_iff]
  refine ⟨trivial, ?_⟩
  rintro _ rfl
  rw [Position.inClass_iff]
  refine ⟨trivial, ?_⟩
  intro c hc
  simp only [classView, members, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> rw [Position.inClass_iff] <;>
    exact ⟨trivial, fun _ h => False.elim h⟩

theorem allowed_subject :
    Anonymous (one (.classAssertion [] (.oneOf [.named meg]) (.anon x))) := by
  rw [class_assertion, Position.inClass_iff]
  refine ⟨?_, fun _ h => False.elim h⟩
  simp [classView, ClassPositions, members, Named]

theorem nested_one_of :
    ¬ Anonymous (one (.hasKey [] (.exactCard 2 p (some (.oneOf [.anon x]))) [q] [])) := by
  intro h
  have root : Position.InClass ClassPositions
      (classId (.exactCard 2 p (some (.oneOf [.anon x])))) := (h.1 _ rfl).2
  have inside := ((Position.inClass_iff _ _).mp root).2 (.oneOf [.anon x]) rfl
  exact ((Position.inClass_iff _ _).mp inside).1 _ List.mem_cons_self

theorem nested_has_value :
    ¬ Anonymous (one (.classAssertion [] (.someValuesFrom p (.hasValue q (.anon x)))
      (.named francis))) := by
  rw [class_assertion, Position.inClass_iff]
  intro h
  exact ((Position.inClass_iff _ _).mp (h.2 (.hasValue q (.anon x)) rfl)).1

theorem forbidden_assertions (l : WfLiteral) :
    ¬ Anonymous (one (.sameIndividual [] [.named meg, .anon x])) ∧
    ¬ Anonymous (one (.differentIndividuals [] [.anon x, .named meg])) ∧
    ¬ Anonymous (one (.negativeObjectPropertyAssertion [] p (.named meg) (.anon x))) ∧
    ¬ Anonymous (one (.negativeDataPropertyAssertion [] meg (.anon x) l)) :=
  ⟨fun h => (h.1 _ rfl).1.2 (.anon x) (by simp [members]),
   fun h => (h.1 _ rfl).1.2 (.anon x) List.mem_cons_self,
   fun h => (h.1 _ rfl).1.2.2,
   fun h => (h.1 _ rfl).1.2⟩

theorem nested_annotation (r : WfIri) :
    ¬ Anonymous (one (.sameIndividual [.mk [.mk [] r (.anon x)] r (.iri r)]
      [.named meg, .named chris])) := by
  intro h
  let inner := Annotation.mk [] r (.anon x)
  let outer := Annotation.mk [inner] r (.iri r)
  have top := (h.1 _ rfl).1.1 _ ⟨outer, List.mem_cons_self, rfl⟩
  have sub := ((Arity.allNodes_iff _ _ _).mp top).2 _ ⟨inner, List.mem_cons_self, rfl⟩
  exact ((Arity.allNodes_iff _ _ _).mp sub).1

#print axioms francis_discrepancy
#print axioms francis_with_leaf
#print axioms triangle
#print axioms repeated_link
#print axioms rolled_up
#print axioms nested_annotation

end L4Factoidal.OWL.Struct.DL.Anon.Tests
