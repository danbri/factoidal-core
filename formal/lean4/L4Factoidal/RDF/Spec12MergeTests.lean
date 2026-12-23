/-
RDF 1.2 Semantics §§4–5, Candidate Recommendation Draft, 10 December 2026.
https://www.w3.org/TR/2026/CRD-rdf12-semantics-20261210/

The two input graphs share a blank label only inside a triple term.
The relation in this witness forces that blank to denote the outer
subject. Different subjects make the same-scope union false.
-/
import L4Factoidal.RDF.Spec12Merge

namespace L4Factoidal.RDF.Spec12.MergeTests

inductive Resource where
  | name (iri : WfIri)
  | proposition (s p o : Resource)

def witness (p : WfIri) : Model where
  Carrier := Resource
  IR := fun _ => True
  IP := fun _ => True
  witness := .name p
  inhabited := trivial
  IS := Resource.name
  name := fun _ => .inl trivial
  IL := fun _ => none
  literal := fun _ => trivial
  IEXT := fun pred s o => o = .proposition s pred pred
  extension := fun _ => ⟨trivial,trivial,trivial⟩
  IT := fun s pred o => some (.proposition s pred o)
  domain := fun _ _ _ => ⟨fun _ => ⟨trivial,trivial,trivial⟩,fun _ => ⟨_,rfl⟩⟩
  proposition := fun _ => trivial
  injective := by
    intro s pred o t q y v left right
    exact Resource.proposition.inj (Option.some.inj (left.trans right.symm))

def statement (p s : WfIri) (last : Term) : Triple :=
  ⟨.iri s,p,.tripleTerm (.bnode "local") p last⟩

def document (p s : WfIri) : GraphDen := {statement p s (.iri p)}

private theorem holds_iff (p s : WfIri) (a : Assignment (witness p)) :
    Holds (witness p) a (statement p s (.iri p)) ↔
      (a "local").val = Resource.name s := by
  change (∃ o, some (Resource.proposition (a "local").val (.name p) (.name p)) = some o ∧
    o = .proposition (.name s) (.name p) (.name p)) ↔ _
  constructor
  · rintro ⟨_,eq,rfl⟩
    exact (Resource.proposition.inj (Option.some.inj eq)).1
  · intro eq
    rw [eq]
    exact ⟨_,rfl,rfl⟩

private theorem sat (p s : WfIri) : Satisfies (witness p) (document p s) := by
  refine ⟨fun _ => ⟨Resource.name s,trivial⟩,?_⟩
  intro t ht
  rw [(GraphDen.mem_singleton t _).mp ht]
  exact (holds_iff p s _).mpr rfl

/-- Scope regression.
Says: every merge is true here, while a single shared scope would
force two distinct named resources to coincide.
Does not say: different names always denote different resources. -/
theorem nested (p x y : WfIri) (ne : x ≠ y) :
    ¬ Satisfies (witness p) (document p x ∪ document p y) ∧
    ∀ m, (document p x).IsMerge (document p y) m → Satisfies (witness p) m := by
  constructor
  · rintro ⟨a,all⟩
    have left := (holds_iff p x a).mp (all _ (.inl rfl))
    have right := (holds_iff p y a).mp (all _ (.inr rfl))
    exact ne (Resource.name.inj (left.symm.trans right))
  · exact fun _ merge => (Satisfies.merge_iff _ merge).mpr ⟨sat p x,sat p y⟩

/-- Undefined value regression.
Says: merging a second graph cannot make an undefined embedded literal
denote a value in this model.
Does not say: the literal is undefined in every model. -/
theorem undefined (p : WfIri) (l : WfLiteral) {g m : GraphDen}
    (merge : g.IsMerge {statement p p (.literal l)} m) : ¬ Satisfies (witness p) m := by
  intro sat
  obtain ⟨a,all⟩ := ((Satisfies.merge_iff _ merge).mp sat).2
  obtain ⟨o,eq,_⟩ := all _ rfl
  change (none : Option Resource) = some o at eq
  contradiction

#print axioms nested
#print axioms undefined
end L4Factoidal.RDF.Spec12.MergeTests
