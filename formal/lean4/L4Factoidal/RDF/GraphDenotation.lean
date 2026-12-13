/-
RDF 1.1 Concepts §3, 25 February 2014.
https://www.w3.org/TR/2014/REC-rdf11-concepts-20140225/#section-rdf-graph

A graph is a set of triples. Equality here is equality of sets on a shared
blank-node scope. Isomorphism and merging separately scoped documents
require a blank-node map. No enumeration or finiteness is assumed.
-/
import L4Factoidal.RDF.Terms

namespace L4Factoidal.RDF

/-- Membership determines the whole graph. Triple equality is structural
on the canonical term representation (`Triple.eqb_iff_eq`). -/
structure GraphDen where
  holds : Triple → Prop

namespace GraphDen

instance : Membership Triple GraphDen := ⟨GraphDen.holds⟩

@[ext] theorem ext {g h : GraphDen} (same : ∀ t, t ∈ g ↔ t ∈ h) : g = h := by
  cases g
  cases h
  exact congrArg GraphDen.mk (funext fun t => propext (same t))

theorem eq_iff {g h : GraphDen} : g = h ↔ ∀ t, t ∈ g ↔ t ∈ h :=
  ⟨fun h => by cases h; intro; rfl, ext⟩

/-- Interpret a finite enumeration. No ordering, uniqueness or sorting
condition is needed for this conversion. -/
def ofList (xs : List Triple) : GraphDen := ⟨fun t => t ∈ xs⟩

@[simp] theorem mem_ofList (t : Triple) (xs : List Triple) :
    t ∈ ofList xs ↔ t ∈ xs := Iff.rfl

theorem ofList_eq_iff {xs ys : List Triple} :
    ofList xs = ofList ys ↔ ∀ t, t ∈ xs ↔ t ∈ ys := eq_iff

theorem ofList_perm {xs ys : List Triple} (h : xs.Perm ys) :
    ofList xs = ofList ys := ext fun _ => h.mem_iff

@[simp] theorem ofList_duplicate (t : Triple) (xs : List Triple) :
    ofList (t :: t :: xs) = ofList (t :: xs) := by
  apply ext
  intro u
  simp

instance : EmptyCollection GraphDen := ⟨⟨fun _ => False⟩⟩
instance : Singleton Triple GraphDen := ⟨fun t => ⟨fun u => u = t⟩⟩
instance : Union GraphDen := ⟨fun g h => ⟨fun t => t ∈ g ∨ t ∈ h⟩⟩
instance : HasSubset GraphDen := ⟨fun g h => ∀ ⦃t⦄, t ∈ g → t ∈ h⟩

@[simp] theorem notMem_empty (t : Triple) : t ∉ (∅ : GraphDen) := id
@[simp] theorem mem_singleton (u t : Triple) : u ∈ ({t} : GraphDen) ↔ u = t := Iff.rfl
@[simp] theorem mem_union (t : Triple) (g h : GraphDen) :
    t ∈ g ∪ h ↔ t ∈ g ∨ t ∈ h := Iff.rfl

theorem union_comm (g h : GraphDen) : g ∪ h = h ∪ g := ext fun _ => or_comm
@[simp] theorem union_self (g : GraphDen) : g ∪ g = g := ext fun _ => ⟨fun h => h.elim id id, Or.inl⟩

theorem ofList_append (xs ys : List Triple) :
    ofList (xs ++ ys) = ofList xs ∪ ofList ys := ext fun _ => List.mem_append

#print axioms ext
#print axioms ofList_eq_iff
#print axioms ofList_append

end GraphDen
end L4Factoidal.RDF
