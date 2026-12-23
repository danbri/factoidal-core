/-
Universal Horn rules are preserved when T holds precisely where
it holds after each map into a family of models. The maps preserve
constants. They need not be injective or surjective. Even the rules
with a false head must be preserved, so the family must be nonempty.
-/
import L4Factoidal.OWL.RLConsequence

namespace L4Factoidal.OWL.RL.FO
open L4Factoidal.RDF Spec2004 RdfBased.Rdf2004

variable {A D : Type} {d : Specification A} {m : Model D}

structure Pullback (d : Specification A) (m : Model D) where
  Index : Type 1
  point : Index
  carrier : Index → Type
  target : (i : Index) → Model (carrier i)
  rules : ∀ i, Rules d (target i)
  f : (i : Index) → D → carrier i
  iri : ∀ i a, f i (m.iri a) = (target i).iri a
  plain : ∀ i l, f i (m.plain l) = (target i).plain l
  typed : ∀ i l, f i (m.typed l) = (target i).typed l
  atom : ∀ {x p y}, m.T x p y ↔ ∀ i, (target i).T (f i x) (f i p) (f i y)

namespace Pullback
variable (c : Pullback d m)

theorem mapT (i : c.Index) {x p y} (h : m.T x p y) :
    (c.target i).T (c.f i x) (c.f i p) (c.f i y) := c.atom.mp h i

/-- Rows with a fixed vocabulary predicate. -/
theorem fixed {x y : D} {p : WfIri} :
    m.T x (m.iri p) y ↔
      ∀ i, (c.target i).T (c.f i x) ((c.target i).iri p) (c.f i y) := by
  rw [c.atom]
  simp only [c.iri]

theorem edgeAt (i : c.Index) {x y : D} {p : WfIri} (h : m.T x (m.iri p) y) :
    (c.target i).T (c.f i x) ((c.target i).iri p) (c.f i y) :=
  c.fixed.mp h i

theorem namedAt (i : c.Index) {x : D} {p y : WfIri}
    (h : m.T x (m.iri p) (m.iri y)) :
    (c.target i).T (c.f i x) ((c.target i).iri p) ((c.target i).iri y) := by
  simpa only [c.iri] using c.mapT i h

theorem mapList (i : c.Index) {h xs} (seq : m.LIST h xs) :
    (c.target i).LIST (c.f i h) (xs.map (c.f i)) := by
  induction seq with
  | single first last =>
    exact .single (by simpa only [c.iri] using c.mapT i first)
      (by simpa only [c.iri] using c.mapT i last)
  | cons first rest _ ih =>
    exact .cons (by simpa only [c.iri] using c.mapT i first)
      (by simpa only [c.iri] using c.mapT i rest) ih

theorem mapPath (i : c.Index) {ps x y} (path : m.Path ps x y) :
    (c.target i).Path (ps.map (c.f i)) (c.f i x) (c.f i y) := by
  induction path with
  | nil => exact .nil _
  | cons edge _ ih => exact .cons (c.mapT i edge) ih

#print axioms mapT
#print axioms fixed
#print axioms edgeAt
#print axioms namedAt
#print axioms mapList
#print axioms mapPath
end Pullback
end L4Factoidal.OWL.RL.FO
