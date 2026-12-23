/-
OWL 2 Direct Semantics (2012) §§2.2.1 and 2.2.3, Tables 1 and 4.
OWL 2 RDF-Based Semantics (2012) Tables 5.6 and 5.12.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

An object property relates a Direct object to other Direct objects.
An RDF property can relate the image of that object to resources
outside the image. State the precise extra closure condition locally.
-/
import L4Factoidal.OWL.CorrespondenceBounds

namespace L4Factoidal.OWL.Correspondence
open L4Factoidal.RDF Struct RdfBased RL

namespace Image
variable {α β : Type} {e : α → β} {P C : α → Prop} {Q F : β → Prop}
    (h : Image e P Q)
include h

theorem member (inj : ∀ x y, e x = e y → x = y) (x : α) : P x ↔ Q (e x) := by
  rw [h]
  constructor
  · exact fun hx => ⟨x,hx,rfl⟩
  · rintro ⟨y,hy,eq⟩
    exact inj y x eq ▸ hy

theorem filter (same : ∀ y, C y ↔ F (e y)) :
    Image e (fun y => P y ∧ C y) (fun z => Q z ∧ F z) := by
  intro z
  constructor
  · rintro ⟨hz,hf⟩
    obtain ⟨y,hy,rfl⟩ := (h z).mp hz
    exact ⟨y,⟨hy,(same y).mpr hf⟩,rfl⟩
  · rintro ⟨y,⟨hy,hc⟩,rfl⟩
    exact ⟨(h _).mpr ⟨y,hy,rfl⟩,(same y).mp hc⟩

theorem some_iff (same : ∀ y, C y ↔ F (e y)) :
    (∃ y, P y ∧ C y) ↔ ∃ z, Q z ∧ F z := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨e y,(h.filter same _).mpr ⟨y,hy,rfl⟩⟩
  · rintro ⟨z,hz⟩
    obtain ⟨y,hy,_⟩ := (h.filter same z).mp hz
    exact ⟨y,hy⟩

theorem all_iff (same : ∀ y, C y ↔ F (e y)) :
    (∀ y, P y → C y) ↔ ∀ z, Q z → F z := by
  constructor
  · intro all z hz
    obtain ⟨y,hy,rfl⟩ := (h z).mp hz
    exact (same y).mp (all y hy)
  · exact fun all y hy => (same y).mpr (all _ ((h _).mpr ⟨y,hy,rfl⟩))
end Image

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    (I : DS.Interpretation v Obj Data) (i : RDF.Interp) (e : Obj → i.idom)

def Role (r : ObjPropExpr) (p : i.idom) : Prop :=
  ∀ x, Image e (I.op r x) (i.iext p (e x))

/-- Separation of the two obligations.
Says: At an injection, exact role correspondence amounts to pairwise
agreement and closure of outgoing edges on the image.
Does not say: every RDF resource is the image of a Direct object. -/
theorem role_iff (inj : ∀ x y, e x = e y → x = y) (r : ObjPropExpr) (p : i.idom) :
    Role I i e r p ↔
      (∀ x y, I.op r x y ↔ i.iext p (e x) (e y)) ∧
      (∀ x z, i.iext p (e x) z → ∃ y, e y = z) := by
  constructor
  · intro h
    refine ⟨fun x => (h x).member inj,?_⟩
    intro x z edge
    obtain ⟨y,_,eq⟩ := (h x z).mp edge
    exact ⟨y,eq⟩
  · rintro ⟨agree,closed⟩ x z
    constructor
    · intro edge
      obtain ⟨y,rfl⟩ := closed x z edge
      exact ⟨y,(agree x y).mpr edge,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact (agree x y).mp hy

/-- For an inverse expression the coverage condition is on incoming
edges of the original property. -/
theorem inverse {params : Parameters i} (tables : SemanticTables i params)
    {p : i.idom} {u : WfIri} (inv : i.iext (i.iIri owlInverseOf) p (i.iIri u))
    (incoming : ∀ x, Image e (fun y => I.obj u y x) (fun z => i.iext (i.iIri u) z (e x))) :
    Role I i e (.inverse u) p :=
  fun x z => (((tables.properties.inverse _ _).mp inv).2.2 _ _).trans (incoming x z)

#print axioms Image.member
#print axioms Image.filter
#print axioms Image.some_iff
#print axioms Image.all_iff
#print axioms role_iff
#print axioms inverse
end L4Factoidal.OWL.Correspondence
