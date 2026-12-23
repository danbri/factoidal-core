/-
Preservation of OWL 2 RL/RDF Tables 4 and 8 under joint pullback.
Different maps are permitted to identify different pairs of symbols.
The value-space tests are fixed throughout the family.
-/
import L4Factoidal.OWL.RLPullback

namespace L4Factoidal.OWL.RL.FO.Pullback
open RdfBased.Rdf2004

variable {A D : Type} {d : Specification A} {m : Model D} (c : Pullback d m)

theorem mapSame (i : c.Index) {x y} (h : m.same x y) :
    (c.target i).same (c.f i x) (c.f i y) := by
  simpa only [Model.same,c.iri] using c.mapT i h

theorem literal (i : c.Index) (l : LiteralName) :
    c.f i (m.literal l) = (c.target i).literal l := by
  cases l with
  | plain => exact c.plain i _
  | typed => exact c.typed i _

include c

theorem same_iff {x y} : m.same x y ↔ ∀ i, (c.target i).same (c.f i x) (c.f i y) := by
  simp only [Model.same, c.atom, c.iri]

theorem equality : Equality m where
  eqRef h := by
    have ref := fun i => (c.rules i).equality.eqRef (c.mapT i h)
    exact ⟨(c.same_iff).mpr fun i => (ref i).1,
      (c.same_iff).mpr fun i => (ref i).2.1,(c.same_iff).mpr fun i => (ref i).2.2⟩
  eqSym h := c.same_iff.mpr fun i => (c.rules i).equality.eqSym (c.mapSame i h)
  eqTrans h j := c.same_iff.mpr fun i =>
    (c.rules i).equality.eqTrans (c.mapSame i h) (c.mapSame i j)
  eqRepS h t := c.atom.mpr fun i => (c.rules i).equality.eqRepS (c.mapSame i h) (c.mapT i t)
  eqRepP h t := c.atom.mpr fun i => (c.rules i).equality.eqRepP (c.mapSame i h) (c.mapT i t)
  eqRepO h t := c.atom.mpr fun i => (c.rules i).equality.eqRepO (c.mapSame i h) (c.mapT i t)
  eqDiff1 h j := (c.rules c.point).equality.eqDiff1 (c.mapSame c.point h)
    (c.edgeAt c.point j)
  eqDiff2 typ mem seq pair same :=
    (c.rules c.point).equality.eqDiff2 (c.namedAt c.point typ) (c.edgeAt c.point mem)
      (c.mapList c.point seq)
      (pair.map (c.f c.point)) (c.mapSame c.point same)
  eqDiff3 typ mem seq pair same :=
    (c.rules c.point).equality.eqDiff3 (c.namedAt c.point typ) (c.edgeAt c.point mem)
      (c.mapList c.point seq)
      (pair.map (c.f c.point)) (c.mapSame c.point same)

theorem datatypes : Datatypes d m where
  dtType1 ok := c.atom.mpr fun i => by
    simpa only [c.iri] using (c.rules i).datatypes.dtType1 ok
  dtType2 val ok space := c.atom.mpr fun i => by
    simpa only [c.literal,c.iri] using (c.rules i).datatypes.dtType2 val ok space
  dtEq val val' := c.same_iff.mpr fun i => by
    simpa only [c.literal] using (c.rules i).datatypes.dtEq val val'
  dtDiff val val' ne := c.atom.mpr fun i => by
    simpa only [c.literal,c.iri] using (c.rules i).datatypes.dtDiff val val' ne
  dtNotType val ok no t := (c.rules c.point).datatypes.dtNotType val ok no
    (by simpa only [c.literal,c.iri] using c.mapT c.point t)

#print axioms mapSame
#print axioms literal
#print axioms same_iff
#print axioms equality
#print axioms datatypes
end L4Factoidal.OWL.RL.FO.Pullback
