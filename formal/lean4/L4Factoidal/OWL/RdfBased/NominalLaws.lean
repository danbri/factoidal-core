/-
OWL 2 RDF-Based Semantics (2012), Tables 5.4–5.5, 5.8–5.9 and 5.13.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Properties with self edges on every element of an enumerated range.
No distinctness of list positions or existence of additional classes,
restrictions or sequences is assumed.
-/
import L4Factoidal.OWL.RdfBased.OneOfLaws

namespace L4Factoidal.OWL.RdfBased.NominalLaws
open L4Factoidal.RDF RL OneOfLaws

variable {i : RDF.Interp} {p : Parameters i}
  {q c a b s u v x : i.idom} {es : List i.idom}

/-- An upper bound on the second argument of the property, with
the diagonal pairs witnessed throughout the bound. -/
structure OnRange (i : RDF.Interp) (q : i.idom) (es : List i.idom) : Prop where
  typed : icext i q (i.iIri RDFS.rdfProperty)
  bounded : ∀ x y, i.iext q x y → y ∈ es
  loops : ∀ x ∈ es, i.iext q x x

theorem on_range (h : SemanticTables i p) (enum : Enumeration i c es)
    (rng : i.iext (i.iIri rdfsRange) q c) (loops : ∀ x ∈ es, i.iext q x x) :
    OnRange i q es := by
  obtain ⟨prop,_,bounded⟩ := (h.relations.range q c).mp rng
  exact ⟨prop,fun x y edge => (enum.member y).mp (bounded x y edge),loops⟩

theorem pair (h : SemanticTables i p) (rng : i.iext (i.iIri rdfsRange) q c)
    (edge : i.iext (i.iIri owlOneOf) c s) (seq : SeqIs i s [u,v])
    (left : i.iext q u u) (right : i.iext q v v) : OnRange i q [u,v] := by
  apply on_range h (enumeration h.boolean seq edge) rng
  intro y mem
  rcases List.mem_cons.mp mem with rfl | rest
  · exact left
  · cases List.mem_singleton.mp rest
    exact right

namespace OnRange

/-- Inverse functionality makes the subject of any edge coincide
with the subject of the self edge on its object. -/
theorem diagonal (r : OnRange i q es) (h : PropertyTables i)
    (inv : icext i q (i.iIri owlInverseFunctionalProperty)) :
    ∀ x y, i.iext q x y → x = y :=
  fun x y edge => ((h.inverseFunctional q).mp inv).2 x y y edge
    (r.loops y (r.bounded x y edge))

theorem symmetric (r : OnRange i q es) (h : PropertyTables i)
    (inv : icext i q (i.iIri owlInverseFunctionalProperty)) :
    icext i q (i.iIri owlSymmetricProperty) := by
  apply (h.symmetric q).mpr
  refine ⟨r.typed,fun x y edge => ?_⟩
  rw [r.diagonal h inv x y edge]
  exact r.loops y (r.bounded x y edge)

/-- A larger enumeration is a domain when the corresponding
class resource already exists. -/
theorem domain (r : OnRange i q es) (h : SemanticTables i p)
    (inv : icext i q (i.iIri owlInverseFunctionalProperty))
    {ys : List i.idom} (other : Enumeration i c ys) (inc : es ⊆ ys) :
    i.iext (i.iIri rdfsDomain) q c := by
  apply (h.relations.domain q c).mpr
  refine ⟨r.typed,other.typed,fun x y edge => ?_⟩
  rw [r.diagonal h.properties inv x y edge]
  exact (other.member y).mpr (inc (r.bounded x y edge))

/-- In a symmetric path x–y–z, all three vertices lie in the pair.
One of x=y, y=z or x=z holds. In the last case the self edge is
needed. The argument does not generalise to three distinct values. -/
theorem transitive (r : OnRange i q [u,v]) (h : PropertyTables i)
    (sym : icext i q (i.iIri owlSymmetricProperty)) :
    icext i q (i.iIri owlTransitiveProperty) := by
  apply (h.transitive q).mpr
  refine ⟨r.typed,fun x y z xy yz => ?_⟩
  have hx := r.bounded y x (((h.symmetric q).mp sym).2 x y xy)
  have hy := r.bounded x y xy
  have hz := r.bounded y z yz
  have xx := r.loops x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy hz
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    assumption

end OnRange

/-- Table 5.9 gives exhaustiveness of a disjoint union. Every
alternative except the target has to be excluded. -/
theorem select (h : RelationTables i) (seq : SeqIs i s es)
    (edge : i.iext (i.iIri VocabularyTables.owlDisjointUnionOf) c s)
    (mem : icext i x c) (only : ∀ d ∈ es, icext i x d → d = a) : icext i x a := by
  obtain ⟨d,hd,member⟩ := (((h.disjointUnionOf c s es seq).mp edge).2.2 x).mp mem
  exact only d hd member ▸ member

/-- For two alternatives, membership in the complement of one
excludes that alternative in every model. -/
theorem select_pair (h : SemanticTables i p) (seq : SeqIs i s [u,v])
    (edge : i.iext (i.iIri VocabularyTables.owlDisjointUnionOf) c s)
    (mem : icext i x c) (comp : i.iext (i.iIri owlComplementOf) b a)
    (outside : icext i x b) : (a = v → icext i x u) ∧ (a = u → icext i x v) := by
  have neg := (((h.boolean.complementOf b a).mp comp).2.2 x).mp outside
  constructor
  · intro eq
    apply select h.relations seq edge mem
    intro d hd member
    rcases List.mem_cons.mp hd with rfl | rest
    · rfl
    · exact (neg ((List.mem_singleton.mp rest).trans eq.symm ▸ member)).elim
  · intro eq
    apply select h.relations seq edge mem
    intro d hd member
    rcases List.mem_cons.mp hd with rfl | rest
    · exact (neg (eq.symm ▸ member)).elim
    · exact List.mem_singleton.mp rest

#print axioms pair
#print axioms OnRange.diagonal
#print axioms OnRange.symmetric
#print axioms OnRange.domain
#print axioms OnRange.transitive
#print axioms select_pair
end L4Factoidal.OWL.RdfBased.NominalLaws
