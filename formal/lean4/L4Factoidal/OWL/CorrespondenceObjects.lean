/-
OWL 2 Direct Semantics (2012), §2.2.3 Table 4.
OWL 2 RDF-Based Semantics (2012), Tables 5.4–5.7 and 5.12.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Local comparison of a structural class expression with a resource
carrying the corresponding OWL descriptions. Use the same two
interpretations and the same object embedding at every depth.
This is a relation on denotations. It makes no existence claim for
a syntactic mapping, an RDF list or a satisfying interpretation.
-/
import L4Factoidal.OWL.CorrespondenceData

namespace L4Factoidal.OWL.Correspondence
open L4Factoidal.RDF Struct RdfBased RL RdfBased.RestrictionTables

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    (I : DS.Interpretation v Obj Data) (i : RDF.Interp) (e : Obj → i.idom)
    (params : Parameters i) (values : Option (ValueEmbedding Data i))

/-- A finite derivation follows one reading of each compound expression.
Extra edges and other readings may coexist in the same interpretation.
The individual positions use the images of Direct denotations, so
agreement on the individuals in these positions is explicit.
Structural identity allows any presentation of the operand sets.
With no value embedding only object expressions are available.
With one, all nested data restrictions use that same embedding. -/
inductive Aligned : ClassExpr → i.idom → Prop where
  | structural {z : i.idom} {a b : ClassExpr}
      (same : Structural.classId a = Structural.classId b) (part : Aligned a z) :
      Aligned b z
  | data {z : i.idom} {c : ClassExpr} {d : ValueEmbedding Data i}
      (uses : values = some d) (part : DataAligned I i e d params c z) : Aligned c z
  | named (u : WfIri) (agree : ∀ x, I.cls u x ↔ icext i (e x) (i.iIri u)) :
      Aligned (.cls u) (i.iIri u)
  | inter {z s : i.idom} (xs : List (ClassExpr × i.idom))
      (edge : i.iext (i.iIri owlIntersectionOf) z s)
      (seq : SeqIs i s (xs.map Prod.snd))
      (parts : ∀ a ∈ xs, Aligned a.1 a.2) :
      Aligned (.intersection (xs.map Prod.fst)) z
  | union {z s : i.idom} (xs : List (ClassExpr × i.idom))
      (edge : i.iext (i.iIri owlUnionOf) z s)
      (seq : SeqIs i s (xs.map Prod.snd))
      (parts : ∀ a ∈ xs, Aligned a.1 a.2) :
      Aligned (.union (xs.map Prod.fst)) z
  | complement {z f : i.idom} {c : ClassExpr}
      (edge : i.iext (i.iIri owlComplementOf) z f) (part : Aligned c f) :
      Aligned (.complement c) z
  | one {z s : i.idom} (as : List Individual)
      (edge : i.iext (i.iIri owlOneOf) z s) (seq : SeqIs i s (as.map (e ∘ I.individual))) :
      Aligned (.oneOf as) z
  | someValues {z p f : i.idom} {r : ObjPropExpr} {c : ClassExpr}
      (onP : i.iext (i.iIri owlOnProperty) z p) (role : Role I i e r p)
      (edge : i.iext (i.iIri owlSomeValuesFrom) z f) (part : Aligned c f) :
      Aligned (.someValuesFrom r c) z
  | allValues {z p f : i.idom} {r : ObjPropExpr} {c : ClassExpr}
      (onP : i.iext (i.iIri owlOnProperty) z p) (role : Role I i e r p)
      (edge : i.iext (i.iIri owlAllValuesFrom) z f) (part : Aligned c f) :
      Aligned (.allValuesFrom r c) z
  | value {z p : i.idom} {r : ObjPropExpr} (a : Individual)
      (onP : i.iext (i.iIri owlOnProperty) z p)
      (agree : ∀ x y, I.op r x y ↔ i.iext p (e x) (e y))
      (edge : i.iext (i.iIri owlHasValue) z (e (I.individual a))) :
      Aligned (.hasValue r a) z
  | self {z p t : i.idom} {r : ObjPropExpr}
      (onP : i.iext (i.iIri owlOnProperty) z p)
      (agree : ∀ x y, I.op r x y ↔ i.iext p (e x) (e y))
      (edge : i.iext (i.iIri owlHasSelf) z t) :
      Aligned (.hasSelf r) z
  | cardinality {z p : i.idom} {r : ObjPropExpr} (b : Bound) (n : Nat)
      (onP : i.iext (i.iIri owlOnProperty) z p) (role : Role I i e r p)
      (edge : i.iext (i.iIri b.predicate) z (params.numbers.value n)) :
      Aligned (counted b n r none) z
  | qualified {z p f : i.idom} {r : ObjPropExpr} {c : ClassExpr} (b : Bound) (n : Nat)
      (onP : i.iext (i.iIri owlOnProperty) z p) (role : Role I i e r p)
      (edge : i.iext (i.iIri b.qualified) z (params.numbers.value n))
      (onC : i.iext (i.iIri owlOnClass) z f) (part : Aligned c f) :
      Aligned (counted b n r (some c)) z

variable {I i e params values}

/-- Local denotation theorem.
Says: Along an injective embedding with the indicated atomic
agreements and complete successor images, every aligned class
expression has the Direct extension on the embedded objects.
Does not say: all RDF resources come from Direct objects, every
description has a model, or every Direct entailment transfers. -/
theorem Aligned.extension {c : ClassExpr} {z : i.idom}
    (a : Aligned I i e params values c z) (inj : ∀ x y, e x = e y → x = y)
    (h : SemanticTables i params) (x : Obj) : I.expr c x ↔ icext i (e x) z := by
  induction a generalizing x with
  | structural same part ih => rw [← I.expr_congr same]; exact ih x
  | data _ part => exact part.extension h x
  | named u agree => rw [DS.Interpretation.expr]; exact agree x
  | inter xs edge seq parts ih =>
    rw [DS.Interpretation.expr,((h.boolean.intersectionOf _ _ _ seq).mp edge).2.2]
    constructor
    · intro all y hy
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
      exact (ih p hp x).mp (all _ (List.mem_map_of_mem hp))
    · intro all y hy
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
      exact (ih p hp x).mpr (all _ (List.mem_map_of_mem hp))
  | union xs edge seq parts ih =>
    rw [DS.Interpretation.expr,((h.boolean.unionOf _ _ _ seq).mp edge).2.2]
    constructor
    · rintro ⟨y,hy,mem⟩
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
      exact ⟨_,List.mem_map_of_mem hp,(ih p hp x).mp mem⟩
    · rintro ⟨y,hy,mem⟩
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
      exact ⟨_,List.mem_map_of_mem hp,(ih p hp x).mpr mem⟩
  | complement edge part ih =>
    rw [DS.Interpretation.expr,((h.boolean.complementOf _ _).mp edge).2.2]
    exact not_congr (ih x)
  | one as edge seq =>
    rw [DS.Interpretation.expr,((h.boolean.oneOf _ _ _ seq).mp edge).2,List.mem_map]
    exact exists_congr fun a => and_congr_right fun _ => ⟨congrArg e,inj _ _⟩
  | someValues onP role edge part ih =>
    rw [DS.Interpretation.expr,h.restrictions.someValues _ _ _ edge onP]
    exact (role x).some_iff ih
  | allValues onP role edge part ih =>
    rw [DS.Interpretation.expr,h.restrictions.allValues _ _ _ edge onP]
    exact (role x).all_iff ih
  | value a onP agree edge =>
    rw [DS.Interpretation.expr,h.restrictions.hasValue _ _ _ edge onP]
    exact agree x _
  | self onP agree edge =>
    rw [DS.Interpretation.expr,h.restrictions.hasSelf _ _ _ edge onP]
    exact agree x _
  | cardinality b n onP role edge =>
    rw [counted_iff,h.restrictions.cardinality b _ _ _ edge onP]
    simpa using (role x).holds inj b n
  | qualified b n onP role edge onC part ih =>
    rw [counted_iff,h.restrictions.onClass b _ _ _ _ edge onP onC]
    simpa using ((role x).filter ih).holds inj b n

#print axioms Aligned.extension
end L4Factoidal.OWL.Correspondence
