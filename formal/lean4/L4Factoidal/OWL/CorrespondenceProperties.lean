/-
OWL 2 Direct Semantics (2012), §2.3.2, Table 6.
OWL 2 RDF-Based Semantics (2012), Tables 5.8 and 5.11.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Each step of a path starting at an embedded object stays inside the
object image. Consequently pairwise agreement on the superproperty
suffices, even when it has other successors. Subjects outside the
image require a separate inclusion test.
-/
import L4Factoidal.OWL.CorrespondenceClasses

namespace L4Factoidal.OWL.Correspondence
open L4Factoidal.RDF Struct RdfBased RL

/-- Inclusion criterion.
Says: exact successor images for the smaller relation and pairwise
agreement for the larger relation reduce global inclusion to two tests.
Does not say: the larger relation has only embedded targets. -/
theorem Image.inclusion_iff {α β γ : Type} {e : α → β} (f : γ → β)
    {P R : α → γ → Prop} {Q S : β → β → Prop}
    (left : ∀ x, Image f (P x) (Q (e x))) (right : ∀ x y, R x y ↔ S (e x) (f y)) :
    (∀ z w, Q z w → S z w) ↔
      (∀ x y, P x y → R x y) ∧ Outside e (fun z => ∀ w, Q z w → S z w) := by
  rw [forall_iff e]
  exact and_congr (forall_congr' fun x => ((left x).all_iff (right x)).symm) Iff.rfl

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {i : RDF.Interp} {e : Obj → i.idom}
    {params : Parameters i} {r t : ObjPropExpr} {p q s : i.idom}
    {xs : List (ObjPropExpr × i.idom)}

/-- Composition.
Says: at an embedded subject, the RDF endpoints of an ordered path are
exactly the images of the corresponding Direct endpoints. The empty
suffix is the identity and repeated steps retain their positions.
Does not say: the empty sequence is a legal structural chain. -/
theorem chain_image (steps : ∀ a ∈ xs, Role I i e a.1 a.2) (x : Obj) :
    Image e (I.chain (xs.map Prod.fst) x) (PropertyPath i (xs.map Prod.snd) (e x)) := by
  induction xs generalizing x with
  | nil => intro z; simp [DS.Interpretation.chain,PropertyPath]
  | cons a more ih =>
    have head := steps a (List.mem_cons_self ..)
    have tail := ih (fun b h => steps b (List.mem_cons_of_mem _ h))
    intro z
    simp only [List.map_cons,DS.Interpretation.chain,PropertyPath]
    constructor
    · rintro ⟨m,edge,path⟩
      obtain ⟨y,first,rfl⟩ := (head x m).mp edge
      obtain ⟨w,later,eq⟩ := (tail y z).mp path
      exact ⟨w,⟨y,first,later⟩,eq⟩
    · rintro ⟨w,⟨y,first,later⟩,rfl⟩
      exact ⟨e y,(head x _).mpr ⟨y,first,rfl⟩,(tail y _).mpr ⟨w,later,rfl⟩⟩

/-- Single subproperty.
Says: the RDF edge requires exactly the two property types, the Direct
axiom and the remaining inclusion at subjects outside the image.
Does not say: the Direct axiom alone entails the RDF edge. -/
theorem Role.subproperty_iff (sub : Role I i e r p)
    (sup : ∀ x y, I.op t x y ↔ i.iext q (e x) (e y)) (h : SemanticTables i params)
    (ann : List Annotation) :
    i.iext (i.iIri rdfsSubPropertyOf) p q ↔
      icext i p (i.iIri RDFS.rdfProperty) ∧ icext i q (i.iIri RDFS.rdfProperty) ∧
      I.holds (.subObjectPropertyOf ann (.single r) t) ∧
      Outside e (fun z => ∀ w, i.iext p z w → i.iext q z w) := by
  rw [h.relations.subPropertyOf,I.holds_sub_single]
  exact and_congr Iff.rfl (and_congr Iff.rfl (Image.inclusion_iff e sub sup))

/-- Property chain.
Says: for the supplied sequence reading the RDF edge is equivalent to
property typing, the Direct chain condition and inclusion at every
subject outside the image.
Does not say: the sequence has a unique reading or meets the separate
structural requirement of at least two chain positions. -/
theorem chain_iff (steps : ∀ a ∈ xs, Role I i e a.1 a.2)
    (seq : SeqIs i s (xs.map Prod.snd))
    (sup : ∀ x y, I.op t x y ↔ i.iext q (e x) (e y)) (h : SemanticTables i params)
    (ann : List Annotation) :
    i.iext (i.iIri owlPropertyChainAxiom) q s ↔
      icext i q (i.iIri RDFS.rdfProperty) ∧
      (∀ p ∈ xs.map Prod.snd, icext i p (i.iIri RDFS.rdfProperty)) ∧
      I.holds (.subObjectPropertyOf ann (.chain (xs.map Prod.fst)) t) ∧
      Outside e (fun z => ∀ w, PropertyPath i (xs.map Prod.snd) z w → i.iext q z w) := by
  rw [h.properties.chain _ _ _ seq,DS.Interpretation.holds,Structural.subOperands]
  exact and_congr Iff.rfl (and_congr Iff.rfl (Image.inclusion_iff e (chain_image steps) sup))

#print axioms Image.inclusion_iff
#print axioms chain_image
#print axioms Role.subproperty_iff
#print axioms chain_iff
end L4Factoidal.OWL.Correspondence
