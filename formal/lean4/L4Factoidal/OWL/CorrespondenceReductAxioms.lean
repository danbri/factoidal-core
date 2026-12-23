/-
OWL 2 Direct Semantics (2012), Tables 5, 6 and 9.
OWL 2 RDF-Based Semantics (2012), Tables 5.1, 5.8, 5.11 and 5.14.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Applications to the interpretation with object domain IR, NAMED = IR
and a copy of LV as data domain. Keep RDF typing separate from the
Direct axioms and take a reading of each sequence as a hypothesis.
-/
import L4Factoidal.OWL.CorrespondenceReduct
import L4Factoidal.OWL.CorrespondenceClasses
import L4Factoidal.OWL.CorrespondenceKeys
import L4Factoidal.OWL.CorrespondenceProperties

namespace L4Factoidal.OWL.Correspondence
open L4Factoidal.RDF Struct RdfBased RL

variable {V : Type} {D : DS.DatatypeMap V} {i : RDF.Interp}
    {v : Spec2004.Vocabulary} {l : Spec2004.Assignment i}
    {params : Parameters i} {embed : V → i.idom} {multiple : Bool}
    (S : DirectReference.Source D) (r : Spec2004.Reading)
    (xml : DS.XmlLiteral.Laws S.xmlSyntax (S.excluded r) D)
    (sem : Rdf2004.Interpretation (DirectReference.spec S r xml) multiple v l params embed)
    (voc : DS.Vocabulary D) (anon : String → i.idom)

local notation "J" => reduct S r xml sem voc anon

variable {values : Option (ValueEmbedding (LiteralDomain i) i)}
    {c d : ClassExpr} {z w s q : i.idom}
    {os : List (ObjPropExpr × i.idom)} {ds : List WfIri}

/-- Coverage of mixed keys.
Says: both subjects and every object witness are NAMED. The range
condition for a data property puts each of its shared values in LV.
Does not say: these shared values force the two subjects to be equal. -/
theorem reduct_key_covered {x y : i.idom}
    (typed : ∀ u ∈ ds, icext i (i.iIri u) (i.iIri owlDatatypeProperty))
    (shared : ∀ p ∈ os.map Prod.snd ++ ds.map i.iIri, ∃ a, i.iext p x a ∧ i.iext p y a) :
    Keys.Covered J i id Subtype.val os ds x y := by
  refine ⟨⟨x,True.intro,rfl⟩,⟨y,True.intro,rfl⟩,?_,?_⟩
  · intro k hk
    obtain ⟨a,xa,ya⟩ := shared k.2 (List.mem_append_left _ (List.mem_map_of_mem hk))
    exact ⟨a,True.intro,xa,ya⟩
  · intro u hu
    obtain ⟨a,xa,ya⟩ := shared (i.iIri u) (List.mem_append_right _ (List.mem_map_of_mem hu))
    have lv := (sem.tables.vocabulary.parts.dataProperty _ (typed u hu)).2 x a xa
    exact ⟨⟨a,lv⟩,xa,ya⟩

/-- Mixed object and data key.
Says: in the reduct, for an aligned class, matching object roles and
typed data properties, the RDF key edge amounts to the Direct axiom
and the remaining RDF types.
Does not say: choosing a smaller NAMED set preserves this equivalence. -/
theorem reduct_hasKey_iff (cls : Aligned J i id params values c z)
    (seq : SeqIs i s (os.map Prod.snd ++ ds.map i.iIri))
    (obj : ∀ k ∈ os, ∀ x y, (J).op k.1 x y ↔ i.iext k.2 x y)
    (typed : ∀ u ∈ ds, icext i (i.iIri u) (i.iIri owlDatatypeProperty))
    (ann : List Annotation) :
    i.iext (i.iIri owlHasKey) z s ↔
      icext i z (i.iIri RDFS.rdfsClass) ∧
      (∀ k ∈ os, icext i k.2 (i.iIri RDFS.rdfProperty)) ∧
      (J).holds (.hasKey ann c (os.map Prod.fst) ds) := by
  have key := Keys.hasKey_iff (I := J) (e := id) (f := Subtype.val) (c := c) (z := z)
    (os := os) (ds := ds) sem.tables seq (fun _ _ _ _ eq => eq)
    (fun x _ => cls.extension (fun _ _ eq => eq) sem.tables x)
    (fun k hk x y _ _ => obj k hk x y)
    (fun _ _ _ _ _ => Iff.rfl)
  rw [key]
  constructor
  · rintro ⟨ct,pt,k,_⟩
    exact ⟨ct,fun a ha => pt _ (List.mem_append_left _ (List.mem_map_of_mem ha)),k⟩
  · rintro ⟨ct,pt,k⟩
    refine ⟨ct,?_,k,?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with left | right
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp left
        exact pt _ ha
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp right
        exact (sem.tables.vocabulary.parts.dataProperty _ (typed u hu)).1
    · intro x y _ _ shared missing
      exact (missing (reduct_key_covered S r xml sem voc anon (os := os) typed shared)).elim

private theorem outside_id {α : Type} (P : α → Prop) : Outside id P :=
  fun z missing => (missing ⟨z,rfl⟩).elim

/-- Property chains.
Says: agreement on pairs suffices for the reduct, since each intermediate
point and every subject is a Direct object.
Does not say: the chain satisfies the structural arity or DL restrictions. -/
theorem reduct_chain_iff {t : ObjPropExpr}
    (obj : ∀ k ∈ os, ∀ x y, (J).op k.1 x y ↔ i.iext k.2 x y)
    (seq : SeqIs i s (os.map Prod.snd))
    (sup : ∀ x y, (J).op t x y ↔ i.iext q x y) (ann : List Annotation) :
    i.iext (i.iIri owlPropertyChainAxiom) q s ↔
      icext i q (i.iIri RDFS.rdfProperty) ∧
      (∀ p ∈ os.map Prod.snd, icext i p (i.iIri RDFS.rdfProperty)) ∧
      (J).holds (.subObjectPropertyOf ann (.chain (os.map Prod.fst)) t) := by
  have steps : ∀ k ∈ os, Role J i id k.1 k.2 := by
    intro k hk
    exact (role_iff J i id (fun _ _ eq => eq) k.1 k.2).mpr
      ⟨obj k hk,fun _ z _ => ⟨z,rfl⟩⟩
  rw [chain_iff steps seq sup sem.tables ann,and_iff_left (outside_id _)]

/-- Subclasses.
Says: for two aligned expressions the RDF edge is equivalent to both
class types and the Direct subclass axiom over the reduct.
Does not say: the expressions' RDF denotations have these types automatically. -/
theorem reduct_subclass_iff (left : Aligned J i id params values c z)
    (right : Aligned J i id params values d w) (ann : List Annotation) :
    i.iext (i.iIri rdfsSubClassOf) z w ↔
      icext i z (i.iIri RDFS.rdfsClass) ∧ icext i w (i.iIri RDFS.rdfsClass) ∧
      (J).holds (.subClassOf ann c d) := by
  rw [left.subclass_iff right (fun _ _ eq => eq) sem.tables ann,and_iff_left (outside_id _)]

#print axioms reduct_key_covered
#print axioms reduct_hasKey_iff
#print axioms reduct_chain_iff
#print axioms reduct_subclass_iff
end L4Factoidal.OWL.Correspondence
