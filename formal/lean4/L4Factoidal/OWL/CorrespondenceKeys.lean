/-
OWL 2 Direct Semantics (2012), §2.3.5 Table 9.
OWL 2 RDF-Based Semantics (2012), §5.14 Table 5.14.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Compare HasKey and owl:hasKey in fixed interpretations. Each object
property expression, including an inverse, is paired with its RDF
denotation. Data properties use their IRI denotations. The comparison
assumes a sequence reading and does not construct one.
-/
import L4Factoidal.OWL.CorrespondenceClasses

namespace L4Factoidal.OWL.Correspondence.Keys
open L4Factoidal.RDF Struct RdfBased RL

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {i : RDF.Interp} {params : Parameters i}
    {e : Obj → i.idom} {f : Data → i.idom} {c : ClassExpr} {z s : i.idom}
    {os : List (ObjPropExpr × i.idom)} {ds : List WfIri}

/-- RDF-Based to Direct.
Says: the RDF key implies the Direct key if the named objects embed
injectively, class membership is preserved, and the key edges on the
objects and data in question are preserved.
Does not say: the data map is injective, all RDF successors lie in the
images, or the two interpretations exist for every document. -/
theorem direct_of_rdf (h : SemanticTables i params)
    (seq : SeqIs i s (os.map Prod.snd ++ ds.map i.iIri))
    (inj : ∀ x y, I.isNamed x → I.isNamed y → e x = e y → x = y)
    (cls : ∀ x, I.isNamed x → I.expr c x → icext i (e x) z)
    (obj : ∀ k ∈ os, ∀ x w, I.isNamed x → I.isNamed w → I.op k.1 x w → i.iext k.2 (e x) (e w))
    (data : ∀ d ∈ ds, ∀ x w, I.isNamed x → I.dp d x w → i.iext (i.iIri d) (e x) (f w))
    (key : i.iext (i.iIri owlHasKey) z s) : I.key c (os.map Prod.fst) ds := by
  have unique := (keyCondition_iff ..).mp (((h.properties.hasKey _ _ _ seq).mp key).2.2)
  intro x y cx nx cy ny objects values
  apply inj x y nx ny
  apply unique _ _ (cls x nx cx) (cls y ny cy)
  intro p hp
  rcases List.mem_append.mp hp with left | right
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp left
    obtain ⟨w,xw,yw,nw⟩ := objects k.1 (List.mem_map_of_mem hk)
    exact ⟨e w,obj k hk x w nx nw xw,obj k hk y w ny nw yw⟩
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp right
    obtain ⟨w,xw,yw⟩ := values d hd
    exact ⟨f w,data d hd x w nx xw,data d hd y w ny yw⟩

/-- The RDF comparisons visible to Table 9. Both subjects must have
NAMED preimages. Each object position needs some common value with a
NAMED preimage, even if other common values are anonymous. A common
data value needs only a preimage in the data domain. -/
def Covered (I : DS.Interpretation v Obj Data) (i : RDF.Interp)
    (e : Obj → i.idom) (f : Data → i.idom)
    (os : List (ObjPropExpr × i.idom)) (ds : List WfIri) (x y : i.idom) : Prop :=
  (∃ a, I.isNamed a ∧ e a = x) ∧ (∃ b, I.isNamed b ∧ e b = y) ∧
  (∀ k ∈ os, ∃ w, I.isNamed w ∧ i.iext k.2 x (e w) ∧ i.iext k.2 y (e w)) ∧
  (∀ d ∈ ds, ∃ w, i.iext (i.iIri d) x (f w) ∧ i.iext (i.iIri d) y (f w))

/-- Local converse.
Says: with agreement on the indicated pairs, RDF key membership is
exactly the RDF typing obligations, the Direct key, and uniqueness
for the remaining RDF comparisons.
Does not say: every pair with shared RDF values is covered, or an
uncovered comparison must violate the key. -/
theorem hasKey_iff (h : SemanticTables i params)
    (seq : SeqIs i s (os.map Prod.snd ++ ds.map i.iIri))
    (inj : ∀ x y, I.isNamed x → I.isNamed y → e x = e y → x = y)
    (cls : ∀ x, I.isNamed x → (I.expr c x ↔ icext i (e x) z))
    (obj : ∀ k ∈ os, ∀ x w, I.isNamed x → I.isNamed w → (I.op k.1 x w ↔ i.iext k.2 (e x) (e w)))
    (data : ∀ d ∈ ds, ∀ x w, I.isNamed x → (I.dp d x w ↔ i.iext (i.iIri d) (e x) (f w))) :
    i.iext (i.iIri owlHasKey) z s ↔
      icext i z (i.iIri RDFS.rdfsClass) ∧
      (∀ p ∈ os.map Prod.snd ++ ds.map i.iIri, icext i p (i.iIri RDFS.rdfProperty)) ∧
      I.key c (os.map Prod.fst) ds ∧
      ∀ x y, icext i x z → icext i y z →
        (∀ p ∈ os.map Prod.snd ++ ds.map i.iIri, ∃ w, i.iext p x w ∧ i.iext p y w) →
        ¬ Covered I i e f os ds x y → x = y := by
  constructor
  · intro key
    obtain ⟨classType,propertyTypes,unique⟩ := (h.properties.hasKey _ _ _ seq).mp key
    refine ⟨classType,propertyTypes,?_,fun x y cx cy all _ =>
      (keyCondition_iff ..).mp unique x y cx cy all⟩
    exact direct_of_rdf (f := f) h seq inj (fun x nx => (cls x nx).mp)
      (fun k hk x w nx nw => (obj k hk x w nx nw).mp)
      (fun d hd x w nx => (data d hd x w nx).mp) key
  · rintro ⟨classType,propertyTypes,direct,rest⟩
    refine (h.properties.hasKey _ _ _ seq).mpr
      ⟨classType,propertyTypes,(keyCondition_iff ..).mpr ?_⟩
    intro x y cx cy all
    by_cases covered : Covered I i e f os ds x y
    · obtain ⟨⟨a,na,rfl⟩,⟨b,nb,rfl⟩,objects,values⟩ := covered
      apply congrArg e
      apply direct a b ((cls a na).mpr cx) na ((cls b nb).mpr cy) nb
      · intro p hp
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
        obtain ⟨w,nw,aw,bw⟩ := objects k hk
        exact ⟨w,(obj k hk a w na nw).mpr aw,(obj k hk b w nb nw).mpr bw,nw⟩
      · intro d hd
        obtain ⟨w,aw,bw⟩ := values d hd
        exact ⟨w,(data d hd a w na).mpr aw,(data d hd b w nb).mpr bw⟩
    · exact rest x y cx cy all covered

#print axioms direct_of_rdf
#print axioms hasKey_iff
end L4Factoidal.OWL.Correspondence.Keys
