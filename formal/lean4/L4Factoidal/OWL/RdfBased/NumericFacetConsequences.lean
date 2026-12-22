/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.1–4.2 and Table 5.7.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/
OWL 2 Structural Specification (2012), §4.1.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

Table 5.7 as printed permits the top object property at every
position. On a nonempty list this forces the same restriction for
every constraining value. The real-family facets vary with their
bounds. The consequence below concerns descriptions with both links
and a nonempty sequence, even when all resources are literal values.
-/
import L4Factoidal.OWL.RdfBased.FacetConsequences
import L4Factoidal.OWL.RdfBased.DirectMap
import L4Factoidal.OWL.RdfBased.Rdf2004
import L4Factoidal.OWL.NumericRestrictions

namespace L4Factoidal.OWL.RdfBased
open L4Factoidal.RDF VocabularyTables

variable {i : RDF.Interp} {p : Parameters i}

/-- Choosing the same value at every position makes the conjunction
in the conclusion a single test. IF2V already lies inside the base. -/
theorem SemanticTables.top_facet_extension (ht : SemanticTables i p)
    {z d s u : i.idom} {us : List i.idom}
    (base : i.iext (i.iIri owlOnDatatype) z d)
    (decl : i.iext (i.iIri owlWithRestrictions) z s)
    (seq : SeqIs i s (u :: us)) (v x : i.idom) :
    p.facets.IF2V d (i.iIri owlTopObjectProperty) v x ↔ icext i x z := by
  have top := ht.vocabulary.properties.topObjectProperty
  have test := (ht.facets z d s (u :: us) seq base decl
    (fun _ => i.iIri owlTopObjectProperty) (fun _ => v)
    (fun _ => top.1) (fun _ => top.2 _ _)).2 x
  constructor
  · intro ok
    refine test.mpr ⟨?_,fun _ => ok⟩
    obtain ⟨f,_,fs,fx⟩ := ok
    exact p.facets.subset d f v x fs fx
  · exact fun h => (test.mp h).2 0

open DatatypeMaps
variable {A : Type} {ref : Reference A} {m : Map A} {iri : WfIri → Prop}
    {embed : A → i.idom} {t : WfIri} {d : Datatype A}

/-- Recover a restriction test on represented values, even when
several names for the facet denote the same property. -/
theorem DatatypeMaps.RealisesValues.facet_test
    (rv : RealisesValues ref m iri i p embed) (entry : m t = some d)
    {f : WfIri} {v x : A} (hv : d.facet f v) (hx : d.value x) :
    p.facets.IF2V (i.iIri t) (i.iIri f) (embed v) (embed x) ↔ d.restricts f v x := by
  have fs := (rv.space _ _ entry f _).mpr ⟨v,hv,rfl⟩
  rw [p.facets.denotation fs,rv.restrictions _ _ entry _ _ hv]
  constructor
  · rintro ⟨y,ok,eq⟩
    exact rv.faithful _ _ _ _ _ _ entry entry (d.subset _ _ _ hv ok) hx eq ▸ ok
  · exact fun h => ⟨x,h,rfl⟩

namespace NumericFacetConsequences
open DS.Numeric DS.Numeric.RealValue Struct.DL.DatatypeVocabulary

/-- Each real-family datatype admits two ordered values. Positive
and strictly negative integers require different witnesses. -/
theorem two_values (family : RealFamily t.val) :
    ∃ a b, space t a ∧ space t b ∧ a < b := by
  rcases (realFamily_iff t).mp family with h | h | h | h
  · obtain rfl : t = realIRI := Subtype.ext h
    exact ⟨ofRat 0,ofRat 1,space_real _,space_real _,ofRat_lt.mpr (by decide)⟩
  · obtain rfl : t = rationalIRI := Subtype.ext h
    exact ⟨ofRat 0,ofRat 1,(space_rational _).mpr ⟨_,rfl⟩,
      (space_rational _).mpr ⟨_,rfl⟩,ofRat_lt.mpr (by decide)⟩
  · obtain rfl : t = xsdDecimal := Subtype.ext h
    exact ⟨ofRat 0,ofRat 1,integer_subset_decimal (by decide) (integer_mem 0),
      integer_subset_decimal (by decide) (integer_mem 1),ofRat_lt.mpr (by decide)⟩
  · have pair : ∃ z w : Int, inBounds t z ∧ inBounds t w ∧ z < w := by
      rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
      all_goals
        unfold inBounds
        rw [h]
        first
        | exact ⟨0,1,by decide,by decide,by decide⟩
        | exact ⟨1,2,by decide,by decide,by decide⟩
        | exact ⟨-2,-1,by decide,by decide,by decide⟩
    obtain ⟨z,w,hz,hw,lt⟩ := pair
    exact ⟨ofRat ↑z,ofRat ↑w,(integer_space_iff h z).mpr hz,
      (integer_space_iff h w).mpr hw,ofRat_lt.mpr (Rat.intCast_lt_intCast.mpr lt)⟩

private theorem bounds {f : WfIri} (h : Bound f.val) :
    f = minInclusive ∨ f = maxInclusive ∨ f = minExclusive ∨ f = maxExclusive := by
  rcases h with h | h | h | h
  · exact .inl (Subtype.ext h)
  · exact .inr (.inl (Subtype.ext h))
  · exact .inr (.inr (.inl (Subtype.ext h)))
  · exact .inr (.inr (.inr (Subtype.ext h)))

private theorem varying {f : WfIri} (hf : Bound f.val) {a b : RealValue} (lt : a < b)
    (atA : facet f a a ↔ facet f b a) (atB : facet f a b ↔ facet f b b) : False := by
  rcases bounds hf with rfl | rfl | rfl | rfl
  · exact lt.2 ((min_inc _ _).mp (atA.mp ((min_inc _ _).mpr (le_refl _))))
  · exact lt.2 ((max_inc _ _).mp (atB.mpr ((max_inc _ _).mpr (le_refl _))))
  · exact ((min_exc _ _).mp (atB.mp ((min_exc _ _).mpr lt))).2 (le_refl _)
  · exact ((max_exc _ _).mp (atA.mpr ((max_exc _ _).mpr lt))).2 (le_refl _)

/-- A positive control on the concrete numeric map. For each datatype
two admissible bounds give different restrictions for every facet.
This checks the datatype meaning independently of any RDF graph. -/
theorem numeric_thresholds (family : RealFamily t.val) :
    let d := DirectMap.meaning numericMap t
    ∃ a b, d.value a ∧ d.value b ∧ a < b ∧ ∀ f, Bound f.val →
      d.facet f a ∧ d.facet f b ∧ ¬ ∀ x, d.restricts f a x ↔ d.restricts f b x := by
  obtain ⟨a,b,ha,hb,lt⟩ := two_values family
  refine ⟨a,b,agrees.mem ha,agrees.mem hb,lt,?_⟩
  intro f hf
  have fa : facetSpace t f a := ⟨family,hf,.inr ha⟩
  have fb : facetSpace t f b := ⟨family,hf,.inr hb⟩
  refine ⟨agrees.facet_space fa,agrees.facet_space fb,?_⟩
  intro same
  have fixed (x) (hx : space t x) : facet f a x ↔ facet f b x :=
    (and_iff_right hx).symm.trans ((agrees.facet_extension fa x).symm.trans
      ((same x).trans ((agrees.facet_extension fb x).trans (and_iff_right hx))))
  exact varying hf lt (fixed _ ha) (fixed _ hb)

private theorem distinguish {f g : WfIri} (hf : Bound f.val) (hg : Bound g.val)
    {a b : RealValue} (lt : a < b)
    (atA : facet f a a ↔ facet g a a) (atB : facet f a b ↔ facet g a b) : f = g := by
  have no : ¬ a < a := fun h => h.2 (le_refl _)
  have rev : ¬ b < a := fun h => lt.2 h.1
  rcases bounds hf with rfl | rfl | rfl | rfl <;>
    rcases bounds hg with rfl | rfl | rfl | rfl <;> first
    | rfl
    | simp only [min_inc,max_inc,min_exc,max_exc,lt,lt.1,lt.2,no,rev,le_refl,
        iff_true,true_iff] at atA atB

variable {N : DS.DatatypeMap A} {e : RealValue → A}
    (rv : RealisesValues ref m iri i p embed) (entry : m t = some d)
    (agree : d.Agrees (DirectMap.meaning N t)) (laws : Agrees N e)

include rv entry agree laws

/-- The RDF-Based facet extension on any two values in the base
is exactly the corresponding order comparison. -/
theorem bound_test {f : WfIri} (hf : Bound f.val)
    {b x : RealValue} (hb : space t b) (hx : space t x) :
    p.facets.IF2V (i.iIri t) (i.iIri f) (embed (e b)) (embed (e x)) ↔ facet f b x := by
  have fs : facetSpace t f b := ⟨space_name hb,hf,.inr hb⟩
  have hv := (agree.2.2.1 f _).mpr (laws.facet_space fs)
  have val := (agree.1 _).mpr (laws.mem hx)
  exact (rv.facet_test entry hv val).trans ((agree.2.2.2 _ _ hv _).trans
    ((laws.facet_extension fs x).trans (and_iff_right hx)))

/-- No unique name assumption is used. The four bound names must
denote pairwise distinct properties, even with no restriction list. -/
theorem bounds_injective (family : RealFamily t.val) {f g : WfIri}
    (hf : Bound f.val) (hg : Bound g.val) (eq : i.iIri f = i.iIri g) : f = g := by
  obtain ⟨a,b,ha,hb,lt⟩ := two_values family
  have same (x) (hx : space t x) : facet f a x ↔ facet g a x := by
    rw [← bound_test rv entry agree laws hf ha hx,← bound_test rv entry agree laws hg ha hx,eq]
  exact distinguish hf hg lt (same _ ha) (same _ hb)

/-- A nonempty list would make one of the four bounds independent of
the constraining value. Only this datatype's entry is needed. -/
theorem impossible (family : RealFamily t.val) (ht : SemanticTables i p)
    {z s u : i.idom} {us : List i.idom}
    (base : i.iext (i.iIri owlOnDatatype) z (i.iIri t))
    (decl : i.iext (i.iIri owlWithRestrictions) z s)
    (seq : SeqIs i s (u :: us)) : False := by
  obtain ⟨a,b,ha,hb,lt⟩ := two_values family
  obtain ⟨f,alias,ok⟩ := (ht.top_as_facet base decl seq (embed (e a))).2.2
  obtain ⟨v,hv,_⟩ := (rv.space _ _ entry _ _).mp ok
  have fs : N.facetSpace t f v := (agree.2.2.1 f v).mp hv
  rw [(laws.agreement t (laws.name family) family).2.2.1] at fs
  obtain ⟨_,⟨_,hf,_⟩,_⟩ := fs
  have fixed (x) (hx : space t x) (y) (hy : space t y) :
      facet f y x ↔ icext i (embed (e x)) z := by
    rw [← bound_test rv entry agree laws hf hy hx,alias]
    exact ht.top_facet_extension base decl seq _ _
  exact varying hf lt ((fixed _ ha _ ha).trans (fixed _ ha _ hb).symm)
    ((fixed _ hb _ ha).trans (fixed _ hb _ hb).symm)

omit rv entry agree in
/-- An interpretation under either tuple setting, with this numeric
meaning at the chosen reference name. The map may have extra entries. -/
theorem no_nonempty {D : Rdf2004.Specification A} {multiple : Bool}
    {v : Spec2004.Vocabulary} {l : Spec2004.Assignment i}
    (sem : Rdf2004.Interpretation D multiple v l p embed)
    (family : RealFamily t.val) (meaning : D.ref.meaning t = DirectMap.meaning N t)
    {z s u : i.idom} {us : List i.idom}
    (base : i.iext (i.iIri owlOnDatatype) z (i.iIri t))
    (decl : i.iext (i.iIri owlWithRestrictions) z s)
    (seq : SeqIs i s (u :: us)) : False := by
  obtain ⟨d,hd,ag⟩ := D.standard t ((DirectMap.standard_iff t).mp (.inl family))
  rw [meaning] at ag
  exact impossible sem.values hd ag laws family sem.tables base decl seq

end NumericFacetConsequences

#print axioms SemanticTables.top_facet_extension
#print axioms DatatypeMaps.RealisesValues.facet_test
#print axioms NumericFacetConsequences.two_values
#print axioms NumericFacetConsequences.numeric_thresholds
#print axioms NumericFacetConsequences.bounds_injective
#print axioms NumericFacetConsequences.impossible
#print axioms NumericFacetConsequences.no_nonempty
end L4Factoidal.OWL.RdfBased
