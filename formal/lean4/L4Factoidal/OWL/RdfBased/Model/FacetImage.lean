/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.1 and 4.2.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Reconstruct facet spaces and facet-to-value mappings on a supplied
resource domain. A datatype or facet can have several names. The
criterion below states exactly when the prescribed meanings agree
where interpretations identify names or arguments. Table 5.7 is a
separate condition on the property extensions of an interpretation.
-/
import L4Factoidal.OWL.RdfBased.Rdf2004

namespace L4Factoidal.OWL.RdfBased.Model.FacetImage
open L4Factoidal.RDF DatatypeMaps

variable {A : Type}

/-- The image of a set of values in the resource domain. -/
abbrev Image {B : Type} (e : A → B) (s : A → Prop) (y : B) : Prop :=
  ∃ x, s x ∧ e x = y

/-- The value-space equation from RealisesValues. -/
def Values (D : Rdf2004.Specification A) (i : RDF.Interp) (e : A → i.idom) : Prop :=
  ∀ u d, D.map u = some d → ∀ y, icext i y (i.iIri u) ↔ Image e d.value y

/-- Faithfulness on the union of the mapped value spaces. -/
def Faithful (D : Rdf2004.Specification A) (i : RDF.Interp) (e : A → i.idom) : Prop :=
  ∀ u d w k x y, D.map u = some d → D.map w = some k → d.value x → k.value y →
    e x = e y → x = y

/-- Exactly the two facet equations from RealisesValues. The facet
space is indexed by a name. Restrictions are prescribed only at
arguments admitted by that space. -/
structure Exact (D : Rdf2004.Specification A) (i : RDF.Interp) (e : A → i.idom)
    (F : Facets i) : Prop where
  space : ∀ u d, D.map u = some d → ∀ f y,
    F.space (i.iIri u) f y ↔ Image e (d.facet f) y
  restrictions : ∀ u d, D.map u = some d → ∀ f v, d.facet f v → ∀ y,
    F.values (i.iIri u) f (e v) y ↔ Image e (d.restricts f v) y

/-- Identical datatype denotations require the same facet space at
each name. Facet names denoting the same property must agree on
their common admissible arguments. Their domains may differ. -/
structure Compatible (D : Rdf2004.Specification A) (i : RDF.Interp) (e : A → i.idom) : Prop where
  space : ∀ u d w k, D.map u = some d → D.map w = some k → i.iIri u = i.iIri w →
    ∀ f y, Image e (d.facet f) y ↔ Image e (k.facet f) y
  restrictions : ∀ u d w k, D.map u = some d → D.map w = some k → i.iIri u = i.iIri w →
    ∀ f v g x, d.facet f v → k.facet g x → i.iIri f = i.iIri g → e v = e x →
    ∀ y, Image e (d.restricts f v) y ↔ Image e (k.restricts g x) y

variable {D : Rdf2004.Specification A} {i : RDF.Interp} {e : A → i.idom}

theorem Exact.compatible {F : Facets i} (h : Exact D i e F) : Compatible D i e where
  space := by
    intro u d w k hu hw eq f y
    rw [← h.space u d hu,← h.space w k hw,eq]
  restrictions := by
    intro u d w k hu hw eq f v g x hv hx names args y
    have left := (h.space u d hu f (e v)).mpr ⟨v,hv,rfl⟩
    have right := (h.space w k hw g (e x)).mpr ⟨x,hx,rfl⟩
    rw [eq,args] at left
    rw [← h.restrictions u d hu f v hv,← h.restrictions w k hw g x hx,eq,args]
    exact F.coherent _ _ _ _ left right names y

/-! ## Reconstruction by existential images -/

private def space (D : Rdf2004.Specification A) (i : RDF.Interp) (e : A → i.idom)
    (a : i.idom) (f : WfIri) (b : i.idom) : Prop :=
  ∃ u d, D.map u = some d ∧ i.iIri u = a ∧ Image e (d.facet f) b

private def tests (D : Rdf2004.Specification A) (i : RDF.Interp) (e : A → i.idom)
    (a : i.idom) (f : WfIri) (b y : i.idom) : Prop :=
  ∃ u d v, D.map u = some d ∧ i.iIri u = a ∧ d.facet f v ∧ e v = b ∧ Image e (d.restricts f v) y

private theorem reflect (ok : Compatible D i e) {u : WfIri} {d : Datatype A}
    (hu : D.map u = some d) {f g : WfIri} {v : A} (hv : d.facet f v)
    (names : i.iIri f = i.iIri g) {y : i.idom} (hit : tests D i e (i.iIri u) g (e v) y) :
    Image e (d.restricts f v) y := by
  obtain ⟨w,k,x,hw,eq,hx,args,mem⟩ := hit
  exact (ok.restrictions u d w k hu hw eq.symm f v g x hv hx names args.symm y).mpr mem

private theorem transport (ok : Compatible D i e) {a b y : i.idom} {f g : WfIri}
    (admitted : space D i e a f b) (names : i.iIri f = i.iIri g)
    (hit : tests D i e a g b y) : tests D i e a f b y := by
  obtain ⟨u,d,hu,rfl,v,hv,rfl⟩ := admitted
  exact ⟨u,d,v,hu,rfl,hv,rfl,reflect ok hu hv names hit⟩

/-- Only mapped datatype denotations and admissible arguments
contribute to the constructed spaces and tests. -/
def build (values : Values D i e) (ok : Compatible D i e) : Facets i where
  space := space D i e
  values := tests D i e
  subset := by
    rintro a f b y _ ⟨u,d,v,hu,rfl,hv,_,x,hx,rfl⟩
    exact (values u d hu _).mpr ⟨x,d.subset f v x hv hx,rfl⟩
  coherent := by
    intro a f g b hf hg names y
    exact ⟨transport ok hg names.symm,transport ok hf names⟩

theorem exact_build (values : Values D i e) (ok : Compatible D i e) :
    Exact D i e (build values ok) where
  space := by
    intro u d hu f y
    constructor
    · rintro ⟨w,k,hw,eq,mem⟩
      exact (ok.space w k u d hw hu eq f y).mp mem
    · exact fun mem => ⟨u,d,hu,rfl,mem⟩
  restrictions := by
    intro u d hu f v hv y
    exact ⟨reflect ok hu hv rfl,fun mem => ⟨u,d,v,hu,rfl,hv,rfl,mem⟩⟩

/-- Characterisation at fixed value-space extensions. The image
formulation does not require injectivity of the embedding. -/
theorem exists_iff (values : Values D i e) :
    (∃ F : Facets i, Exact D i e F) ↔ Compatible D i e :=
  ⟨fun ⟨_,h⟩ => h.compatible,fun ok => ⟨_,exact_build values ok⟩⟩

/-! ## Sufficient conditions for a model with distinct names -/

def Active (D : Rdf2004.Specification A) (f : WfIri) : Prop :=
  ∃ u d x, D.map u = some d ∧ d.facet f x

/-- A construction can choose distinct denotations separately for
datatype names and for active facet names. There is no requirement
that arbitrary IRIs denote different resources. -/
theorem of_injective (covers : CoversFacets D.map) (faithful : Faithful D i e)
    (datatypes : ∀ u d w k, D.map u = some d → D.map w = some k →
      i.iIri u = i.iIri w → u = w)
    (facets : ∀ f g, Active D f → Active D g → i.iIri f = i.iIri g → f = g) :
    Compatible D i e where
  space := by
    intro u d w k hu hw eq f y
    have := datatypes u d w k hu hw eq
    subst w
    rw [hu] at hw
    cases hw
    exact Iff.rfl
  restrictions := by
    intro u d w k hu hw eq f v g x hv hx names args y
    have datatype := datatypes u d w k hu hw eq
    have facet := facets f g ⟨u,d,v,hu,hv⟩ ⟨w,k,x,hw,hx⟩ names
    obtain ⟨m,j,hm,mv⟩ := covers u d hu f v hv
    obtain ⟨n,l,hn,nx⟩ := covers w k hw g x hx
    have arg := faithful m j n l v x hm hn mv nx args
    subst w
    subst g
    subst x
    rw [hu] at hw
    cases hw
    exact Iff.rfl

#print axioms Exact.compatible
#print axioms exact_build
#print axioms exists_iff
#print axioms of_injective
end L4Factoidal.OWL.RdfBased.Model.FacetImage
