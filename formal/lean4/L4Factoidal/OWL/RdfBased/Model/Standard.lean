/-
Clients of the parameterised OWL 2 RDF-Based interpretation.
Start with the meanings in an external Direct map. Determine the
remaining condition on aliases, then specialise the model existence
criterion to the checked resource graphs. No search or ontology
test is part of the definition of the datatype map.
-/
import L4Factoidal.OWL.RdfBased.Model.NormalForm
import L4Factoidal.OWL.RdfBased.DirectReference
import L4Factoidal.OWL.RdfBased.AliasReduction

namespace L4Factoidal.OWL.RdfBased.Model.Standard
open L4Factoidal.RDF Spec2004 DirectReference SharedRestrictionCheck

variable {A : Type} {N : DS.DatatypeMap A} {i : RDF.Interp} {e : A → i.idom}
    {P : Plain → Prop} (S : Source N) (r : Reading)
    (xml : DS.XmlLiteral.Laws S.xmlSyntax (S.excluded r) N)

local notation "D" => spec S r xml

/-- Compare only the facet tests on a common legal argument at
the *same* base datatype, on the original domain of values. -/
def Coherent (N : DS.DatatypeMap A) (i : RDF.Interp) : Prop :=
  ∀ u f g v, N.facetSpace u f v → N.facetSpace u g v → i.iIri f = i.iIri g →
    ∀ x, N.facetExtension u f v x ↔ N.facetExtension u g v x

include S in
theorem separate (h : ∀ f g, f ∈ VocabularyTables.facetNames → g ∈ VocabularyTables.facetNames →
    i.iIri f = i.iIri g → f = g) : Coherent N i := by
  intro u f g v hf hg eq x
  have mem (q) (p : N.facetSpace u q v) :=
    DirectMap.facet_mem ((S.facets u (N.facet_name p) q).mpr ⟨v,p⟩)
  rw [h f g (mem f hf) (mem g hg) eq]

variable {S r xml}
private theorem reflect (ground : Ground D P i e) {u w : WfIri}
    (hu : N.names u) (hw : N.names w) (eq : i.iIri u = i.iIri w) :
    (DirectMap.meaning N u).Agrees (DirectMap.meaning N w) := by
  have eu := (S.entry (u := u) (a := S.code u)).mpr ⟨hu,rfl⟩
  have ew := (S.entry (u := w) (a := S.code w)).mpr ⟨hw,rfl⟩
  rw [ground.named u _ eu,ground.named w _ ew] at eq
  exact S.coherent u w hu hw (ground.faithful _ _ (.inr ⟨_,_,eu,.inl rfl⟩)
    (.inr ⟨_,_,ew,.inl rfl⟩) eq)

private theorem arg (ground : Ground D P i e) {u w f g : WfIri} {x y : A}
    (hx : N.facetSpace u f x) (hy : N.facetSpace w g y) (eq : e x = e y) : x = y := by
  obtain ⟨a,ha⟩ := S.arguments _ _ _ hx
  obtain ⟨b,hb⟩ := S.arguments _ _ _ hy
  exact Basis.ground_faithful ground a _ b _ x y
    ((mapped S r xml).mpr ⟨N.space_name ha,rfl⟩)
    ((mapped S r xml).mpr ⟨N.space_name hb,rfl⟩) ha hb eq

theorem compatible (ground : Ground D P i e) (coh : Coherent N i) :
    FacetImage.Compatible D i e where
  space := by
    intro u d w k hu hw eq f y
    obtain ⟨nu,rfl⟩ := (mapped S r xml).mp hu
    obtain ⟨nw,rfl⟩ := (mapped S r xml).mp hw
    have same := (reflect ground nu nw eq).2.2.1
    exact exists_congr fun x => and_congr (same f x) Iff.rfl
  restrictions := by
    intro u d w k hu hw eq f v g x hv hx fg vx y
    obtain ⟨nu,rfl⟩ := (mapped S r xml).mp hu
    obtain ⟨nw,rfl⟩ := (mapped S r xml).mp hw
    obtain rfl := arg ground hv hx vx
    have same := reflect ground nu nw eq
    have hg := (same.2.2.1 _ _).mpr hx
    exact exists_congr fun z => and_congr
      ((coh u f g v hv hg fg z).trans (same.2.2.2 g v hg z)) Iff.rfl

theorem coherent (ground : Ground D P i e) (compat : FacetImage.Compatible D i e) :
    Coherent N i := by
  intro u f g v hf hg fg x
  have name := N.facet_name hf
  have hu := (mapped S r xml (u := u) (d := DirectMap.meaning N u)).mpr ⟨name,rfl⟩
  by_cases mem : N.space u x
  case neg => exact iff_of_false (fun h => mem h.1) (fun h => mem h.1)
  have reflectCut (q : WfIri) :
      FacetImage.Image e (N.facetExtension u q v) (e x) ↔ N.facetExtension u q v x := by
    constructor
    · rintro ⟨y,hy,eq⟩
      have eq' := Basis.ground_faithful ground u _ u _ y x hu hu hy.1 mem eq
      exact eq' ▸ hy
    · exact fun hx => ⟨x,hx,rfl⟩
  exact (reflectCut f).symm.trans
    ((compat.restrictions u _ u _ hu hu rfl f v g v hf hg fg rfl _).trans (reflectCut g))

theorem basis (ground : Ground D P i e)
    (values : ∀ u, N.names u → ∀ y, icext i y (i.iIri u) ↔ FacetImage.Image e (N.space u) y)
    (coh : Coherent N i) : Basis D P i e :=
  Basis.standard (standardOnly S r xml) ground (by
    intro u d h
    obtain ⟨name,rfl⟩ := (mapped S r xml).mp h
    exact values u name) (compatible ground coh)

variable (S r xml) (multiple : Bool) {xs ys : List Triple} {plan : AliasSearch.Plan}

/-- One shared condition on the resources, independent of the input
graphs and the results of graph search. -/
def HasBasis : Prop :=
  ∃ (j : RDF.Interp) (m : A → j.idom) (b : Basis D (fun _ => False) j m), b.Laws multiple

theorem consistency (hx : resourceOnly xs = true)
    (valid : (graph2004 xs hx).Valid (D).syntaxRules)
    (absent : xs.all FirstOmission.absent = true) (found : AliasSearch.find xs = some plan) :
    Rdf2004.Consistent D multiple (· = graph2004 xs hx) ↔ HasBasis S r xml multiple :=
  (AliasReduction.consistent_iff (standardOnly S r xml) multiple hx valid absent found).trans
    (Basis.empty_iff (FirstOmission.standard (standardOnly S r xml)))

theorem countermodel (hx : resourceOnly xs = true) (hy : resourceOnly ys = true)
    (valid : (graph2004 xs hx).Valid (D).syntaxRules)
    (conflict : FirstOmission.check xs ys = true) (found : AliasSearch.find xs = some plan) :
    (¬ Rdf2004.Entails D multiple (· = graph2004 xs hx) (· = graph2004 ys hy)) ↔
      HasBasis S r xml multiple :=
  (AliasReduction.nonentailment_iff (standardOnly S r xml) multiple hx hy valid conflict found).trans
    (Basis.empty_iff (FirstOmission.standard (standardOnly S r xml)))

#print axioms separate
#print axioms compatible
#print axioms coherent
#print axioms basis
#print axioms consistency
#print axioms countermodel
end L4Factoidal.OWL.RdfBased.Model.Standard
