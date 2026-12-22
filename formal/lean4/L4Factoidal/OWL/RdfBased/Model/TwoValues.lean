/-
OWL 2 Structural Specification (2012), §§4.1–4.8.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Datatype_Maps

Witnesses for the value spaces used by the expanded resource model.
The map fixes the identity of values. The only external nonemptiness
condition used here is the existence of two distinct legal XML forms.
-/
import L4Factoidal.OWL.RdfBased.JointDatatypes
import L4Factoidal.OWL.RdfBased.NumericFacetConsequences

namespace L4Factoidal.OWL.RdfBased.Model.Expanded
open L4Factoidal.RDF DS JointDatatypes Struct.DL.DatatypeVocabulary

private def HasTwo {A : Type} (D : DatatypeMap A) (u : WfIri) : Prop :=
  ∃ x y, D.space u x ∧ D.space u y ∧ x ≠ y

variable {A : Type} {D : DatatypeMap A} {u : WfIri}

private theorem numbers {e : Numeric.RealValue → A} (laws : Numeric.Agrees D e)
    (family : RealFamily u.val) : HasTwo D u := by
  obtain ⟨x,y,hx,hy,lt⟩ := NumericFacetConsequences.two_values family
  refine ⟨_,_,laws.mem hx,laws.mem hy,?_⟩
  intro eq
  cases laws.injective eq
  exact lt.2 (Numeric.RealValue.le_refl _)

private theorem floats {e : DS.Floating.Format → DS.Floating.Value → A}
    {r : Numeric.RealValue → A} (laws : DS.Floating.Agrees D e r) (k : DS.Floating.Format) :
    HasTwo D k.iri := by
  have a := DS.Floating.space_zero k
  have b := DS.Floating.space_one k
  exact ⟨_,_,laws.mem a,laws.mem b,fun eq => nomatch (laws.injective a b eq).2⟩

private theorem year_start (year : Int) (hu : Instant u.val) :
    Time.space u ⟨year,1,1,0,0,0,some 0⟩ := by
  dsimp only [Time.space,Time.valid]
  refine ⟨⟨?_,by decide,by decide,by decide,by decide,Numeric.integer_is_finite_decimal 0,?_⟩,?_⟩
  · exact ⟨by decide,by decide,by decide,Nat.le_trans (by decide) (Time.daysInMonth_bounds _ _).1⟩
  · intro z eq
    cases eq
    decide
  · rcases hu with eq | eq
    · exact .inl (Subtype.ext eq)
    · exact .inr ⟨Subtype.ext eq,by decide⟩

private theorem times {e : Time.Value → A} (laws : Time.Agrees D e) (hu : Instant u.val) :
    HasTwo D u := by
  have a := year_start 2000 hu
  have b := year_start 2001 hu
  exact ⟨_,_,laws.mem a,laws.mem b,fun eq =>
    (by decide : (2000 : Int) ≠ 2001) (congrArg Time.Value.year (laws.injective a.1 b.1 eq))⟩

private theorem binaries {n : Nat → A} {e : DS.Binary.Value → A} (laws : DS.Binary.Laws D n e)
    (k : DS.Binary.Format) : HasTwo D k.iri :=
  ⟨e (k,[]),e (k,[0]),(laws.space _ _).mpr ⟨_,rfl⟩,(laws.space _ _).mpr ⟨_,rfl⟩,
    fun eq => nomatch laws.injective eq⟩

/-- The same two untagged strings belong to every text type. The
language datatype uses its XSD grammar independently of tag registries. -/
private theorem letters (tags : Strings.Tags) (hu : TextFamilies.Textual u) :
    TextFamilies.space tags u (.text "a") ∧ TextFamilies.space tags u (.text "b") := by
  unfold TextFamilies.space
  by_cases named : DerivedStrings.Named u
  · rw [if_pos named,if_pos named]
    refine ⟨⟨"a",?_,rfl⟩,⟨"b",?_,rfl⟩⟩
    all_goals
      unfold DerivedStrings.Valid
      rcases named.1 with eq | eq | eq | eq | eq | eq | eq
      · exact (named.2 (Subtype.ext eq)).elim
      all_goals rw [eq]; decide
  · rw [if_neg named,if_neg named]
    rcases hu with rfl | xs
    · exact ⟨Strings.Space.text (by decide),Strings.Space.text (by decide)⟩
    have eq : u = xsdString := Classical.byContradiction fun ne => named ⟨xs,ne⟩
    subst u
    exact ⟨Strings.Space.string_iff.mpr ⟨"a",by decide,rfl⟩,
      Strings.Space.string_iff.mpr ⟨"b",by decide,rfl⟩⟩

private theorem text_pair (o : JointDatatypes.Options) (hu : TextFamilies.Textual u) :
    HasTwo (direct o) u := by
  have mem (v : Strings.Value) (hv : TextFamilies.space o.tags u v) :
      (direct o).space u (Assembly.Input.embed o.xml (encode v)) := by
    apply ((inclusion o).space_apply (t := u) (.inr hu) _).mpr
    simp only [core,TextFamilies.enrich,if_neg (TextFamilies.apart hu)]
    exact ⟨v,hv,rfl⟩
  obtain ⟨a,b⟩ := letters o.tags hu
  refine ⟨_,_,mem _ a,mem _ b,?_⟩
  intro eq
  exact (by decide : ("a" : String) ≠ "b")
    (Strings.Value.text.inj (raw _ _ ((inclusion o).injective eq)))

private theorem uris (o : JointDatatypes.Options) : HasTwo (direct o) AnyUri.iri := by
  let value (s : String) : Domain o := .inl (.inl (.inr s))
  have mem (s : String) (ok : Strings.Text s) : (direct o).space AnyUri.iri (value s) := by
    change ((input o).uriFamily o.patterns).space AnyUri.iri s
    exact ⟨rfl,ok⟩
  exact ⟨_,_,mem "a" (by decide),mem "b" (by decide),fun eq =>
    (by decide : ("a" : String) ≠ "b") (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj eq)))⟩

private theorem xml_pair (o : JointDatatypes.Options)
    (xml : ∃ s t, o.xml.lexical s ∧ o.xml.lexical t ∧ s ≠ t) :
    HasTwo (direct o) rdfXMLLiteral := by
  obtain ⟨s,t,hs,ht,ne⟩ := xml
  have mem (a : String) (ok : o.xml.lexical a) :
      (direct o).space rdfXMLLiteral (.inr (.xml a ok)) := by
    change (XmlLiteral.fragment o.xml Empty).space rdfXMLLiteral (.xml a ok)
    exact ⟨rfl,a,ok,rfl⟩
  exact ⟨_,_,mem s hs,mem t ht,fun eq => ne (XmlLiteral.Value.xml.inj (Sum.inr.inj eq))⟩

/-- Every datatype named in the joint map has two distinct values.
The result concerns values, including those of owl:real which has
no lexical forms. It makes no assumption about the size of a graph. -/
theorem two_values (o : JointDatatypes.Options)
    (xml : ∃ s t, o.xml.lexical s ∧ o.xml.lexical t ∧ s ≠ t)
    (u : WfIri) (hu : (direct o).names u) :
    ∃ x y, (direct o).space u x ∧ (direct o).space u y ∧ x ≠ y := by
  have named := (DirectMap.standard_iff u).mpr ((standard o u).mp hu)
  rcases named with h | (h | h) | h | h | h | (h | h) | h | h | h
  · exact numbers (numeric o) h
  · rw [show u = DS.Floating.Format.double.iri from Subtype.ext h]
    exact floats (floating o) .double
  · rw [show u = DS.Floating.Format.single.iri from Subtype.ext h]
    exact floats (floating o) .single
  · exact text_pair o (.inl (Subtype.ext h))
  · exact text_pair o (.inr h)
  · rw [show u = xsdBoolean from Subtype.ext h]
    obtain ⟨b,laws⟩ := boolean o
    exact ⟨b false,b true,(laws.space _).mpr ⟨_,rfl⟩,(laws.space _).mpr ⟨_,rfl⟩,
      fun eq => Bool.false_ne_true (laws.injective eq)⟩
  · rw [show u = DS.Binary.Format.hex.iri from Subtype.ext h]
    exact binaries (binary o) .hex
  · rw [show u = DS.Binary.Format.base64.iri from Subtype.ext h]
    exact binaries (binary o) .base64
  · rw [show u = AnyUri.iri from Subtype.ext h]
    exact uris o
  · exact times (time o) h
  · rw [show u = rdfXMLLiteral from Subtype.ext h]
    exact xml_pair o xml

#print axioms two_values
end L4Factoidal.OWL.RdfBased.Model.Expanded
