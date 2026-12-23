/-
OWL 2 Direct Semantics (2012), §2.2, Table 1.
OWL 2 RDF-Based Semantics (2012), §§5.2–5.3, Tables 5.2 and 5.3.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The two built-in classes agree on every embedded object. For a role,
agreement on pairs and coverage of all outgoing edges are distinct
requirements, even for the universal relation.
-/
import L4Factoidal.OWL.CorrespondenceObjects
import L4Factoidal.OWL.FiniteCardinality

namespace L4Factoidal.OWL.Correspondence
open L4Factoidal.RDF RdfBased RL RdfBased.VocabularyTables

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    (I : DS.Interpretation v Obj Data) (i : RDF.Interp) (e : Obj → i.idom)
    {params : Parameters i} (tables : SemanticTables i params)
include tables

/-- Pairwise agreement.
Says: the two top properties relate every pair of objects and their images.
Does not say: every RDF target is the image of a Direct object. -/
theorem top_pairs (x y : Obj) :
    I.op (.prop DS.topObject) x y ↔ i.iext (i.iIri owlTopObjectProperty) (e x) (e y) :=
  iff_of_true (I.topObject x y) (tables.vocabulary.properties.topObjectProperty.2 _ _)

/-- Exact successor images.
Says: the top role has complete successor images precisely for a map
onto the RDF resource domain. The Direct domain is nonempty.
Does not say: pairwise agreement alone gives this coverage. -/
theorem top_role_iff :
    Role I i e (.prop DS.topObject) (i.iIri owlTopObjectProperty) ↔
      ∀ z, ∃ y, e y = z := by
  constructor
  · intro role z
    obtain ⟨x⟩ := I.objNonempty
    obtain ⟨y,_,eq⟩ := (role x z).mp (tables.vocabulary.properties.topObjectProperty.2 _ _)
    exact ⟨y,eq⟩
  · intro onto x z
    obtain ⟨y,rfl⟩ := onto z
    exact iff_of_true ((top_pairs I i e tables x y).mp (I.topObject x y)) ⟨y,I.topObject x y,rfl⟩

omit tables in
/-- Escape any finite set of resources.
Says: even a graph with no explicit literals needs all nonnegative
integer values in every OWL interpretation.
Does not say: each of these resources is the denotation of a term
occurring in that graph. -/
theorem missed_number (numbers : NonnegativeValues i) (xs : List i.idom) :
    ∃ n, numbers.value n ∉ xs := by
  apply Classical.byContradiction
  intro miss
  have covered : ∀ y, (∃ n, numbers.value n = y) → y ∈ xs := by
    rintro _ ⟨n,rfl⟩
    exact Classical.byContradiction fun outside => miss ⟨n,outside⟩
  exact Nat.not_succ_le_self _ (Direct.atLeast_le_length xs covered
    (n := xs.length + 1) ⟨fun j => numbers.value j.val,
      fun _ _ h => Fin.ext (numbers.distinct h),fun j => ⟨j.val,rfl⟩⟩)

/-- A finite Direct object domain rules out exact successor images
for the top object property, even with arbitrary unused RDF names. -/
theorem no_top_role_of_cover (xs : List Obj) (cover : ∀ x, x ∈ xs) :
    ¬ Role I i e (.prop DS.topObject) (i.iIri owlTopObjectProperty) := by
  intro role
  obtain ⟨n,outside⟩ := missed_number i params.numbers (xs.map e)
  obtain ⟨x,eq⟩ := (top_role_iff I i e tables).mp role (params.numbers.value n)
  exact outside (List.mem_map.mpr ⟨x,cover x,eq⟩)

/-- Empty successor images.
Says: the bottom role always satisfies the full role condition.
Does not say: the object map is injective or surjective. -/
theorem bottom_role :
    Role I i e (.prop DS.bottomObject) (i.iIri owlBottomObjectProperty) := by
  intro x z
  apply iff_of_false (tables.vocabulary.properties.bottomObjectProperty.2 _ _)
  rintro ⟨y,edge,_⟩
  exact I.bottomObject x y edge

variable (d : ValueEmbedding Data i)

/-- The data range of the top data property is exactly LV. -/
theorem top_data_pairs (x : Obj) (y : Data) :
    I.dp DS.topData x y ↔ i.iext (i.iIri owlTopDataProperty) (e x) (d.val y) :=
  iff_of_true (I.topData x y)
    ((tables.vocabulary.properties.topDataProperty.2 _ _).mpr (d.literal y))

/-- Exact data successor images.
Says: topDataProperty aligns precisely when every RDF literal value
is represented, including values without a lexical form in the input.
Does not say: the value embedding must reach all resources. -/
theorem top_data_role_iff :
    DataRole I i e d DS.topData ↔
      ∀ z, icext i z (i.iIri RDFS.rdfsLiteral) → ∃ y, d.val y = z := by
  have top := tables.vocabulary.properties.topDataProperty.2
  constructor
  · intro role z lv
    obtain ⟨x⟩ := I.objNonempty
    obtain ⟨y,_,eq⟩ := (role x z).mp ((top _ _).mpr lv)
    exact ⟨y,eq⟩
  · intro cover x z
    rw [show i.iIri DS.topData = i.iIri owlTopDataProperty from rfl,top]
    constructor
    · intro lv
      obtain ⟨y,rfl⟩ := cover z lv
      exact ⟨y,I.topData x y,rfl⟩
    · rintro ⟨y,_,rfl⟩
      exact d.literal y

theorem bottom_data_role : DataRole I i e d DS.bottomData := by
  intro x z
  apply iff_of_false (tables.vocabulary.properties.bottomDataProperty.2 _ _)
  rintro ⟨y,edge,_⟩
  exact I.bottomData x y edge

/-- Universal class.
Says: owl:Thing is aligned along any object map.
Does not say: its RDF extension is confined to the image of the map. -/
theorem Aligned.thing {values : Option (ValueEmbedding Data i)} :
    Aligned I i e params values (.cls DS.thing) (i.iIri owlThing) :=
  .named DS.thing fun x => iff_of_true (I.thing x) (tables.vocabulary.classes.thing.2 _)

/-- Empty class.
Says: owl:Nothing is aligned along any object map.
Does not say: the class resource itself is absent from the RDF domain. -/
theorem Aligned.nothing {values : Option (ValueEmbedding Data i)} :
    Aligned I i e params values (.cls DS.nothing) (i.iIri owlNothing) :=
  .named DS.nothing fun x => iff_of_false (I.nothing x) (tables.vocabulary.classes.nothing.2 _)

#print axioms top_pairs
#print axioms top_role_iff
#print axioms missed_number
#print axioms no_top_role_of_cover
#print axioms bottom_role
#print axioms top_data_pairs
#print axioms top_data_role_iff
#print axioms bottom_data_role
#print axioms Aligned.thing
#print axioms Aligned.nothing
end L4Factoidal.OWL.Correspondence
