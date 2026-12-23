/-
OWL 2 RDF-Based Semantics (2012), Tables 5.1–5.3.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Every class in a domain or range condition here retains its old
extension. Membership of the property of inverse functionality itself
in rdfs:Class is unchanged, even though it has one fewer instance.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedLinks
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedNames
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedMasks
import L4Factoidal.OWL.RdfBased.Model.Expanded.TableEdges

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
open L4Factoidal.RDF RL VocabularyTables

variable {M : Family} (n : Numbers M) (lit : WfLiteral → U M)
local notation "I" => ClassList.interp lit
local notation "J" => interp n lit

private theorem keep {x y : U M} (h : icext I x y)
    (ok : tag y ≠ 35 := by exact of_decide_eq_true rfl) : classify x y :=
  (unchanged ok).mpr ((icext_iff lit x y).mp h)

private theorem parts (h : Parts I) : Parts J where
  datatype d hd := by
    obtain ⟨typed,subset⟩ := h.datatype d (old_type n lit hd)
    exact ⟨keep lit typed,fun x hx => keep lit (subset x (old_type n lit hx))⟩
  dataProperty p hp := by
    have old := old_type n lit hp
    have typed := (h.dataProperty p old).1
    obtain ⟨q,rfl⟩ := (ip lit p).mp typed
    have kind : Mem (ext 6) (pp (index q)) := by
      have hit := (Expanded.classOf lit 6 _).mp old
      rwa [member,tag_property] at hit
    have cert : ∀ r : Pred, Mem (ext 6) (pp r) →
        below (high r) (cols (cc 2).val) = true := by unfold Mem; decide +kernel
    refine ⟨keep lit typed,fun x y e => keep lit ((Expanded.classOf lit 2 y).mpr ?_)⟩
    exact (cols_iff 2 _ _).mp (below_at (cert _ kind) _ (upper n (q := q) e))
  ontologyProperty p hp :=
    ⟨keep lit (h.ontologyProperty p (old_type n lit hp)).1,fun x y _ =>
      ⟨keep lit (ClassList.universal lit x),keep lit (ClassList.universal lit y)⟩⟩
  annotationProperty p hp := keep lit (h.annotationProperty p (old_type n lit hp))

private theorem classes : Classes J := by
  have cl (k : Kind) : classify (cls (M := M) k) (cls 0) :=
    (classOf _ _).mpr ⟨(member_ic _).mpr (.inl ⟨_,rfl⟩),fun h => (by decide : cc 0 ≠ 35) h.2⟩
  have sub (k m : Kind) (kept : cc m ≠ 35) (inc : below (ext k) (ext m) = true) :
      classify (cls (M := M) k) (cls 0) ∧
      ∀ x : U M, classify x (cls k) → classify x (cls m) :=
    ⟨cl k,fun x hx => (classOf m x).mpr ⟨below_at inc _ ((classOf k x).mp hx).1,
      fun h => kept h.2⟩⟩
  have propSub (k : Kind) (inc : below (ext k) (ext 1) = true) := sub k 1 (by decide) inc
  have identical (k : Kind) : classify (cls (M := M) k) (cls 0) ∧
      ∀ x : U M, classify x (cls k) ↔ classify x (cls k) := ⟨cl k,fun _ => Iff.rfl⟩
  have litClass : classify (cls (M := M) 2) (cls 3) := (classOf _ _).mpr
    ⟨(by unfold Mem; decide +kernel : Mem (ext 3) (cc 2)),fun h => (by decide : cc 3 ≠ 35) h.2⟩
  have full : classify (cls (M := M) 4) (cls 0) ∧ ∀ x : U M, classify x (cls 4) :=
    ⟨cl 4,fun x => (classOf _ _).mpr ⟨all_members x,fun h => (by decide : cc 4 ≠ 35) h.2⟩⟩
  have empty : classify (cls (M := M) 5) (cls 0) ∧ ∀ x : U M, ¬ classify x (cls 5) :=
    ⟨cl 5,fun x h => no_members x ((classOf _ _).mp h).1⟩
  exact ⟨cl 4,cl 0,cl 1,cl 4,cl 1,propSub 12 (by decide),cl 4,cl 0,identical 0,
    identical 3,cl 3,cl 6,sub 5 0 (by decide) (by decide),propSub 5 (by decide),
    propSub 9 (by decide),propSub 10 (by decide),propSub 14 (by decide),litClass,cl 4,cl 4,
    empty,identical 1,cl 4,cl 7,cl 1,propSub 13 (by decide),full,
    sub 0 0 (by decide) (by decide),propSub 11 (by decide),full,propSub 15 (by decide)⟩

/-- Transport an unchanged property extension together with its typing. -/
private theorem transfer {e k d r : WfIri} (h : VocabularyTables.Property I e k d r)
    (hk : tag ((I).iIri k) ≠ 35 := by exact of_decide_eq_true rfl)
    (hd : tag ((I).iIri d) ≠ 35 := by exact of_decide_eq_true rfl)
    (hr : tag ((I).iIri r) ≠ 35 := by exact of_decide_eq_true rfl) :
    classify ((I).iIri e) ((I).iIri k) ∧ ∀ x y, relation ((I).iIri e) x y →
      classify x ((I).iIri d) ∧ classify y ((I).iIri r) :=
  ⟨keep lit h.1 hk,fun x y xy =>
    ⟨keep lit (h.2 x y xy).1 hd,keep lit (h.2 x y xy).2 hr⟩⟩

include lit in
private theorem boundType (pos : Bool) {x y : U M} (h : boundEdge n pos x y) :
    classify x (cls 0) ∧ classify y (denote xsdNonNegativeInteger) := by
  obtain ⟨rfl,a,rfl,ha,_⟩ := h
  have mem : xsdNonNegativeInteger ∈ datatypeNames := by decide +kernel
  rw [fixed_data (.inl mem),name_datatype mem]
  exact ⟨keep lit (ClassList.isClass lit (source pos)),
    (unchanged (x := U.value a) (y := U.dt xsdNonNegativeInteger) (by decide : (41 : Point) ≠ 35)).mpr
    ⟨a,rfl,ha⟩⟩

private theorem unused {q d t : WfIri} (eq : denote (M := M) q = prop 24) :
    VocabularyTables.Property J q RDFS.rdfProperty d t := by
  unfold VocabularyTables.Property Member
  rw [show (J).iIri q = prop 24 from eq]
  exact ⟨keep lit (ClassList.isProperty lit 24),fun x y e => (no_link lit x y e).elim⟩

set_option maxHeartbeats 1200000 in
private theorem propertyTypes (h : Properties I) : Properties J := by
  have all : VocabularyTables.Property J owlAllValuesFrom RDFS.rdfProperty
      owlRestriction RDFS.rdfsClass := by
    refine ⟨keep lit (ClassList.isProperty lit 32),fun x y e => ?_⟩
    rcases (allLink n x y).mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl⟩ <;>
      exact ⟨keep lit (ClassList.isClass lit _),keep lit (ClassList.isClass lit _)⟩
  have ex : VocabularyTables.Property J owlSomeValuesFrom RDFS.rdfProperty
      owlRestriction RDFS.rdfsClass := by
    refine ⟨keep lit (ClassList.isProperty lit 33),fun x y e => ?_⟩
    rcases (someLink n x y).mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      exact ⟨keep lit (ClassList.isClass lit _),keep lit (ClassList.isClass lit _)⟩
  have onP : VocabularyTables.Property J owlOnProperty RDFS.rdfProperty
      owlRestriction RDFS.rdfProperty := by
    refine ⟨keep lit (ClassList.isProperty lit 15),fun x y e => ?_⟩
    rcases (link n x y).mp e with ⟨rfl|rfl,rfl⟩ <;>
      exact ⟨keep lit (ClassList.isClass lit _),keep lit (ClassList.isProperty lit 24)⟩
  have dis : VocabularyTables.Property J owlPropertyDisjointWith RDFS.rdfProperty
      RDFS.rdfProperty RDFS.rdfProperty := by
    have cert : below disjointMask (rows (cc 1).val) = true ∧
        below disjointMask (cols (cc 1).val) = true := by decide +kernel
    refine ⟨keep lit h.propertyDisjointWith.1,fun x y hit => ?_⟩
    have edge : Rel disjointMask (tag x) (tag y) := hit
    exact ⟨keep lit ((Expanded.classOf lit 1 x).mpr ((rows_iff 1 _ _).mp
      (below_at cert.1 _ edge))),keep lit ((Expanded.classOf lit 1 y).mpr
      ((cols_iff 1 _ _).mp (below_at cert.2 _ edge)))⟩
  have targetV : VocabularyTables.Property J owlTargetValue RDFS.rdfProperty
      owlNegativePropertyAssertion RDFS.rdfsLiteral := by
    have ok : below (high 22) (cols (cc 2).val) = true := by decide +kernel
    refine ⟨keep lit h.targetValue.1,fun x y e => ⟨keep lit (ClassList.universal lit x),
      keep lit ((Expanded.classOf lit 2 y).mpr ?_)⟩⟩
    exact (cols_iff 2 _ _).mp (below_at ok _ (upper n (q := .inl 22) e))
  exact ⟨all,transfer lit h.annotatedProperty,transfer lit h.annotatedSource,
    transfer lit h.annotatedTarget,transfer lit h.assertionProperty,
    ⟨transfer lit h.backwardCompatibleWith.1,keep lit h.backwardCompatibleWith.2⟩,
    ⟨keep lit h.bottomDataProperty.1,h.bottomDataProperty.2⟩,
    ⟨keep lit h.bottomObjectProperty.1,h.bottomObjectProperty.2⟩,
    unused n lit rfl,transfer lit h.comment,transfer lit h.complementOf,
    transfer lit h.datatypeComplementOf,transfer lit h.deprecated,transfer lit h.differentFrom,
    transfer lit h.disjointUnionOf,transfer lit h.disjointWith,transfer lit h.distinctMembers,
    transfer lit h.equivalentClass,transfer lit h.equivalentProperty,transfer lit h.hasKey,
    unused n lit rfl,unused n lit rfl,transfer lit h.imports,
    ⟨transfer lit h.incompatibleWith.1,keep lit h.incompatibleWith.2⟩,
    transfer lit h.intersectionOf,transfer lit h.inverseOf,transfer lit h.isDefinedBy,
    transfer lit h.label,⟨keep lit (ClassList.isProperty lit 34),fun _ _ => boundType n lit false⟩,
    unused n lit rfl,transfer lit h.members,
    ⟨keep lit (ClassList.isProperty lit 17),fun _ _ => boundType n lit true⟩,
    unused n lit rfl,unused n lit rfl,unused n lit rfl,transfer lit h.onDatatype,
    transfer lit h.oneOf,onP,⟨transfer lit h.priorVersion.1,keep lit h.priorVersion.2⟩,
    transfer lit h.propertyChainAxiom,dis,unused n lit rfl,transfer lit h.sameAs,
    transfer lit h.seeAlso,ex,transfer lit h.sourceIndividual,
    ⟨keep lit h.targetIndividual.1,fun x y _ => ⟨keep lit (ClassList.universal lit x),
      keep lit (ClassList.universal lit y)⟩⟩,targetV,
    ⟨keep lit h.topDataProperty.1,fun x y => (h.topDataProperty.2 x y).trans
      (membership n lit y (cls 2) (by decide : cc 2 ≠ 35)).symm⟩,
    ⟨keep lit h.topObjectProperty.1,h.topObjectProperty.2⟩,transfer lit h.unionOf,
    transfer lit h.versionInfo,transfer lit h.versionIRI,transfer lit h.withRestrictions⟩

/-- Verification.
Says: the interpretation satisfies the OWL vocabulary conditions for
either setting of the optional typing row.
Does not say: those conditions alone suffice for a model. -/
theorem vocabulary (multiple : Bool) : VocabularyTables J multiple := by
  have h := ClassList.vocabulary lit multiple
  refine ⟨parts n lit h.parts,classes n lit,propertyTypes n lit h.properties,
    ?_,?_,fun _ => unused n lit rfl⟩
  · intro u mem
    have eq : (J).iIri u = (I).iIri u :=
      (fixed_data (.inl mem)).trans (ClassList.fixed_data (.inl mem)).symm
    unfold Member
    rw [eq]
    exact keep lit (h.datatypes u mem)
  · intro u mem
    have eq : (J).iIri u = (I).iIri u :=
      (fixed_data (.inr mem)).trans (ClassList.fixed_data (.inr mem)).symm
    unfold Member
    rw [eq]
    exact keep lit (h.facets u mem)

#print axioms parts
#print axioms classes
#print axioms propertyTypes
#print axioms vocabulary
end L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
