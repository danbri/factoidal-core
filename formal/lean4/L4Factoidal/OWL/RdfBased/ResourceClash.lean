/-
OWL 2 Profiles §4.3, Tables 4–7, and OWL 2 RDF-Based Semantics
§5, Tables 5.2, 5.4, 5.9–5.10, 5.13 and 5.15 (11 December 2012).

The RL detector supplies a witness of a rule's premises. Here they
are refuted in an RDF-Based interpretation, with no assumptions about
the meanings of unused literals. The detector runs on the given
resource triples, without invoking RL closure or extension rules.
-/
import L4Factoidal.OWL.RdfBased.ResourceOrder
import L4Factoidal.OWL.RdfBased.SemanticTables
import L4Factoidal.OWL.RLSemantics

namespace L4Factoidal.OWL.RdfBased.ResourceClash
open L4Factoidal.RDF RL SharedRestrictionCheck

/-- The two positions remain distinct even when their values coincide.
Alternative first elements at one position cannot serve as a pair. -/
private theorem positions {α : Type} {x y : α} {xs : List α} (pair : Earlier x y xs) :
    ∃ j k : Fin xs.length, j ≠ k ∧ xs.get j = x ∧ xs.get k = y := by
  induction pair with
  | first later =>
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp later
    exact ⟨⟨0,Nat.succ_pos _⟩,k.succ,fun eq => Nat.noConfusion (congrArg Fin.val eq),rfl,hk⟩
  | skip _ ih =>
    obtain ⟨j,k,ne,hj,hk⟩ := ih
    exact ⟨j.succ,k.succ,fun eq => ne (Fin.succ_inj.mp eq),hj,hk⟩

private theorem distinct {α : Type} {x y : α} {xs : List α}
    (nd : xs.Nodup) (pair : Earlier x y xs) : x ≠ y := by
  obtain ⟨j,k,ne,hj,hk⟩ := positions pair
  intro eq
  exact ne (Fin.ext ((List.getElem_inj nd).mp (hj.trans (eq.trans hk.symm))))

variable {i : RDF.Interp} {p : Parameters i} {xs : List Triple} {a : BnodeAssignment i.idom}

/-- The max-cardinality rows require a literal zero. The data-value
version of the functional property row also requires literals.
An owl:targetValue edge, however, may use a resource as its object. -/
theorem clash_false (tables : SemanticTables i p) (holds : HoldsAll i a xs)
    (hx : resourceOnly xs = true) (clash : RL.Clash xs) : False := by
  have noLit {s q l} (mem : (⟨s,q,.literal l⟩ : Triple) ∈ xs) : False :=
    Bool.false_ne_true (List.all_eq_true.mp hx _ mem)
  have nodes {s q t} (mem : (⟨s,q,Subject.toTerm t⟩ : Triple) ∈ xs) :
      i.iext (i.iIri q) (denotSubject i a s) (denotSubject i a t) := by
    simpa only [TripleHolds,denot_toTerm] using holds _ mem
  cases clash with
  | eqDiff1 same diff =>
    exact (tables.relations.differentFrom _ _).mp (holds _ diff)
      ((tables.relations.sameAs _ _).mp (holds _ same))
  | prpIrp irr edge =>
    exact ((tables.properties.irreflexive _).mp (holds _ irr)).2 _ (nodes edge)
  | prpAsyp asym fwd rev =>
    exact ((tables.properties.asymmetric _).mp (holds _ asym)).2 _ _ (nodes fwd) (nodes rev)
  | prpPdw dis left right =>
    exact ((tables.relations.propertyDisjointWith _ _).mp (holds _ dis)).2.2 _ _
      (holds _ left) (holds _ right)
  | prpNpa1 src prop tgt edge =>
    exact tables.properties.negativeIndividual _ _ _ _ ⟨nodes src,holds _ prop,holds _ tgt⟩
      (holds _ edge)
  | prpNpa2 src prop tgt edge =>
    exact (tables.properties.negativeValue _ _ _ _ ⟨nodes src,holds _ prop,holds _ tgt⟩).2
      (holds _ edge)
  | clsNothing2 mem => exact tables.vocabulary.classes.nothing.2 _ (holds _ mem)
  | clsCom comp left right =>
    exact (((tables.boolean.complementOf _ _).mp (holds _ comp)).2.2 _).mp
      (nodes left) (holds _ right)
  | clsMaxc1 zero _ _ _ => exact noLit zero
  | clsMaxqc1 zero _ _ _ _ _ => exact noLit zero
  | clsMaxqc2 zero _ _ _ _ => exact noLit zero
  | caxDw dis left right =>
    exact ((tables.relations.disjointWith _ _).mp (holds _ dis)).2.2 _
      (nodes left) (holds _ right)
  | caxAdc typ mem pair left right =>
    obtain ⟨cs,read,hp⟩ := pair
    have seq := holds_seqIs holds read
    have dis := (tables.relations.allDisjointClasses _ _ seq).mp ⟨_,holds _ typ,holds _ mem⟩
    obtain ⟨j,k,ne,hj,hk⟩ := positions (hp.map (denotTerm i a))
    have apart := dis.2 j k ne
    rw [hj,hk] at apart
    exact apart _ (holds _ left) (holds _ right)
  | eqDiff2 typ mem pair same =>
    obtain ⟨cs,read,hp⟩ := pair
    have seq := holds_seqIs holds read
    have nd := (tables.relations.allDifferent _ _ seq).mp ⟨_,holds _ typ,holds _ mem⟩
    have pair' := hp.map (denotTerm i a)
    rw [denot_toTerm] at pair'
    exact distinct nd pair' ((tables.relations.sameAs _ _).mp (holds _ same))
  | eqDiff3 typ mem pair same =>
    obtain ⟨cs,read,hp⟩ := pair
    have seq := holds_seqIs holds read
    have nd := (tables.relations.distinctMembers _ _ seq).mp ⟨_,holds _ typ,holds _ mem⟩
    have pair' := hp.map (denotTerm i a)
    rw [denot_toTerm] at pair'
    exact distinct nd pair' ((tables.relations.sameAs _ _).mp (holds _ same))
  | prpAdp typ mem pair left right =>
    obtain ⟨cs,read,hp⟩ := pair
    have seq := holds_seqIs holds read
    have dis := (tables.relations.allDisjointProperties _ _ seq).mp ⟨_,holds _ typ,holds _ mem⟩
    obtain ⟨j,k,ne,hj,hk⟩ := positions (hp.map (denotTerm i a))
    have apart := dis.2 j k ne
    rw [hj,hk] at apart
    exact apart _ _ (holds _ left) (holds _ right)
  | prpFpLit _ first _ _ => exact noLit first

/-- A sufficient inconsistency test. Failure supplies no model. -/
def check (xs : List Triple) : Bool := resourceOnly xs && detectClash (Legacy.ordered xs)

theorem check_congr {ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    check xs = check ys := by
  unfold check
  rw [← Legacy.resource_congr same]
  by_cases h : resourceOnly xs = true
  · rw [Legacy.ordered_congr same h]
  · simp [h]

/-- One assignment is used for the whole graph, including every
position of any RDF collection involved in the clash. -/
theorem refute (tables : SemanticTables i p) (holds : HoldsAll i a xs)
    (hx : resourceOnly xs = true) (ok : check xs = true) : False := by
  have found := detectClash_sound (Bool.and_eq_true_iff.mp ok).2
  exact clash_false tables holds hx (found.mono (fun t ht => (Legacy.mem_ordered t xs).mp ht))

theorem sound (tables : SemanticTables i p) (h : check xs = true) :
    ¬ GraphDen.Satisfies i (.ofList xs) := by
  rintro ⟨a,holds⟩
  exact refute tables holds (Bool.and_eq_true_iff.mp h).1 h

theorem inconsistent {A : Type} (D : Rdf2004.Specification A) (multiple : Bool)
    {xs : List Triple} (h : check xs = true) (hx : resourceOnly xs = true) :
    ¬ Rdf2004.Consistent D multiple (· = graph2004 xs hx) := by
  rintro ⟨v,i,l,p,embed,sem,sat⟩
  have truth := ((sem.rdf.toRdfs.toRdf.satisfies_project (compatible_resource hx l)).mp
    (sat _ rfl)).2
  rw [project_resource hx] at truth
  exact sound sem.tables h truth

#print axioms clash_false
#print axioms check_congr
#print axioms refute
#print axioms sound
#print axioms inconsistent
end L4Factoidal.OWL.RdfBased.ResourceClash
