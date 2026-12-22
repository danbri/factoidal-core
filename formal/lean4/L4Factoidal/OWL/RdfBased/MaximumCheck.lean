/-
OWL 2 RDF-Based Semantics (2012), Tables 5.6 and 5.9.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A sufficient check for maximum cardinality restrictions on resources.
The semantic implications use no assumption that names denote distinct
resources. The graph proof uses a single assignment for all occurrences
of a blank node, including the restriction and its qualifier.
-/
import L4Factoidal.OWL.RdfBased.MaximumNumerals
import L4Factoidal.OWL.RdfBased.AliasProjection
import L4Factoidal.OWL.RdfBased.ProjectedSequence
import L4Factoidal.OWL.DirectImplications

namespace L4Factoidal.OWL.RdfBased.MaximumCheck
open L4Factoidal.RDF Spec2004 RL

/-! ## Table consequences in an arbitrary interpretation -/

section
variable {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p)
  {z q c x a b : i.idom} {n : Nat}

private theorem two_fillers {A : Type} {P : A → Prop} {u w : A}
    (limit : RestrictionTables.Bound.maximum.holds n P) (hu : P u) (hw : P w) :
    n ≠ 0 ∧ (n = 1 → u = w) := by
  constructor
  · rintro rfl
    exact limit ((RestrictionTables.minimum_one P).mpr ⟨u,hu⟩)
  · rintro rfl
    exact Direct.AtLeast.unique (P := P) limit hu hw

include h

theorem maximum (member : icext i x z) (onP : i.iext (i.iIri owlOnProperty) z q)
    (limit : i.iext (i.iIri owlMaxCardinality) z (p.numbers.value n))
    (left : i.iext q x a) (right : i.iext q x b) :
    n ≠ 0 ∧ (n = 1 → a = b) :=
  two_fillers ((h.restrictions.cardinality .maximum z n q limit onP x).mp member) left right

theorem qualified (member : icext i x z) (onP : i.iext (i.iIri owlOnProperty) z q)
    (limit : i.iext (i.iIri owlMaxQualifiedCardinality) z (p.numbers.value n))
    (onC : i.iext (i.iIri owlOnClass) z c)
    (left : i.iext q x a) (right : i.iext q x b) (ca : icext i a c) (cb : icext i b c) :
    n ≠ 0 ∧ (n = 1 → a = b) :=
  two_fillers ((h.restrictions.onClass .maximum z n q c limit onP onC x).mp member)
    ⟨left,ca⟩ ⟨right,cb⟩

end

/-! ## Search over a presentation of a graph -/

private def resource (o : Term) (test : Subject → Bool) : Bool := o.toSubject?.any test

private theorem resource_iff (o : Term) (test : Subject → Bool) :
    resource o test = true ↔ ∃ s, o = s.toTerm ∧ test s = true := by
  have eq (s : Subject) : o.toSubject? = some s ↔ o = s.toTerm := by
    cases o <;> cases s <;> simp [Term.toSubject?,Subject.toTerm]
  simp only [resource,Option.any_eq_true,eq]

private def qualifier (xs : List Triple) (z a b : Subject) : Bool :=
  xs.any fun t => t.s == z && t.p == owlOnClass && resource t.o fun c =>
    decide ((⟨a,rdfType,c.toTerm⟩ : Triple) ∈ xs) &&
    decide ((⟨b,rdfType,c.toTerm⟩ : Triple) ∈ xs)

private def restriction (xs : List Triple) (n : Nat) (x : Subject) (q : WfIri)
    (a b : Subject) : Bool :=
  xs.any fun t =>
    (t.p == owlMaxCardinality || t.p == owlMaxQualifiedCardinality && qualifier xs t.s a b) &&
    MaximumNumerals.checkTerm t.o n &&
    decide ((⟨x,rdfType,t.s.toTerm⟩ : Triple) ∈ xs) &&
    decide ((⟨t.s,owlOnProperty,.iri q⟩ : Triple) ∈ xs)

/-- Skip the search over fillers if no subject has been asserted to
belong to a restriction. No declaration of the restriction is needed. -/
private def candidate (xs : List Triple) (t : Triple) : Bool :=
  (t.p == owlMaxCardinality || t.p == owlMaxQualifiedCardinality) &&
    xs.any fun m => m.p == rdfType && m.o == t.s.toTerm

/-- One qualifying filler suffices to contradict a maximum of zero. -/
def clash (xs : List Triple) : Bool :=
  xs.any (candidate xs) && AliasProjection.compatible xs &&
  xs.any fun e => resource e.o fun a => restriction xs 0 e.s e.p a a

private def same (xs : List Triple) (goal : Triple) : Bool :=
  goal.p == owlSameAs && resource goal.o fun b =>
    xs.any fun e => e.o == goal.s.toTerm &&
      decide ((⟨e.s,e.p,b.toTerm⟩ : Triple) ∈ xs) &&
      restriction xs 1 e.s e.p goal.s b

/-- Require a nonempty graph of equality conclusions, proving every
triple using two fillers of one and the same restricted individual. -/
def consequence (xs ys : List Triple) : Bool :=
  xs.any (candidate xs) && ys.any (fun t => t.p == owlSameAs) &&
  AliasProjection.compatible xs && AliasProjection.compatible ys && ys.all (same xs)

theorem clash_congr {xs ys : List Triple} (source : ∀ t, t ∈ xs ↔ t ∈ ys) :
    clash xs = clash ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [clash,candidate,restriction,qualifier,Bool.and_eq_true,Bool.or_eq_true,
    List.any_eq_true,resource_iff,decide_eq_true_eq,AliasProjection.compatible_congr source,source]

theorem consequence_congr {xs xs' ys ys' : List Triple}
    (source : ∀ t, t ∈ xs ↔ t ∈ xs') (goal : ∀ t, t ∈ ys ↔ t ∈ ys') :
    consequence xs ys = consequence xs' ys' := by
  apply Bool.eq_iff_iff.mpr
  simp only [consequence,candidate,same,restriction,qualifier,Bool.and_eq_true,Bool.or_eq_true,
    List.any_eq_true,List.all_eq_true,resource_iff,decide_eq_true_eq,
    AliasProjection.compatible_congr source,AliasProjection.compatible_congr goal,source,goal]

/-! ## One satisfying assignment of an arbitrary RDF 2004 preimage -/

private theorem cover_iff {v : Vocabulary} {obj : Object} {ok : obj.Projectable} {s : Subject}
    (eq : obj.project ok = s.toTerm) : v.CoversObject obj ↔ v.CoversSubject s := by
  cases obj with
  | plain a => obtain ⟨_,_ | _⟩ := a <;> cases s <;> contradiction
  | typed => cases s <;> contradiction
  | iri | bnode => cases s <;> cases eq <;> rfl

section
variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
  {r : Reading} {multiple : Bool} {i : RDF.Interp} {l : Assignment i} {v : Vocabulary}
  {p : Parameters i} {embed : JointDatatypes.Domain o → i.idom}
  {g : Graph2004} {pg : g.Projectable} {xs : List Triple} {α : BnodeAssignment i.idom}
  (sem : Rdf2004.Interpretation (JointDatatypes.rdf o iri tag r) multiple v l p embed)
  (proj : g.project pg = .ofList xs) (cover : v.Covers g) (sat : ∀ t, g t → Holds l α t)

include proj cover sat

private theorem actual {s : Subject} {q : WfIri} {u : Term}
    (hit : (⟨s,q,u⟩ : Triple) ∈ xs) :
    ∃ (obj : Object) (ok : obj.Projectable), obj.project ok = u ∧ v.CoversObject obj ∧
      i.iext (i.iIri q) (denotSubject i α s) (l.object α obj) := by
  rw [← GraphDen.mem_ofList,← proj,Graph2004.mem_project_iff] at hit
  obtain ⟨⟨s',q',obj⟩,ht,eq⟩ := hit
  have ⟨es,ep,eo⟩ := Triple.mk.inj eq
  subst s q
  exact ⟨obj,pg _ ht,eo,(cover _ ht).2.2,(sat _ ht).2⟩

private theorem link {s a : Subject} {q : WfIri}
    (hit : (⟨s,q,a.toTerm⟩ : Triple) ∈ xs) :
    v.CoversSubject a ∧ i.iext (i.iIri q) (denotSubject i α s) (denotSubject i α a) := by
  obtain ⟨obj,ok,eq,covered,edge⟩ := actual proj cover sat hit
  rw [ProjectedSequence.resource (s := a) eq] at edge
  exact ⟨(cover_iff eq).mp covered,edge⟩

include sem

private theorem force {n : Nat} {x a b : Subject} {q : WfIri}
    (limit : restriction xs n x q a b = true)
    (left : (⟨x,q,a.toTerm⟩ : Triple) ∈ xs) (right : (⟨x,q,b.toTerm⟩ : Triple) ∈ xs) :
    n ≠ 0 ∧ (n = 1 → denotSubject i α a = denotSubject i α b) := by
  simp only [restriction,List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,decide_eq_true_eq] at limit
  obtain ⟨⟨z,k,t⟩,bound,⟨⟨kind,number⟩,mem⟩,onP⟩ := limit
  obtain ⟨obj,ok,eq,covered,value⟩ := actual proj cover sat bound
  rw [MaximumNumerals.term (a := α) sem covered eq number] at value
  have typed := (link proj cover sat mem).2
  have prop := (link proj cover sat (a := .iri q) onP).2
  have first := (link proj cover sat left).2
  have second := (link proj cover sat right).2
  rcases kind with rfl | ⟨rfl,qualifiedBy⟩
  · exact maximum sem.tables typed prop value first second
  · simp only [qualifier,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,resource_iff,
      decide_eq_true_eq] at qualifiedBy
    obtain ⟨⟨z',u,_⟩,decl,⟨rfl,rfl⟩,c,rfl,ca,cb⟩ := qualifiedBy
    exact qualified sem.tables typed prop value (link proj cover sat decl).2 first second
      (link proj cover sat ca).2 (link proj cover sat cb).2

private theorem equality {t : Statement} {ok : t.o.Projectable}
    (hit : same xs (t.project ok) = true) : v.CoversStatement t ∧ Holds l α t := by
  obtain ⟨a,k,obj⟩ := t
  simp only [same,Statement.project,Bool.and_eq_true,beq_iff_eq,resource_iff,List.any_eq_true,
    decide_eq_true_eq] at hit
  obtain ⟨rfl,b,eq,⟨x,q,u⟩,left,⟨rfl,right⟩,limit⟩ := hit
  have sameValue := (force sem proj cover sat limit left right).2 rfl
  have pred := sem.names.1 owlSameAs (by unfold Names.owl; decide +kernel)
  refine ⟨⟨(link proj cover sat left).1,pred,(cover_iff eq).mpr (link proj cover sat right).1⟩,
    sem.tables.vocabulary.properties.sameAs.1,?_⟩
  change i.iext (i.iIri owlSameAs) (denotSubject i α a) (l.object α obj)
  rw [ProjectedSequence.resource (s := b) eq]
  exact (sem.tables.relations.sameAs _ _).mpr sameValue

end

variable (o : JointDatatypes.Options) (iri : WfIri → Prop) (tag : String → Prop)
  (r : Reading) (multiple : Bool) {xs ys : List Triple}

theorem clash_sound (ok : clash xs = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
      ¬ Rdf2004.Consistent (JointDatatypes.rdf o iri tag r) multiple (· = g) := by
  obtain ⟨⟨_,compatible⟩,hit⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
  refine ⟨AliasProjection.exists_compatible compatible,?_⟩
  intro g pg proj consistent
  obtain ⟨v,i,l,p,embed,sem,cover,α,sat⟩ := Rdf2004.consistent_singleton.mp consistent
  simp only [List.any_eq_true,resource_iff] at hit
  obtain ⟨⟨x,q,_⟩,left,a,rfl,limit⟩ := hit
  exact (force sem proj cover sat limit left left).1 rfl

theorem consequence_sound (ok : consequence xs ys = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    (∃ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
    ∀ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys →
      Rdf2004.Entails (JointDatatypes.rdf o iri tag r) multiple (· = g) (· = h) := by
  simp only [consequence,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨⟨_,source⟩,goal⟩,checked⟩ := ok
  refine ⟨AliasProjection.exists_compatible source,AliasProjection.exists_compatible goal,?_⟩
  intro g pg proj h ph out v i l p embed sem premise target eq
  subst target
  obtain ⟨cover,α,sat⟩ := premise g rfl
  have each (t : Statement) (ht : h t) : v.CoversStatement t ∧ Holds l α t := by
    apply equality sem proj cover sat (ok := ph _ ht)
    apply checked
    rw [← GraphDen.mem_ofList,← out]
    exact Graph2004.mem_project_iff.mpr ⟨t,ht,rfl⟩
  exact ⟨fun t ht => (each t ht).1,α,fun t ht => (each t ht).2⟩

#print axioms maximum
#print axioms qualified
#print axioms clash_congr
#print axioms consequence_congr
#print axioms clash_sound
#print axioms consequence_sound

end L4Factoidal.OWL.RdfBased.MaximumCheck
