/-
OWL 2 RDF-Based Semantics (2012), Tables 5.9, 5.13 and 5.14.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A sufficient check for equality and contradiction from shared values.
The key condition ranges over all members of the class, including
unnamed resources. Each property may use a different shared value.
-/
import L4Factoidal.OWL.RdfBased.SharedLiteral
import L4Factoidal.OWL.RdfBased.AliasProjection
import L4Factoidal.OWL.RdfBased.EnumerationCheck
import L4Factoidal.OWL.RdfBased.ProjectedSequence

namespace L4Factoidal.OWL.RdfBased.SharedValueCheck
open L4Factoidal.RDF Spec2004 RL

/-! ## Search on set presentations -/

private def stable : Term → Bool
  | .iri _ | .bnode _ => true
  | .literal w => SharedLiteral.stable w
  | .tripleTerm .. => false

private def shared (xs : List Triple) (x y : Subject) (q : WfIri) :=
  xs.any fun t => t.s == x && t.p == q && stable t.o &&
    decide ((⟨y,q,t.o⟩ : Triple) ∈ xs)

/-- Retain every possible list tail. A first element must name a
property with a shared value. Finding a finite reading in this graph
proves that one such choice exists for every position of a key. -/
private def links (xs : List Triple) (x y : Subject) :=
  xs.filter fun t => t.p != rdfFirst || match t.o with
    | .iri q => shared xs x y q
    | _ => false

private def member (xs : List Triple) (c x : Subject) :=
  c == .iri owlThing || decide ((⟨x,rdfType,c.toTerm⟩ : Triple) ∈ xs)

private def forces (xs : List Triple) (x y : Subject) : Bool :=
  xs.any fun t =>
    (t.p == rdfType && t.o == .iri owlInverseFunctionalProperty &&
      match t.s with
      | .iri q => shared xs x y q
      | _ => false) ||
    (t.p == owlHasKey && member xs t.s x && member xs t.s y &&
      EnumerationCheck.hasReading (links xs x y) t.o)

private def candidate (t : Triple) : Bool :=
  t.p == owlHasKey || t.p == rdfType && t.o == .iri owlInverseFunctionalProperty

private def resource (o : Term) (test : Subject → Bool) : Bool := o.toSubject?.any test

private theorem resource_iff (o : Term) (test : Subject → Bool) :
    resource o test = true ↔ ∃ s, o = s.toTerm ∧ test s = true := by
  have eq (s : Subject) : o.toSubject? = some s ↔ o = s.toTerm := by
    cases o <;> cases s <;> simp [Term.toSubject?,Subject.toTerm]
  simp only [resource,Option.any_eq_true,eq]

def clash (xs : List Triple) : Bool :=
  xs.any candidate && xs.any (fun t => t.p == owlDifferentFrom) &&
  AliasProjection.compatible xs &&
    xs.any fun t => t.p == owlDifferentFrom && resource t.o (forces xs t.s)

private def seen (xs : List Triple) (x : Subject) := xs.any fun t => t.s == x

/-- All goal triples must hold under the same assignment. Resource
triples copied from the premise can accompany a new equality. -/
private def claim (xs : List Triple) (t : Triple) : Bool :=
  resource t.o fun y => (t.p != owlSameAs && decide (t ∈ xs)) ||
    (t.p == owlSameAs && seen xs t.s && seen xs y && forces xs t.s y)

def consequence (xs ys : List Triple) : Bool :=
  xs.any candidate && ys.any (fun t => t.p == owlSameAs) &&
  AliasProjection.compatible xs && AliasProjection.compatible ys && ys.all (claim xs)

section
variable {xs xs' : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ xs')
include same

private theorem shared_congr (x y : Subject) (q : WfIri) : shared xs x y q = shared xs' x y q := by
  apply Bool.eq_iff_iff.mpr
  simp only [shared,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,same]

private theorem links_congr (x y : Subject) :
    GraphDen.ofList (links xs x y) = .ofList (links xs' x y) := by
  apply GraphDen.ofList_eq_iff.mpr
  rintro ⟨s,p,o⟩
  cases o <;> simp only [links,List.mem_filter,same,shared_congr same]

private theorem forces_congr (x y : Subject) : forces xs x y = forces xs' x y := by
  apply Bool.eq_iff_iff.mpr
  simp only [forces,member,List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,same,EnumerationCheck.hasReading_iff,links_congr same]
  apply exists_congr
  rintro ⟨s,p,o⟩
  cases s <;> simp only [shared_congr same] <;> rfl

theorem clash_congr : clash xs = clash xs' := by
  apply Bool.eq_iff_iff.mpr
  simp only [clash,Bool.and_eq_true,List.any_eq_true,resource_iff,forces_congr same,
    AliasProjection.compatible_congr same,same]

theorem consequence_congr {ys ys' : List Triple} (goal : ∀ t, t ∈ ys ↔ t ∈ ys') :
    consequence xs ys = consequence xs' ys' := by
  apply Bool.eq_iff_iff.mpr
  simp only [consequence,claim,seen,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,
    List.all_eq_true,resource_iff,decide_eq_true_eq,forces_congr same,
    AliasProjection.compatible_congr same,AliasProjection.compatible_congr goal,same,goal]

end

/-! ## A single assignment in any RDF 2004 reading -/

private theorem covers_resource {v : Vocabulary} {u : Object} {ok : u.Projectable} {s : Subject}
    (eq : u.project ok = s.toTerm) : v.CoversObject u ↔ v.CoversSubject s := by
  cases u with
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

private theorem actual {x : Subject} {q : WfIri} {u : Term}
    (hit : (⟨x,q,u⟩ : Triple) ∈ xs) :
    ∃ (w : Object) (ok : w.Projectable), w.project ok = u ∧
      v.CoversStatement ⟨x,q,w⟩ ∧ Holds l α ⟨x,q,w⟩ := by
  rw [← GraphDen.mem_ofList,← proj,Graph2004.mem_project_iff] at hit
  obtain ⟨⟨s',p',w⟩,ht,eq⟩ := hit
  have ⟨es,ep,eo⟩ := Triple.mk.inj eq
  subst x q
  exact ⟨w,pg _ ht,eo,cover _ ht,sat _ ht⟩

private theorem link {x y : Subject} {q : WfIri}
    (hit : (⟨x,q,y.toTerm⟩ : Triple) ∈ xs) :
    i.iext (i.iIri q) (denotSubject i α x) (denotSubject i α y) := by
  obtain ⟨w,_,eq,_,_,h⟩ := actual proj cover sat hit
  exact ProjectedSequence.resource (l := l) (a := α) (s := y) eq ▸ h

private theorem covered {x : Subject} (ok : seen xs x = true) : v.CoversSubject x := by
  simp only [seen,List.any_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨s,q,t⟩,hit,rfl⟩ := ok
  obtain ⟨_,_,_,c,_⟩ := actual proj cover sat hit
  exact c.1

include sem

private theorem common {x y : Subject} {q : WfIri} (ok : shared xs x y q = true) :
    ∃ z, i.iext (i.iIri q) (denotSubject i α x) z ∧
         i.iext (i.iIri q) (denotSubject i α y) z := by
  simp only [shared,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨s,r,t⟩,left,⟨⟨rfl,rfl⟩,stableValue⟩,right⟩ := ok
  obtain ⟨u,pu,eu,cu,_,lu⟩ := actual proj cover sat left
  obtain ⟨w,pw,ew,cw,_,rw⟩ := actual proj cover sat right
  have eq : l.object α u = l.object α w := by
    cases t with
    | iri a =>
      exact (ProjectedSequence.resource (s := .iri a) eu).trans
        (ProjectedSequence.resource (s := .iri a) ew).symm
    | bnode b =>
      exact (ProjectedSequence.resource (s := .bnode b) eu).trans
        (ProjectedSequence.resource (s := .bnode b) ew).symm
    | literal => exact SharedLiteral.equal sem α cu.2.2 cw.2.2 eu ew stableValue
    | tripleTerm => contradiction
  exact ⟨_,lu,eq.symm ▸ rw⟩

private theorem key_values {x y : Subject} {head : Term} {es : List Term}
    (read : RL.Collection (.ofList (links xs x y)) head es) :
    ∀ (w : Object) (ok : w.Projectable), w.project ok = head →
      ∃ qs, SeqIs i (l.object α w) qs ∧ ∀ q ∈ qs,
        ∃ z, i.iext q (denotSubject i α x) z ∧ i.iext q (denotSubject i α y) z := by
  induction read with
  | nil =>
    intro w _ eq
    exact ⟨[],ProjectedSequence.resource (s := .iri rdfNil) eq,by simp⟩
  | @cons s u tail es first rest _ ih =>
    intro w _ eq
    obtain ⟨first,ok⟩ := List.mem_filter.mp first
    have step := (List.mem_filter.mp rest).1
    obtain ⟨t,pt,et,_,_,edge⟩ := actual proj cover sat step
    obtain ⟨qs,seq,sharedTail⟩ := ih t pt et
    simp only [bne_self_eq_false,Bool.false_or] at ok
    cases u with
    | iri q =>
      have found := common sem proj cover sat (x := x) (y := y) (q := q) ok
      rw [ProjectedSequence.resource (s := s) eq]
      refine ⟨i.iIri q :: qs,⟨_,link proj cover sat (y := .iri q) first,edge,seq⟩,?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | mem
      · exact found
      · exact sharedTail r mem
    | _ => contradiction

private theorem typed {x c : Subject} (mem : member xs c x = true) :
    icext i (denotSubject i α x) (denotSubject i α c) := by
  simp only [member,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at mem
  rcases mem with rfl | hit
  · exact sem.tables.vocabulary.classes.thing.2 _
  · exact link proj cover sat hit

private theorem force {x y : Subject} (ok : forces xs x y = true) :
    denotSubject i α x = denotSubject i α y := by
  simp only [forces,List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,EnumerationCheck.hasReading_iff] at ok
  obtain ⟨⟨s,q,t⟩,hit,cert⟩ := ok
  rcases cert with ⟨⟨rfl,rfl⟩,joined⟩ | ⟨⟨⟨rfl,cx⟩,cy⟩,es,read⟩
  · cases s with
    | bnode => contradiction
    | iri u =>
      obtain ⟨z,a,b⟩ := common sem proj cover sat (x := x) (y := y) (q := u) joined
      have decl := link proj cover sat (y := .iri owlInverseFunctionalProperty) hit
      exact ((sem.tables.properties.inverseFunctional _).mp decl).2 _ _ z a b
  · obtain ⟨w,pw,ew,_,_,edge⟩ := actual proj cover sat hit
    obtain ⟨qs,seq,values⟩ := key_values sem proj cover sat read w pw ew
    have key := ((sem.tables.properties.hasKey _ _ qs seq).mp edge).2.2
    exact (keyCondition_iff _ _ qs).mp key _ _ (typed sem proj cover sat cx)
      (typed sem proj cover sat cy) values

private theorem conclusion {t : Statement} {ok : t.o.Projectable}
    (hit : claim xs (t.project ok) = true) : v.CoversStatement t ∧ Holds l α t := by
  obtain ⟨x,q,obj⟩ := t
  simp only [claim,Statement.project,resource_iff,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq] at hit
  obtain ⟨y,eq,cert⟩ := hit
  rcases cert with ⟨_,copy⟩ | ⟨⟨⟨rfl,sx⟩,sy⟩,forced⟩
  · have mem := of_decide_eq_true copy
    obtain ⟨w,pw,ew,cov,ip,_⟩ := actual proj cover sat mem
    have other := ew.trans eq
    refine ⟨⟨cov.1,cov.2.1,(covers_resource eq).mpr
      ((covers_resource other).mp cov.2.2)⟩,ip,?_⟩
    change i.iext (i.iIri q) (denotSubject i α x) (l.object α obj)
    rw [ProjectedSequence.resource (s := y) eq]
    exact link proj cover sat (y := y) (eq ▸ mem)
  · have pred := sem.names.1 owlSameAs (by unfold Names.owl; decide +kernel)
    refine ⟨⟨covered proj cover sat sx,pred,(covers_resource eq).mpr
      (covered proj cover sat sy)⟩,sem.tables.vocabulary.properties.sameAs.1,?_⟩
    change i.iext (i.iIri owlSameAs) (denotSubject i α x) (l.object α obj)
    rw [ProjectedSequence.resource (s := y) eq]
    exact (sem.tables.relations.sameAs _ _).mpr (force sem proj cover sat forced)

end

variable (o : JointDatatypes.Options) (iri : WfIri → Prop) (tag : String → Prop)
  (r : Reading) (multiple : Bool) {xs ys : List Triple}

theorem clash_sound (ok : clash xs = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
      ¬ Rdf2004.Consistent (JointDatatypes.rdf o iri tag r) multiple (· = g) := by
  simp only [clash,Bool.and_eq_true,List.any_eq_true,resource_iff,beq_iff_eq] at ok
  obtain ⟨⟨_,compatible⟩,⟨x,q,t⟩,hit,rfl,y,rfl,cert⟩ := ok
  refine ⟨AliasProjection.exists_compatible compatible,?_⟩
  intro g pg proj consistent
  obtain ⟨v,i,l,p,embed,sem,cover,α,sat⟩ := Rdf2004.consistent_singleton.mp consistent
  exact (sem.tables.relations.differentFrom _ _).mp
    (link proj cover sat (y := y) hit) (force sem proj cover sat cert)

theorem consequence_sound (ok : consequence xs ys = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    (∃ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
    ∀ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys →
      Rdf2004.Entails (JointDatatypes.rdf o iri tag r) multiple (· = g) (· = h) := by
  simp only [consequence,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨⟨_,source⟩,goal⟩,checked⟩ := ok
  refine ⟨AliasProjection.exists_compatible source,AliasProjection.exists_compatible goal,?_⟩
  rintro g pg proj h ph out v i l p embed sem premise h' eq
  subst h'
  obtain ⟨cover,α,sat⟩ := premise g rfl
  have each (t : Statement) (ht : h t) : v.CoversStatement t ∧ Holds l α t := by
    apply conclusion sem proj cover sat (ok := ph _ ht)
    apply checked
    rw [← GraphDen.mem_ofList,← out]
    exact Graph2004.mem_project_iff.mpr ⟨t,ht,rfl⟩
  exact ⟨fun t ht => (each t ht).1,α,fun t ht => (each t ht).2⟩

#print axioms clash_congr
#print axioms consequence_congr
#print axioms clash_sound
#print axioms consequence_sound

end L4Factoidal.OWL.RdfBased.SharedValueCheck
