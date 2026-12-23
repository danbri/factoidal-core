/-
Sufficient inconsistency certificates over finite presentations of RDF
graphs. Equal projected strings may come from different RDF 2004 terms.
The comparison is justified for both terms using vocabulary coverage
and the joint datatype map. Unrelated literals need no lexical tests.
-/
import L4Factoidal.OWL.RdfBased.DataClash
import L4Factoidal.OWL.RdfBased.StringIdentity
import L4Factoidal.OWL.RdfBased.SharedLiteral
import L4Factoidal.OWL.RdfBased.ProjectedSequence
import L4Factoidal.OWL.RdfBased.AliasProjection

namespace L4Factoidal.OWL.RdfBased.DataClashCheck
open L4Factoidal.RDF Spec2004 RL

private def stable : Term → Bool
  | .iri _ | .bnode _ => true
  | .literal w => SharedLiteral.stable w
  | .tripleTerm .. => false

/-- A shared object of two edges, either a negative assertion's target
and the assertion itself, or two disjoint properties of one subject. -/
def Pattern (g : GraphDen) : Prop :=
  (∃ z t u x p, (t = owlTargetValue ∨ t = owlTargetIndividual) ∧ stable u = true ∧
    (⟨z,t,u⟩ : Triple) ∈ g ∧ (⟨x,p,u⟩ : Triple) ∈ g ∧
    (⟨z,owlSourceIndividual,x.toTerm⟩ : Triple) ∈ g ∧
    (⟨z,owlAssertionProperty,.iri p⟩ : Triple) ∈ g) ∨
  (∃ p q x u, stable u = true ∧
    (⟨.iri p,owlPropertyDisjointWith,.iri q⟩ : Triple) ∈ g ∧
    (⟨x,p,u⟩ : Triple) ∈ g ∧ (⟨x,q,u⟩ : Triple) ∈ g)

private def scan (xs : List Triple) : Bool :=
  (xs.any fun t => (t.p == owlTargetValue || t.p == owlTargetIndividual) &&
    stable t.o && xs.any fun e => e.o == t.o &&
      decide ((⟨t.s,owlSourceIndividual,e.s.toTerm⟩ : Triple) ∈ xs) &&
      decide ((⟨t.s,owlAssertionProperty,.iri e.p⟩ : Triple) ∈ xs)) ||
  (xs.any fun d => d.p == owlPropertyDisjointWith &&
    xs.any fun e => d.s == .iri e.p && stable e.o &&
      xs.any fun f => d.o == .iri f.p && f.s == e.s && f.o == e.o)

theorem scan_iff (xs : List Triple) : scan xs = true ↔ Pattern (.ofList xs) := by
  simp only [scan,List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro (⟨⟨z,t,u⟩,target,⟨kind,ok⟩,⟨x,p,w⟩,edge,⟨rfl,source⟩,prop⟩ |
      ⟨⟨s,r,b⟩,apart,rfl,⟨x,p,u⟩,left,⟨rfl,ok⟩,⟨y,q,w⟩,right,⟨rfl,rfl⟩,rfl⟩)
    · exact .inl ⟨z,t,_,x,p,kind,ok,target,edge,source,prop⟩
    · exact .inr ⟨p,q,_,_,ok,apart,left,right⟩
  · rintro (⟨z,t,u,x,p,kind,ok,target,edge,source,prop⟩ | ⟨p,q,x,u,ok,apart,left,right⟩)
    · exact .inl ⟨_,target,⟨kind,ok⟩,_,edge,⟨rfl,source⟩,prop⟩
    · exact .inr ⟨_,apart,rfl,_,left,⟨rfl,ok⟩,_,right,⟨rfl,rfl⟩,rfl⟩

def check (xs : List Triple) : Bool := scan xs && AliasProjection.compatible xs

theorem check_congr {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,Bool.and_eq_true,scan_iff,GraphDen.ofList_eq_iff.mpr same,
    AliasProjection.compatible_congr same]

section
variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
  {r : Reading} {multiple : Bool} {i : RDF.Interp} {l : Assignment i} {v : Vocabulary}
  {p : Parameters i} {embed : JointDatatypes.Domain o → i.idom}
  {g : Graph2004} {pg : g.Projectable} {a : BnodeAssignment i.idom}
  (sem : Rdf2004.Interpretation (JointDatatypes.rdf o iri tag r) multiple v l p embed)
  (cover : v.Covers g) (sat : ∀ t, g t → Holds l a t)

include sat in
private theorem resource {s x : Subject} {q : WfIri}
    (hit : (⟨s,q,x.toTerm⟩ : Triple) ∈ g.project pg) :
    i.iext (i.iIri q) (denotSubject i a s) (denotSubject i a x) := by
  obtain ⟨u,_,eq,edge⟩ := ProjectedSequence.edge sat hit
  rwa [ProjectedSequence.resource (s := x) eq] at edge

include cover sat in
private theorem actual {x : Subject} {q : WfIri} {u : Term}
    (hit : (⟨x,q,u⟩ : Triple) ∈ g.project pg) :
    ∃ (w : Object) (ok : w.Projectable), w.project ok = u ∧ v.CoversObject w ∧
      i.iext (i.iIri q) (denotSubject i a x) (l.object a w) := by
  obtain ⟨⟨s',p',w⟩,ht,eq⟩ := Graph2004.mem_project_iff.mp hit
  have ⟨es,ep,eo⟩ := Triple.mk.inj eq
  subst x q
  exact ⟨w,pg _ ht,eo,(cover _ ht).2.2,(sat _ ht).2⟩

include sem cover sat in
private theorem common {x y : Subject} {q k : WfIri} {u : Term}
    (ok : stable u = true) (left : (⟨x,q,u⟩ : Triple) ∈ g.project pg)
    (right : (⟨y,k,u⟩ : Triple) ∈ g.project pg) :
    ∃ z, i.iext (i.iIri q) (denotSubject i a x) z ∧
      i.iext (i.iIri k) (denotSubject i a y) z := by
  obtain ⟨b,pb,eb,cb,hb⟩ := actual cover sat left
  obtain ⟨c,pc,ec,cc,hc⟩ := actual cover sat right
  have eq : l.object a b = l.object a c := by
    cases u with
    | iri j =>
      exact (ProjectedSequence.resource (s := .iri j) eb).trans
        (ProjectedSequence.resource (s := .iri j) ec).symm
    | bnode j =>
      exact (ProjectedSequence.resource (s := .bnode j) eb).trans
        (ProjectedSequence.resource (s := .bnode j) ec).symm
    | literal w => exact SharedLiteral.equal sem a cb cc eb ec ok
    | tripleTerm => contradiction
  exact ⟨_,hb,eq.symm ▸ hc⟩
end

theorem inconsistent (o : JointDatatypes.Options) (iri : WfIri → Prop)
    (tag : String → Prop) (r : Reading) (multiple : Bool)
    {g : Graph2004} {pg : g.Projectable} (hit : Pattern (g.project pg)) :
    ¬ Rdf2004.Consistent (JointDatatypes.rdf o iri tag r) multiple (· = g) := by
  intro model
  obtain ⟨v,i,l,p,embed,sem,cover,a,sat⟩ := Rdf2004.consistent_singleton.mp model
  rcases hit with ⟨z,t,u,x,q,kind,ok,target,edge,source,prop⟩ | ⟨q,k,x,u,ok,apart,left,right⟩
  · obtain ⟨_,value,positive⟩ := common sem cover sat ok target edge
    exact DataClash.negative sem.tables.properties kind (resource sat source)
      (resource sat (x := .iri q) prop) value positive
  · obtain ⟨_,e,f⟩ := common sem cover sat ok left right
    exact DataClash.disjoint sem.tables.relations (resource sat (x := .iri k) apart) e f

theorem sound (o : JointDatatypes.Options) (iri : WfIri → Prop)
    (tag : String → Prop) (r : Reading) (multiple : Bool)
    {xs : List Triple} (ok : check xs = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
      ¬ Rdf2004.Consistent (JointDatatypes.rdf o iri tag r) multiple (· = g) := by
  obtain ⟨hit,compatible⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨AliasProjection.exists_compatible compatible,?_⟩
  intro g pg eq
  apply inconsistent o iri tag r multiple (pg := pg)
  rw [eq]
  exact (scan_iff xs).mp hit

/-- Only compare xsd:string projections whose typed readings are
known. Two different lexical forms of a number can have equal values. -/
private def differentText : Term → Term → Bool
  | .literal w, .literal u =>
    w.val.datatype == xsdString && u.val.datatype == xsdString &&
      SharedLiteral.stable w && SharedLiteral.stable u &&
      w.val.lexicalForm != u.val.lexicalForm
  | _, _ => false

/-- A pair of different string values on the same subject violates
functionality. Inverse functionality and keys use the other direction. -/
def functional (xs : List Triple) : Bool :=
  (xs.any fun e =>
    decide ((⟨.iri e.p,rdfType,.iri owlFunctionalProperty⟩ : Triple) ∈ xs) &&
    xs.any fun f => f.s == e.s && f.p == e.p && differentText e.o f.o) &&
  AliasProjection.compatible xs

theorem functional_congr {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    functional xs = functional ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [functional,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    AliasProjection.compatible_congr same,same]

private theorem form {o : JointDatatypes.Options} {iri : WfIri → Prop}
    {tag : String → Prop} {r : Reading} {x : Object} {px : x.Projectable} {w : WfLiteral}
    (hx : x.project px = .literal w) (dt : w.val.datatype = xsdString)
    (ok : SharedLiteral.stable w = true) :
    StringIdentity.Form (JointDatatypes.rdf o iri tag r) x w.val.lexicalForm := by
  rcases SharedLiteral.string_cases hx dt with a | b
  · exact .inl a
  rw [SharedLiteral.stable,if_pos dt] at ok
  obtain ⟨d,value,entry,read⟩ := JointReadable.sound o iri tag r ok
  obtain ⟨k,hk,_,lex⟩ := (JointDatatypes.rdf o iri tag r).standard_entry xsdString (by decide)
  obtain rfl := Option.some.inj (hk.symm.trans entry)
  exact .inr ⟨b,value,(lex _).symm.trans read⟩

/-- Inconsistency in every RDF 2004 preimage, with at least one
preimage. No common choice of spelling for all occurrences is needed. -/
theorem functional_sound (o : JointDatatypes.Options) (iri : WfIri → Prop)
    (tag : String → Prop) (r : Reading) (multiple : Bool)
    {xs : List Triple} (ok : functional xs = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
      ¬ Rdf2004.Consistent (JointDatatypes.rdf o iri tag r) multiple (· = g) := by
  simp only [functional,Bool.and_eq_true,List.any_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨s,q,u⟩,left,kind,⟨t,k,w⟩,right,⟨rfl,rfl⟩,diff⟩,compatible⟩ := ok
  cases u <;> cases w <;> try contradiction
  simp only [differentText,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at diff
  obtain ⟨⟨⟨⟨dt,du⟩,st⟩,su⟩,ne⟩ := diff
  refine ⟨AliasProjection.exists_compatible compatible,?_⟩
  intro g pg eq model
  obtain ⟨v,i,l,p,embed,sem,cover,a,sat⟩ := Rdf2004.consistent_singleton.mp model
  have hit (z : Triple) (h : z ∈ xs) : z ∈ g.project pg := by rw [eq]; exact h
  have func := resource sat (x := .iri owlFunctionalProperty) (hit _ kind)
  obtain ⟨x,px,ex,cx,hx⟩ := actual cover sat (hit _ left)
  obtain ⟨y,py,ey,cy,hy⟩ := actual cover sat (hit _ right)
  exact ne (StringIdentity.functional sem a func cx cy (form ex dt st) (form ey du su) hx hy)

#print axioms functional_congr
#print axioms functional_sound
#print axioms scan_iff
#print axioms check_congr
#print axioms inconsistent
#print axioms sound
end L4Factoidal.OWL.RdfBased.DataClashCheck
