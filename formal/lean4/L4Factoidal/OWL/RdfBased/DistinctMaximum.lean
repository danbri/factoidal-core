/-
OWL 2 RDF-Based Semantics (2012), Tables 5.6 and 5.9.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

An explicit maximum and a family of pairwise different successors
can contradict membership of a restriction. Counting is over denoted
resources. A witness list is useful only after establishing that its
different positions denote distinct successors in one assignment.
-/
import L4Factoidal.OWL.RdfBased.MaximumNumerals
import L4Factoidal.OWL.RdfBased.AliasProjection
import L4Factoidal.OWL.RdfBased.ProjectedSequence
import L4Factoidal.OWL.RdfBased.ResourceOrder

namespace L4Factoidal.OWL.RdfBased.DistinctMaximum
open L4Factoidal.RDF Spec2004 RL

/-- Relational evidence between each pair of positions gives the
injection needed to refute a maximum of `n`. -/
theorem enough {A B : Type} (f : A → B) {P : B → Prop} {R : A → A → Prop}
    {ws : List A} {n : Nat} (qualifies : ∀ a ∈ ws, P (f a))
    (apart : ∀ a b, R a b → f a ≠ f b) (pairs : ws.Pairwise R) (size : n < ws.length) :
    Direct.AtLeast (n + 1) P := by
  have idx (j : Fin (n+1)) : j.val < ws.length := Nat.lt_of_lt_of_le j.isLt size
  refine ⟨fun j => f (ws.get ⟨j.val,idx j⟩),?_,fun j => qualifies _ (List.get_mem _ _)⟩
  intro j k eq
  rcases Nat.lt_trichotomy j.val k.val with lt | same | gt
  · exact (apart _ _ (List.pairwise_iff_getElem.mp pairs _ _ (idx j) (idx k) lt) eq).elim
  · exact Fin.ext same
  · exact (apart _ _ (List.pairwise_iff_getElem.mp pairs _ _ (idx k) (idx j) gt) eq.symm).elim

/-! ## Witness verification and proposal -/

private def apart (ts : List Triple) (a b : Subject) : Bool :=
  decide ((⟨a,owlDifferentFrom,b.toTerm⟩ : Triple) ∈ ts) ||
  decide ((⟨b,owlDifferentFrom,a.toTerm⟩ : Triple) ∈ ts)

private def permits (ts : List Triple) (c : Option Subject) (a : Subject) : Bool :=
  match c with
  | none => true
  | some k => decide ((⟨a,rdfType,k.toTerm⟩ : Triple) ∈ ts)

/-- Try only bounds smaller than the supplied family. In particular
no allocation depends on the size of a numeral in the graph. -/
private def verify (ts : List Triple) (x : Subject) (q : WfIri) (c : Option Subject)
    (t : Term) (ws : List Subject) : Bool :=
  ws.all (fun a => decide ((⟨x,q,a.toTerm⟩ : Triple) ∈ ts) && permits ts c a) &&
  decide (ws.Pairwise (fun a b => apart ts a b = true)) &&
  (List.range ws.length).any (MaximumNumerals.checkTerm t)

/-- A greedy proposal can miss a larger pairwise different family.
Its only role is to supply a candidate to `verify`. -/
private def propose (ts : List Triple) (x : Subject) (q : WfIri)
    (c : Option Subject) : List Subject :=
  ts.foldl (fun ws t =>
    if t.s == x && t.p == q then
      match t.o.toSubject? with
      | some a => if permits ts c a && ws.all (apart ts a) then a :: ws else ws
      | none => ws
    else ws) []

private def named (t : Term) (f : WfIri → Bool) : Bool :=
  match t with
  | .iri u => f u
  | _ => false

private theorem named_iff (t : Term) (f : WfIri → Bool) :
    named t f = true ↔ ∃ u, t = .iri u ∧ f u = true := by
  cases t <;> simp [named]

private def resource (o : Term) (f : Subject → Bool) : Bool := o.toSubject?.any f

private theorem resource_iff (o : Term) (f : Subject → Bool) :
    resource o f = true ↔ ∃ s, o = s.toTerm ∧ f s = true := by
  have eq (s : Subject) : o.toSubject? = some s ↔ o = s.toTerm := by
    cases o <;> cases s <;> simp [Term.toSubject?,Subject.toTerm]
  simp only [resource,Option.any_eq_true,eq]

private def candidate (xs : List Triple) (t : Triple) : Bool :=
  (t.p == owlMaxCardinality || t.p == owlMaxQualifiedCardinality) &&
    xs.any fun m => m.p == rdfType && m.o == t.s.toTerm

private def scan (ts : List Triple) (t : Triple) : Bool :=
  (t.p == owlMaxCardinality || t.p == owlMaxQualifiedCardinality) &&
  ts.any fun m => m.p == rdfType && m.o == t.s.toTerm &&
  ts.any fun prop => prop.s == t.s && prop.p == owlOnProperty && named prop.o fun q =>
    (t.p == owlMaxCardinality && verify ts m.s q none t.o (propose ts m.s q none)) ||
    (t.p == owlMaxQualifiedCardinality &&
      ts.any fun decl => decl.s == t.s && decl.p == owlOnClass && resource decl.o fun c =>
        verify ts m.s q (some c) t.o (propose ts m.s q (some c)))

/-- Order only the resource projection used to propose successors.
The bound itself is always read from the full graph. -/
private def rows (xs : List Triple) : List Triple :=
  Legacy.ordered (xs.filter fun t => SharedRestrictionCheck.resourceOnly [t])

private theorem subset {xs : List Triple} {t : Triple} (h : t ∈ rows xs) : t ∈ xs :=
  (List.mem_filter.mp ((Legacy.mem_ordered _ _).mp h)).1

private theorem rows_congr {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    rows xs = rows ys := by
  apply Legacy.ordered_congr
  · simp only [List.mem_filter,same,implies_true]
  · apply List.all_eq_true.mpr
    intro t ht
    exact (Bool.and_eq_true_iff.mp (List.mem_filter.mp ht).2).1

def clash (xs : List Triple) : Bool :=
  xs.any (candidate xs) && AliasProjection.compatible xs && xs.any (scan (rows xs))

theorem clash_congr {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    clash xs = clash ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [clash,candidate,Bool.and_eq_true,List.any_eq_true,same,rows_congr same,
    AliasProjection.compatible_congr same]

/-! ## One assignment in any preimage of the graph -/

section
variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
  {r : Reading} {multiple : Bool} {i : RDF.Interp} {l : Assignment i} {v : Vocabulary}
  {p : Parameters i} {embed : JointDatatypes.Domain o → i.idom}
  {g : Graph2004} {pg : g.Projectable} {xs : List Triple} {α : BnodeAssignment i.idom}
  (sem : Rdf2004.Interpretation (JointDatatypes.rdf o iri tag r) multiple v l p embed)
  (proj : g.project pg = .ofList xs) (cover : v.Covers g) (sat : ∀ t, g t → Holds l α t)

include proj sat

private theorem link {s a : Subject} {q : WfIri}
    (hit : (⟨s,q,a.toTerm⟩ : Triple) ∈ rows xs) :
    i.iext (i.iIri q) (denotSubject i α s) (denotSubject i α a) := by
  have orig := subset hit
  rw [← GraphDen.mem_ofList,← proj] at orig
  obtain ⟨obj,ok,eq,edge⟩ := ProjectedSequence.edge sat orig
  rw [ProjectedSequence.resource (s := a) eq] at edge
  exact edge

include sem

private theorem many {x : Subject} {q : WfIri} {c : Option Subject} {t : Term}
    {ws : List Subject} {P : i.idom → Prop}
    (ok : verify (rows xs) x q c t ws = true)
    (qual : ∀ a : Subject, i.iext (i.iIri q) (denotSubject i α x) (denotSubject i α a) →
      permits (rows xs) c a = true → P (denotSubject i α a)) :
    ∃ n, MaximumNumerals.checkTerm t n = true ∧ Direct.AtLeast (n + 1) P := by
  simp only [verify,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    List.any_eq_true,List.mem_range] at ok
  obtain ⟨⟨edges,pairs⟩,n,size,number⟩ := ok
  refine ⟨n,number,enough (denotSubject i α) ?_ ?_ pairs size⟩
  · exact fun a ha => qual a (link proj sat (edges a ha).1) (edges a ha).2
  · intro a b diff
    simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at diff
    rcases diff with ab | ba
    · exact (sem.tables.relations.differentFrom _ _).mp (link proj sat ab)
    · exact Ne.symm ((sem.tables.relations.differentFrom _ _).mp (link proj sat ba))

include cover

private theorem number {z : Subject} {k : WfIri} {t : Term} {n : Nat}
    (bound : (⟨z,k,t⟩ : Triple) ∈ xs) (ok : MaximumNumerals.checkTerm t n = true) :
    i.iext (i.iIri k) (denotSubject i α z) (p.numbers.value n) := by
  rw [← GraphDen.mem_ofList,← proj,Graph2004.mem_project_iff] at bound
  obtain ⟨⟨s,q,obj⟩,ht,eq⟩ := bound
  have ⟨es,ep,eo⟩ := Triple.mk.inj eq
  subst z k
  rw [← MaximumNumerals.term (a := α) sem (cover _ ht).2.2 eo ok]
  exact (sat _ ht).2

private theorem contradiction_of_scan {t : Triple} (bound : t ∈ xs)
    (hit : scan (rows xs) t = true) : False := by
  obtain ⟨z,k,u⟩ := t
  simp only [scan,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,
    resource_iff,named_iff] at hit
  obtain ⟨_,⟨x,_,_⟩,mem,⟨rfl,rfl⟩,⟨_,_,_⟩,decl,⟨rfl,rfl⟩,q,rfl,kind⟩ := hit
  have member := link proj sat mem
  have prop := link proj sat (a := .iri q) decl
  rcases kind with ⟨rfl,ok⟩ | ⟨rfl,⟨_,_,_⟩,onClass,⟨rfl,rfl⟩,c,rfl,ok⟩
  · obtain ⟨n,num,large⟩ := many sem proj sat (P := i.iext (i.iIri q) (denotSubject i α x))
      ok (fun _ edge _ => edge)
    have value := number sem proj cover sat bound num
    exact (sem.tables.restrictions.cardinality .maximum _ n _ value prop _).mp member large
  · have typed := link proj sat onClass
    obtain ⟨n,num,large⟩ := many sem proj sat
      (P := fun a => i.iext (i.iIri q) (denotSubject i α x) a ∧ icext i a (denotSubject i α c))
      ok (fun a edge ha => ⟨edge,link proj sat (s := a) (a := c) (q := rdfType)
        (of_decide_eq_true ha)⟩)
    have value := number sem proj cover sat bound num
    exact (sem.tables.restrictions.onClass .maximum _ n _ _ value prop typed _).mp member large

end

theorem clash_sound (o : JointDatatypes.Options) (iri : WfIri → Prop) (tag : String → Prop)
    (r : Reading) (multiple : Bool) {xs : List Triple} (ok : clash xs = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
      ¬ Rdf2004.Consistent (JointDatatypes.rdf o iri tag r) multiple (· = g) := by
  simp only [clash,Bool.and_eq_true,List.any_eq_true] at ok
  obtain ⟨⟨_,compatible⟩,t,bound,hit⟩ := ok
  refine ⟨AliasProjection.exists_compatible compatible,?_⟩
  intro g pg proj consistent
  obtain ⟨v,i,l,p,embed,sem,cover,α,sat⟩ := Rdf2004.consistent_singleton.mp consistent
  exact contradiction_of_scan sem proj cover sat bound hit

#print axioms enough
#print axioms clash_congr
#print axioms clash_sound

end L4Factoidal.OWL.RdfBased.DistinctMaximum
