/-
A sufficient test for positive entailment under OWL 2 RDF-Based
Semantics, Definition 4.5. Reuse the RL collection walk only as a
source of witnesses for SeqIs. No assumption about RL membership,
unique list readings or distinct denotations enters the proof.
-/
import L4Factoidal.OWL.RdfBased.OneOfLaws
import L4Factoidal.OWL.RdfBased.LegacyScope
import L4Factoidal.OWL.RdfBased.ResourceOrder
import L4Factoidal.OWL.RLTheorems

namespace L4Factoidal.OWL.RdfBased.OneOfCheck
open L4Factoidal.RDF RL OneOfLaws BooleanLaws
open SharedRestrictionCheck (resourceOnly graph2004 compatible_resource project_resource)

variable {xs xs' ys ys' : List Triple} {i : RDF.Interp} {p : Parameters i}
  {a : BnodeAssignment i.idom}

private structure Reading where
  name : Term
  items : List Term

/-- Each distinct-cell reading needs at most one step per rest
triple, plus the terminal nil step. The RL walk stops at rdf:nil,
even if that node has outgoing first and rest edges. -/
private def readings (xs : List Triple) : List Reading :=
  let g := xs.eraseDups
  let fuel := (g.filter fun t => t.p == rdfRest).length + 1
  (g.filter fun t => t.p == owlOneOf).flatMap fun t =>
    (listSeqs g t.o fuel).map fun es => ⟨t.s.toTerm,es⟩

private theorem unique (ts : List Triple) : ts.eraseDups.Nodup := by
  match ts with
  | [] => simp
  | t :: rest =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, unique (rest.filter fun z => !z == t)⟩
termination_by ts.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem readings_congr (same : ∀ t, t ∈ xs ↔ t ∈ xs') (r : Reading) :
    r ∈ readings xs ↔ r ∈ readings xs' := by
  have perm : xs.eraseDups.Perm xs'.eraseDups := by
    apply (List.perm_ext_iff_of_nodup (unique _) (unique _)).mpr
    simp only [List.mem_eraseDups,same,implies_true]
  have len := (perm.filter fun t => t.p == rdfRest).length_eq
  have den (s es) : ListDenotes xs.eraseDups s es ↔ ListDenotes xs'.eraseDups s es :=
    ⟨ListDenotes.mono (fun _ => perm.mem_iff.mp),ListDenotes.mono (fun _ => perm.mem_iff.mpr)⟩
  simp only [readings,List.mem_flatMap,List.mem_filter,List.mem_map,listSeqs_iff,len,
    perm.mem_iff,den]

private def Valid (i : RDF.Interp) (a : BnodeAssignment i.idom) (rs : List Reading) : Prop :=
  ∀ r ∈ rs, Enumeration i (denotTerm i a r.name) (r.items.map (denotTerm i a))

private theorem readings_valid (tables : SemanticTables i p)
    (holds : GraphDen.HoldsAll i a (.ofList xs)) : Valid i a (readings xs) := by
  have all : GraphDen.HoldsAll i a (.ofList xs.eraseDups) :=
    fun t mem => holds _ (List.mem_eraseDups.mp mem)
  intro r hr
  simp only [readings,List.mem_flatMap,List.mem_filter,beq_iff_eq,List.mem_map] at hr
  obtain ⟨⟨c,q,s⟩,⟨ht,rfl⟩,es,read,rfl⟩ := hr
  apply enumeration tables.boolean (collection_seqIs all (listSeqs_sound _ _ _ read).collection)
  cases c <;> exact all _ ht

private def sub (rs : List Reading) (x y : Term) : Bool :=
  rs.any fun l => l.name == x && rs.any fun r =>
    r.name == y && l.items.all fun u => decide (u ∈ r.items)

private def member (xs : List Triple) (rs : List Reading) (x : Subject) (y : Term) : Bool :=
  (rs.any fun r => r.name == y && decide (x.toTerm ∈ r.items)) ||
  (xs.any fun t => t.s == x && t.p == rdfType && sub rs t.o y)

private def bound (xs : List Triple) (rs : List Reading) (x : Subject) (q : WfIri) : Bool :=
  rs.any fun r =>
    decide ((⟨x,q,r.name⟩ : Triple) ∈ xs) &&
    r.items.all fun u => r.items.all fun v => u == v

private def prove (xs : List Triple) (rs : List Reading) (t : Triple) : Bool :=
  decide (t ∈ xs) ||
    (t.p == rdfType && member xs rs t.s t.o) ||
    (t.p == rdfsSubClassOf && sub rs t.s.toTerm t.o) ||
    (t.p == owlEquivalentClass && sub rs t.s.toTerm t.o && sub rs t.o t.s.toTerm) ||
    (t.p == rdfType && t.o == .iri owlFunctionalProperty && bound xs rs t.s rdfsRange) ||
    (t.p == rdfType && t.o == .iri owlInverseFunctionalProperty && bound xs rs t.s rdfsDomain)

variable {rs : List Reading}

private theorem sub_sound (valid : Valid i a rs) {x y : Term} (ok : sub rs x y = true) :
    Inclusion i (denotTerm i a x) (denotTerm i a y) := by
  simp only [sub,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    decide_eq_true_eq] at ok
  obtain ⟨l,hl,rfl,r,hr,rfl,inc⟩ := ok
  exact widen (valid _ hl) (valid _ hr) (fun {_} => inc _)

private theorem member_sound (valid : Valid i a rs)
    (holds : GraphDen.HoldsAll i a (.ofList xs)) {x : Subject} {y : Term}
    (ok : member xs rs x y = true) : icext i (denotSubject i a x) (denotTerm i a y) := by
  simp only [member,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq] at ok
  rcases ok with ⟨r,hr,rfl,hit⟩ | ⟨⟨s,p,o⟩,hit,⟨rfl,rfl⟩,inc⟩
  · apply ((valid r hr).member _).mpr
    have eq : denotSubject i a x = denotTerm i a x.toTerm := by cases x <;> rfl
    rw [eq]
    exact List.mem_map_of_mem hit
  · exact (sub_sound valid inc).member _ (holds _ hit)

private theorem bound_sound (valid : Valid i a rs)
    (holds : GraphDen.HoldsAll i a (.ofList xs)) {x : Subject} {q : WfIri}
    (ok : bound xs rs x q = true) :
    ∃ c es, Enumeration i c es ∧ Uniform es ∧ i.iext (i.iIri q) (denotSubject i a x) c := by
  simp only [bound,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    beq_iff_eq] at ok
  obtain ⟨r,hr,edge,one⟩ := ok
  exact ⟨_,_,valid _ hr,Uniform.map one _,holds _ edge⟩

private theorem prove_sound (tables : SemanticTables i p) (valid : Valid i a rs)
    (holds : GraphDen.HoldsAll i a (.ofList xs)) {t : Triple}
    (ok : prove xs rs t = true) : TripleHolds i a t := by
  obtain ⟨x,q,y⟩ := t
  have same : denotTerm i a x.toTerm = denotSubject i a x := by cases x <;> rfl
  simp only [prove,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  rcases ok with ((((mem | ⟨rfl,yes⟩) | ⟨rfl,yes⟩) | ⟨⟨rfl,fwd⟩,back⟩) |
    ⟨⟨rfl,rfl⟩,ok⟩) | ⟨⟨rfl,rfl⟩,ok⟩
  · exact holds _ mem
  · exact member_sound valid holds yes
  · simpa only [TripleHolds,same] using (sub_sound valid yes).subclass tables.relations
  · simpa only [TripleHolds,same] using
      (sub_sound valid fwd).equivalent (sub_sound valid back) tables.relations
  · obtain ⟨_,_,decl,one,rng⟩ := bound_sound valid holds ok
    exact decl.range_functional tables one rng
  · obtain ⟨_,_,decl,one,dom⟩ := bound_sound valid holds ok
    exact decl.domain_inverseFunctional tables one dom

/-- Require a premise enumeration and a proof for every conclusion
triple. A missed witness gives no evidence for a negative answer. -/
def check (xs ys : List Triple) : Bool :=
  (xs.any fun t => t.p == owlOneOf) && resourceOnly xs && resourceOnly ys &&
    ys.all (Legacy.inScope xs) && ys.all (prove xs (readings xs))

theorem check_congr (source : ∀ t, t ∈ xs ↔ t ∈ xs') (target : ∀ t, t ∈ ys ↔ t ∈ ys') :
    check xs ys = check xs' ys' := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,Legacy.resource_congr source,Legacy.resource_congr target,
    Legacy.scope_congr source,prove,member,sub,bound,Bool.and_eq_true,Bool.or_eq_true,
    List.all_eq_true,List.any_eq_true,decide_eq_true_eq,source,target,readings_congr source]

theorem proves (tables : SemanticTables i p) (holds : GraphDen.HoldsAll i a (.ofList xs))
    (ok : check xs ys = true) : GraphDen.HoldsAll i a (.ofList ys) :=
  fun t mem => prove_sound tables (readings_valid tables holds) holds
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 t mem)

theorem entails {A : Type} (D : Rdf2004.Specification A) (multiple : Bool)
    (ok : check xs ys = true) (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) :
    Rdf2004.Entails D multiple (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  rintro v i l p e sem sat _ rfl
  have rdf := sem.rdf.toRdfs
  obtain ⟨cover,model⟩ := (rdf.toRdf.satisfies_project (compatible_resource hx l)).mp (sat _ rfl)
  apply (rdf.toRdf.satisfies_project (compatible_resource hy l)).mpr
  have scope := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  refine ⟨Legacy.covered cover rdf sem.names scope,?_⟩
  rw [project_resource] at model ⊢
  obtain ⟨α,holds⟩ := model
  exact ⟨α,proves sem.tables holds ok⟩

#print axioms readings_congr
#print axioms readings_valid
#print axioms check_congr
#print axioms proves
#print axioms entails
end L4Factoidal.OWL.RdfBased.OneOfCheck
