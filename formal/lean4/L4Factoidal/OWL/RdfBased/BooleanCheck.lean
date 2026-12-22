/-
A one-sided proof search for OWL 2 RDF-Based Semantics, Definition 4.5.
BooleanLaws supplies the class extension consequences. The finite search
examines one full sequence per declaration and never infers a result
from a prefix. A miss says nothing about non-entailment.
-/
import L4Factoidal.OWL.RdfBased.BooleanLaws
import L4Factoidal.OWL.RdfBased.LegacyScope
import L4Factoidal.OWL.RdfBased.ResourceOrder

namespace L4Factoidal.OWL.RdfBased.BooleanCheck
open L4Factoidal.RDF RL BooleanLaws
open SharedRestrictionCheck (resourceOnly graph2004 compatible_resource project_resource)

variable {xs ys : List Triple} {i : RDF.Interp} {p : Parameters i}
  {a : BnodeAssignment i.idom}

/-- Follow a single path through the canonical presentation. A cycle
without a selected exit consumes the budget and contributes no proof.
The semantic Collection relation allows other paths as well. -/
private def read (xs : List Triple) : Nat → Term → Option (List Term)
  | 0,_ => none
  | n+1,h => if h = .iri rdfNil then some [] else do
      let f ← xs.find? fun t => t.s.toTerm == h && t.p == rdfFirst
      let r ← xs.find? fun t => t.s == f.s && t.p == rdfRest
      let tail ← read xs n r.o
      some (f.o :: tail)

private theorem read_sound {n : Nat} {h : Term} {cs : List Term}
    (ok : read xs n h = some cs) : Collection (.ofList xs) h cs := by
  induction n generalizing h cs with
  | zero => contradiction
  | succ n ih =>
    rw [read] at ok
    split at ok
    · subst h
      cases ok
      exact .nil
    · simp only [bind,Option.bind_eq_some_iff,Option.some.injEq] at ok
      obtain ⟨⟨s,b,e⟩,first,⟨u,q,t⟩,rest,tail,found,rfl⟩ := ok
      have hf := List.find?_some first
      have hr := List.find?_some rest
      simp only [Bool.and_eq_true,beq_iff_eq] at hf hr
      obtain ⟨rfl,rfl⟩ := hf
      obtain ⟨rfl,rfl⟩ := hr
      exact .cons (List.mem_of_find?_eq_some first) (List.mem_of_find?_eq_some rest) (ih found)

private structure Expression where
  name : Term
  operands : List Term

private def expressions (xs : List Triple) (q : WfIri) : List Expression :=
  xs.flatMap fun t =>
    if t.p = q then
      match read xs (xs.length + 1) t.o with
      | none => []
      | some cs => [⟨t.s.toTerm,cs⟩]
    else []

private theorem expression_sound (holds : GraphDen.HoldsAll i a (.ofList xs))
    {q : WfIri} {e : Expression} (mem : e ∈ expressions xs q) :
    ∃ s, SeqIs i s (e.operands.map (denotTerm i a)) ∧
      i.iext (i.iIri q) (denotTerm i a e.name) s := by
  obtain ⟨⟨x,b,h⟩,t,decl⟩ := List.mem_flatMap.mp mem
  split at decl
  · rename_i pred
    change b = q at pred
    subst b
    split at decl
    · contradiction
    · rename_i cs found
      cases List.mem_singleton.mp decl
      refine ⟨_,collection_seqIs holds (read_sound found),?_⟩
      cases x <;> exact holds _ t
  · contradiction

private structure Index where
  meets : List Expression
  joins : List Expression

private def index (xs : List Triple) : Index :=
  ⟨expressions xs owlIntersectionOf,expressions xs owlUnionOf⟩

private structure Valid (i : RDF.Interp) (a : BnodeAssignment i.idom) (b : Index) : Prop where
  meet : ∀ e ∈ b.meets,
    Intersection i (denotTerm i a) (denotTerm i a e.name) e.operands
  join : ∀ e ∈ b.joins,
    BooleanLaws.Union i (denotTerm i a) (denotTerm i a e.name) e.operands

private theorem index_valid (tables : SemanticTables i p)
    (holds : GraphDen.HoldsAll i a (.ofList xs)) : Valid i a (index xs) := by
  constructor
  · intro e mem
    obtain ⟨_,seq,edge⟩ := expression_sound holds (q := owlIntersectionOf) mem
    exact BooleanLaws.intersection tables.boolean seq edge
  · intro e mem
    obtain ⟨_,seq,edge⟩ := expression_sound holds (q := owlUnionOf) mem
    exact BooleanLaws.union tables.boolean seq edge

private def sub (b : Index) (x y : Term) : Bool :=
  (b.meets.any fun e => e.name == x && (decide (y ∈ e.operands) ||
    b.meets.any fun d => d.name == y && d.operands.all fun c => decide (c ∈ e.operands))) ||
  (b.joins.any fun e => e.name == y && (decide (x ∈ e.operands) ||
    b.joins.any fun d => d.name == x && d.operands.all fun c => decide (c ∈ e.operands)))

variable {b : Index}

private theorem sub_sound (valid : Valid i a b) {x y : Term} (ok : sub b x y = true) :
    Inclusion i (denotTerm i a x) (denotTerm i a y) := by
  simp only [sub,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq,List.all_eq_true] at ok
  rcases ok with ⟨e,he,rfl,mem|⟨d,hd,rfl,part⟩⟩ | ⟨e,he,rfl,mem|⟨d,hd,rfl,part⟩⟩
  · exact (valid.meet e he).operand mem
  · exact (valid.meet e he).weaken (valid.meet d hd) (fun {_} => part _)
  · exact (valid.join e he).operand mem
  · exact (valid.join d hd).widen (valid.join e he) (fun {_} => part _)

private def member (xs : List Triple) (b : Index) (x : Subject) (y : Term) : Bool :=
  (b.meets.any fun e => e.name == y &&
    e.operands.all fun c => decide ((⟨x,rdfType,c⟩ : Triple) ∈ xs)) ||
  (xs.any fun t => t.s == x && t.p == rdfType && sub b t.o y)

private theorem member_sound (valid : Valid i a b)
    (holds : GraphDen.HoldsAll i a (.ofList xs)) {x : Subject} {y : Term}
    (ok : member xs b x y = true) : icext i (denotSubject i a x) (denotTerm i a y) := by
  simp only [member,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq,List.all_eq_true] at ok
  rcases ok with ⟨e,he,rfl,each⟩ | ⟨⟨s,p,o⟩,hit,⟨rfl,rfl⟩,inc⟩
  · exact ((valid.meet e he).member _).mpr fun c mem => holds _ (each c mem)
  · exact (sub_sound valid inc).member _ (holds _ hit)

private def prove (xs : List Triple) (b : Index) (t : Triple) : Bool :=
  decide (t ∈ xs) ||
    (t.p == rdfType && member xs b t.s t.o) ||
    (t.p == rdfsSubClassOf && sub b t.s.toTerm t.o) ||
    (t.p == owlEquivalentClass && sub b t.s.toTerm t.o && sub b t.o t.s.toTerm)

private theorem prove_sound (tables : SemanticTables i p) (valid : Valid i a b)
    (holds : GraphDen.HoldsAll i a (.ofList xs)) {t : Triple}
    (ok : prove xs b t = true) : TripleHolds i a t := by
  obtain ⟨x,q,y⟩ := t
  have same : denotTerm i a x.toTerm = denotSubject i a x := by cases x <;> rfl
  simp only [prove,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  rcases ok with ((mem | ⟨rfl,yes⟩) | ⟨rfl,yes⟩) | ⟨⟨rfl,fwd⟩,back⟩
  · exact holds _ mem
  · exact member_sound valid holds yes
  · simpa only [TripleHolds,same] using (sub_sound valid yes).subclass tables.relations
  · simpa only [TripleHolds,same] using
      (sub_sound valid fwd).equivalent (sub_sound valid back) tables.relations

/-- Evaluate every goal against the same premise and assignment.
Canonical order only selects a witness when several readings exist. -/
def check (xs ys : List Triple) : Bool :=
  resourceOnly xs && resourceOnly ys && ys.all (Legacy.inScope xs) &&
    let g := Legacy.ordered xs
    let b := index g
    ys.all (prove g b)

theorem check_congr {xs' ys' : List Triple}
    (source : ∀ t, t ∈ xs ↔ t ∈ xs') (target : ∀ t, t ∈ ys ↔ t ∈ ys') :
    check xs ys = check xs' ys' := by
  unfold check
  rw [← Legacy.resource_congr source,Legacy.resource_congr target,Legacy.scope_congr source]
  by_cases hx : resourceOnly xs = true
  · rw [Legacy.ordered_congr source hx]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,List.all_eq_true,target]
  · simp [hx]

theorem proves (tables : SemanticTables i p) (holds : GraphDen.HoldsAll i a (.ofList xs))
    (ok : check xs ys = true) : GraphDen.HoldsAll i a (.ofList ys) := by
  have ordered : GraphDen.HoldsAll i a (.ofList (Legacy.ordered xs)) :=
    fun t hit => holds t ((Legacy.mem_ordered t xs).mp hit)
  have valid := index_valid tables ordered
  intro t mem
  exact prove_sound tables valid ordered (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 t mem)

/-- Definition 4.5 with arbitrary datatype map and tuple option. -/
theorem entails {A : Type} (D : Rdf2004.Specification A) (multiple : Bool)
    (ok : check xs ys = true)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) :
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

#print axioms read_sound
#print axioms index_valid
#print axioms sub_sound
#print axioms member_sound
#print axioms check_congr
#print axioms proves
#print axioms entails
end L4Factoidal.OWL.RdfBased.BooleanCheck
