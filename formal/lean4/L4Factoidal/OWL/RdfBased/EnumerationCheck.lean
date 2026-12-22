/-
A client of OWL 2 RDF-Based Semantics, Tables 5.2, 5.5 and 5.8.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A class containing the whole resource domain cannot be a finite
enumeration. Negative property assertions force an infinite domain
even before interpreting the standard datatypes.
-/
import L4Factoidal.OWL.RdfBased.ResourceOrder
import L4Factoidal.OWL.RdfBased.NegativeInfinity
import L4Factoidal.OWL.RLSemantics
import L4Factoidal.OWL.RLTheorems

namespace L4Factoidal.OWL.RdfBased.EnumerationCheck
open L4Factoidal.RDF RL SharedRestrictionCheck
open L4Factoidal.RDFS (rdfsResource)

/-! ## Existence of a finite reading

Work backwards from rdf:nil. Each round keeps the rdf:rest triples
whose source has a first element and whose tail already has a reading.
There is no need to materialise all the choices of elements or tails. -/

private def links (g : List Triple) : List Triple :=
  g.filter fun t => t.p == rdfRest && g.any fun u => u.s == t.s && u.p == rdfFirst

private def reaches (known : List Triple) (x : Term) : Bool :=
  x == .iri rdfNil || known.any fun t => t.s.toTerm == x

private def step (edges known : List Triple) : List Triple :=
  edges.filter fun t => reaches known t.o

private def rounds (edges : List Triple) : Nat → List Triple
  | 0 => []
  | n+1 => step edges (rounds edges n)

private theorem step_mono (edges : List Triple) {xs ys : List Triple}
    (h : xs.Sublist ys) : (step edges xs).Sublist (step edges ys) := by
  have grows (x : Term) (old : reaches xs x = true) : reaches ys x = true := by
    simp only [reaches,Bool.or_eq_true,List.any_eq_true] at old ⊢
    exact old.imp_right fun ⟨t,mem,eq⟩ => ⟨t,h.subset mem,eq⟩
  induction edges with
  | nil => exact .slnil
  | cons t ts ih =>
    unfold step at *
    rw [List.filter_cons,List.filter_cons]
    by_cases hit : reaches xs t.o = true
    · rw [if_pos hit,if_pos (grows _ hit)]
      exact .cons_cons _ ih
    · rw [if_neg hit]
      split
      · exact .cons _ ih
      · exact ih

private theorem growth (edges : List Triple) (n : Nat) :
    (rounds edges n).Sublist (rounds edges (n+1)) := by
  induction n with
  | zero => exact List.nil_sublist _
  | succ n ih => exact step_mono edges ih

/-- Every strict round adds a link. Once one round is unchanged, so
are all later rounds. The bound depends only on the input graph. -/
private theorem fixed (edges : List Triple) :
    rounds edges edges.length = step edges (rounds edges edges.length) := by
  have strict (n : Nat) (ne : rounds edges n ≠ rounds edges (n+1)) :
      n+1 ≤ (rounds edges (n+1)).length := by
    have lt : (rounds edges n).length < (rounds edges (n+1)).length :=
      Nat.lt_of_not_ge fun le => ne ((growth edges n).eq_of_length_le le)
    induction n with
    | zero => exact lt
    | succ n ih =>
      have last : rounds edges n ≠ rounds edges (n+1) :=
        fun eq => ne (congrArg (step edges) eq)
      exact Nat.le_trans (Nat.succ_le_succ (ih last
        (Nat.lt_of_not_ge fun le => last ((growth edges n).eq_of_length_le le)))) lt
  apply Classical.byContradiction
  intro ne
  exact Nat.not_succ_le_self _ (Nat.le_trans (strict edges.length ne) List.filter_sublist.length_le)

private theorem reaches_sound {g : List Triple} (n : Nat) (x : Term)
    (h : reaches (rounds (links g) n) x = true) :
    ∃ es, Collection (.ofList g) x es := by
  induction n generalizing x with
  | zero =>
    simp [rounds,reaches] at h
    exact h.symm ▸ ⟨[],.nil⟩
  | succ n ih =>
    simp only [reaches,Bool.or_eq_true,List.any_eq_true,beq_iff_eq] at h
    rcases h with rfl|⟨t,ht,rfl⟩
    · exact ⟨[],.nil⟩
    obtain ⟨link,tail⟩ := List.mem_filter.mp ht
    simp only [links,List.mem_filter,Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at link
    obtain ⟨hr,pr,s,hf,same,pf⟩ := link
    obtain ⟨es,suffix⟩ := ih t.o tail
    exact ⟨s.o :: es,.cons (mem_of_parts hf same pf rfl) (mem_of_parts hr rfl pr rfl) suffix⟩

def hasReading (g : List Triple) (x : Term) : Bool :=
  let edges := links g
  reaches (rounds edges edges.length) x

theorem hasReading_iff (g : List Triple) (x : Term) :
    hasReading g x = true ↔ ∃ es, Collection (.ofList g) x es := by
  refine ⟨reaches_sound _ x,?_⟩
  rintro ⟨es,read⟩
  induction read with
  | nil => simp [hasReading,reaches]
  | @cons s e tail es hf hr _ ih =>
    let edges := links g
    have mem : (⟨s,rdfRest,tail⟩ : Triple) ∈ edges := by
      simp only [edges,links,List.mem_filter,Bool.and_eq_true,List.any_eq_true,beq_iff_eq]
      exact ⟨hr,True.intro,⟨s,rdfFirst,e⟩,hf,rfl,rfl⟩
    change reaches (rounds edges edges.length) s.toTerm = true
    rw [fixed edges]
    simp only [reaches,Bool.or_eq_true,List.any_eq_true,beq_iff_eq]
    exact .inr ⟨_,List.mem_filter.mpr ⟨mem,ih⟩,rfl⟩

/-! ## A universal class with a finite enumeration -/

private def targets (g : List Triple) : List Triple :=
  g.filter fun t => t.p == owlOneOf &&
    (t.s == .iri owlThing || t.s == .iri rdfsResource ||
      memB g ⟨.iri owlThing,rdfsSubClassOf,t.s.toTerm⟩)

private def scan (g : List Triple) : Bool :=
  let ts := targets g
  if ts.isEmpty then false else
    let edges := links g
    let known := rounds edges edges.length
    ts.any fun t => reaches known t.o

/-- A sufficient inconsistency test for a resource-only graph. A
negative result makes no claim about consistency. -/
def check (xs : List Triple) : Bool := resourceOnly xs && scan (Legacy.ordered xs)

theorem check_congr {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    check xs = check ys := by
  unfold check
  rw [← Legacy.resource_congr same]
  by_cases h : resourceOnly xs = true
  · rw [Legacy.ordered_congr same h]
  · simp [h]

/-- Exact input pattern, with no order on the supplied triples.
The bound on reachability rounds has no effect on this equivalence. -/
theorem check_iff (xs : List Triple) :
    check xs = true ↔ resourceOnly xs = true ∧
      ∃ t ∈ xs, t.p = owlOneOf ∧
        ((t.s = .iri owlThing ∨ t.s = .iri rdfsResource) ∨
          (⟨.iri owlThing,rdfsSubClassOf,t.s.toTerm⟩ : Triple) ∈ xs) ∧
        ∃ es, Collection (.ofList xs) t.o es := by
  have graph : GraphDen.ofList (Legacy.ordered xs) = .ofList xs :=
    GraphDen.ext fun t => Legacy.mem_ordered t xs
  have scan_iff (g : List Triple) :
      scan g = true ↔ ∃ t ∈ targets g, hasReading g t.o = true := by
    simp only [scan]
    split
    · rename_i e
      simp [List.isEmpty_iff.mp e]
    · exact List.any_eq_true
  simp only [check,Bool.and_eq_true,scan_iff,targets,List.mem_filter,
    Bool.or_eq_true,beq_iff_eq,Legacy.mem_ordered,hasReading_iff,graph,memB,List.any_eq_true]
  simp [and_assoc]

theorem sound {g : List Triple} {i : RDF.Interp} {p : Parameters i}
    (tables : SemanticTables i p) (yes : check g = true) :
    ¬ GraphDen.Satisfies i (.ofList g) := by
  rintro ⟨a,holds⟩
  obtain ⟨_,t,ht,hp,univ,es,read⟩ := (check_iff g).mp yes
  have seq := collection_seqIs holds read
  have edge : i.iext (i.iIri owlOneOf) (denotSubject i a t.s) (denotTerm i a t.o) :=
    holds ⟨t.s,owlOneOf,t.o⟩ (mem_of_parts ht rfl hp rfl)
  have members := ((tables.boolean.oneOf _ _ _ seq).mp edge).2
  apply tables.no_finite_enumeration (es.map (denotTerm i a))
  intro x
  apply (members x).mp
  rcases univ with (thing|resource)|sub
  · rw [thing]
    exact tables.vocabulary.classes.thing.2 x
  · rw [resource]
    exact tables.vocabulary.classes.resource.2 x
  · have inc := holds _ sub
    simp only [TripleHolds,denot_toTerm,denotSubject] at inc
    exact ((tables.relations.subClassOf _ _).mp inc).2.2 x (tables.vocabulary.classes.thing.2 x)

theorem inconsistent {A : Type} (D : Rdf2004.Specification A) (multiple : Bool)
    {xs : List Triple} (h : check xs = true) (hx : resourceOnly xs = true) :
    ¬ Rdf2004.Consistent D multiple (· = graph2004 xs hx) := by
  rintro ⟨v,i,l,p,embed,sem,sat⟩
  have compat := compatible_resource hx l
  have truth := ((sem.rdf.toRdfs.toRdf.satisfies_project compat).mp (sat _ rfl)).2
  rw [project_resource hx] at truth
  exact sound sem.tables h truth

#print axioms hasReading_iff
#print axioms check_congr
#print axioms check_iff
#print axioms sound
#print axioms inconsistent
end L4Factoidal.OWL.RdfBased.EnumerationCheck
