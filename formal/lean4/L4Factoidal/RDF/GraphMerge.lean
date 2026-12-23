/-
RDF 1.1 Semantics §4, 25 February 2014.
https://www.w3.org/TR/2014/REC-rdf11-mt-20140225/

Graph union retains the scopes of the input labels. A merge takes
disjoint isomorphic copies. All statements here are on sets of triples,
with no enumeration, freshness oracle or finiteness assumption.
-/
import L4Factoidal.RDF.GraphRenaming

namespace L4Factoidal.RDF.GraphDen

/-- Blank nodes inside triple terms count as occurrences too. -/
def Apart (g h : GraphDen) : Prop := ∀ b, g.Mentions b → h.Mentions b → False

def IsMerge (g h m : GraphDen) : Prop :=
  ∃ j k, g.IsRenaming j ∧ h.IsRenaming k ∧ j.Apart k ∧ j ∪ k = m

variable {g h m : GraphDen} {i : Interp}

/-- Graph operation.
Says: when the scopes are disjoint, union is already a merge.
Does not say: a shared blank label can be ignored. -/
theorem Apart.union_merge (apart : g.Apart h) : g.IsMerge h (g ∪ h) :=
  ⟨g,h,.refl g,.refl h,apart,rfl⟩

/-- Existence.
Says: even infinite graphs admit a merge, by tagging internal labels.
Does not say: the tags are part of RDF concrete syntax. -/
theorem exists_merge (g h : GraphDen) : ∃ m, g.IsMerge h m := by
  let mark (c : Char) (x : BNodeId) := String.ofList (c :: x.toList)
  have copy (k : GraphDen) (c : Char) : k.IsRenaming (k.rename (mark c)) := by
    refine ⟨mark c,?_,rfl⟩
    intro x _ y _ eq
    have same := congrArg (fun s : String => String.ofList s.toList.tail) eq
    simpa [mark] using same
  refine ⟨_,_,_,copy g '0',copy h '1',?_,rfl⟩
  intro b left right
  obtain ⟨x,_,rfl⟩ := (mentions_rename ..).mp left
  obtain ⟨y,_,eq⟩ := (mentions_rename ..).mp right
  have bad := congrArg String.toList eq
  simp [mark] at bad

/-- Satisfaction.
Says: a single assignment must work on both parts of a union.
Does not say: two arbitrary witnesses for the parts agree. -/
theorem satisfies_union (i : Interp) (g h : GraphDen) :
    Satisfies i (g ∪ h) ↔ ∃ a, HoldsAll i a g ∧ HoldsAll i a h := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, fun t ht => ha t (.inl ht), fun t ht => ha t (.inr ht)⟩
  · rintro ⟨a, hg, hh⟩
    exact ⟨a, fun t ht => Or.elim ht (hg t) (hh t)⟩

/-- Satisfaction.
Says: two witnesses suffice exactly when they can be chosen to agree
on every blank node occurring in both graphs.
Does not say: they must agree on unused labels. -/
theorem satisfies_union_iff_agree :
    Satisfies i (g ∪ h) ↔ ∃ a c, HoldsAll i a g ∧ HoldsAll i c h ∧
      ∀ b, g.Mentions b → h.Mentions b → a b = c b := by
  classical
  rw [satisfies_union]
  constructor
  · rintro ⟨a,left,right⟩
    exact ⟨a,a,left,right,fun _ _ _ => rfl⟩
  · rintro ⟨a,c,left,right,agrees⟩
    let both : BnodeAssignment i.idom := fun b => if g.Mentions b then a b else c b
    refine ⟨both,(holdsAll_agree ?_).mp left,(holdsAll_agree ?_).mp right⟩
    · intro b hg
      simp [both,hg]
    · intro b hh
      by_cases hg : g.Mentions b
      · simp [both,hg,agrees b hg hh]
      · simp [both,hg]

/-- Satisfaction.
Says: separate assignments are sufficient when no label occurs in both
inputs. The interpretation is common to both.
Does not say: any two satisfiable graphs have a common model. -/
theorem Apart.satisfies_union (apart : g.Apart h) :
    Satisfies i (g ∪ h) ↔ Satisfies i g ∧ Satisfies i h := by
  rw [satisfies_union_iff_agree]
  constructor
  · rintro ⟨a,c,left,right,_⟩
    exact ⟨⟨a,left⟩,⟨c,right⟩⟩
  · rintro ⟨⟨a,left⟩,⟨c,right⟩⟩
    exact ⟨a,c,left,right,fun b hg hh => (apart b hg hh).elim⟩

/-- Merge lemma.
Says: every merge has exactly the common models of the two graphs.
Does not say: a union with shared labels has those same models. -/
theorem IsMerge.satisfies_iff (merge : g.IsMerge h m) (i : Interp) :
    Satisfies i m ↔ Satisfies i g ∧ Satisfies i h := by
  obtain ⟨_,_,left,right,apart,rfl⟩ := merge
  exact apart.satisfies_union.trans
    (and_congr (left.satisfies_iff i).symm (right.satisfies_iff i).symm)

/-- Consequence under any fixed interpretation conditions.
Says: taking a merge preserves entailment by the pair of graphs.
Does not say: the conditions are those of any particular regime. -/
theorem IsMerge.entails_iff (merge : g.IsMerge h m) (conditions : Interp → Prop) (e : GraphDen) :
    EntailsUnder conditions m e ↔
      ∀ i, conditions i → Satisfies i g → Satisfies i h → Satisfies i e :=
  ⟨fun ent i ok left right => ent i ok ((merge.satisfies_iff i).mpr ⟨left,right⟩),
    fun ent i ok sat => (merge.satisfies_iff i).mp sat |>.elim (ent i ok)⟩

private theorem sameSubject {u f : BNodeId → BNodeId} {s : Subject}
    (eq : ∀ b ∈ subjectBnodes s, u b = f b) : renameSubject u s = renameSubject f s := by
  cases s with
  | iri => rfl
  | bnode b => exact congrArg Subject.bnode (eq b List.mem_cons_self)

private theorem sameTerm {u f : BNodeId → BNodeId} {t : Term}
    (eq : ∀ b ∈ termBnodes t, u b = f b) : renameTerm u t = renameTerm f t := by
  induction t with
  | bnode b => exact congrArg Term.bnode (eq b List.mem_cons_self)
  | tripleTerm s p o ih =>
    simp only [renameTerm]
    rw [sameSubject (s := s) (u := u) (f := f) (fun b hb => eq b (List.mem_append_left _ hb)),
      ih (fun b hb => eq b (List.mem_append_right _ hb))]
  | _ => rfl

private theorem sameImage {u f : BNodeId → BNodeId}
    (eq : ∀ b, g.Mentions b → u b = f b) : g.rename u = g.rename f := by
  have each (t : Triple) (ht : t ∈ g) : renameTriple u t = renameTriple f t := by
    unfold renameTriple
    rw [sameSubject (s := t.s) (u := u) (f := f)
          (fun b hb => eq b ⟨t,ht,List.mem_append_left _ hb⟩),
        sameTerm (t := t.o) (u := u) (f := f)
          (fun b hb => eq b ⟨t,ht,List.mem_append_right _ hb⟩)]
  apply GraphDen.ext
  intro t
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨s,hs,(each s hs).symm⟩
  · rintro ⟨s,hs,rfl⟩
    exact ⟨s,hs,each s hs⟩

private theorem mentions_part {b : BNodeId} (mem : (g ∪ h).Mentions b) :
    g.Mentions b ∨ h.Mentions b := by
  obtain ⟨t,left | right,hb⟩ := mem
  · exact .inl ⟨t,left,hb⟩
  · exact .inr ⟨t,right,hb⟩

/-- Composition.
Says: disjointly scoped copies on each side admit a single renaming of
the unions. It is injective on the labels actually used.
Does not say: arbitrary partial renamings agree on shared labels. -/
theorem IsRenaming.union {j k : GraphDen} (left : g.IsRenaming j) (right : h.IsRenaming k)
    (src : g.Apart h) (dst : j.Apart k) : (g ∪ h).IsRenaming (j ∪ k) := by
  classical
  obtain ⟨f,hf,rfl⟩ := left
  obtain ⟨u,hu,rfl⟩ := right
  let both := fun b => if g.Mentions b then f b else u b
  have leftEq (b) (hg : g.Mentions b) : both b = f b := if_pos hg
  have rightEq (b) (hh : h.Mentions b) : both b = u b := if_neg (fun hg => src b hg hh)
  have cross (x y) (hx : g.Mentions x) (hy : h.Mentions y) (eq : f x = u y) : False :=
    dst (u y) ((mentions_rename ..).mpr ⟨x,hx,eq⟩) ((mentions_rename ..).mpr ⟨y,hy,rfl⟩)
  refine ⟨both,?_,?_⟩
  · intro x hx y hy eq
    rcases mentions_part hx with a | a <;> rcases mentions_part hy with b | b
    · rw [leftEq _ a,leftEq _ b] at eq
      exact hf x a y b eq
    · rw [leftEq _ a,rightEq _ b] at eq
      exact (cross x y a b eq).elim
    · rw [rightEq _ a,leftEq _ b] at eq
      exact (cross y x b a eq.symm).elim
    · rw [rightEq _ a,rightEq _ b] at eq
      exact hu x a y b eq
  · rw [← sameImage leftEq,← sameImage rightEq]
    apply GraphDen.ext
    intro t
    constructor
    · rintro ⟨s,a | b,rfl⟩
      · exact .inl ⟨s,a,rfl⟩
      · exact .inr ⟨s,b,rfl⟩
    · rintro (⟨s,a,rfl⟩ | ⟨s,b,rfl⟩)
      · exact ⟨s,.inl a,rfl⟩
      · exact ⟨s,.inr b,rfl⟩

/-- Uniqueness up to blank-node renaming.
Says: any two merges of the same pair are isomorphic, even when there
is no bound on the number of triples.
Does not say: the internal blank-node identifiers must be equal. -/
theorem IsMerge.isRenaming {n : GraphDen} (one : g.IsMerge h m) (two : g.IsMerge h n) :
    m.IsRenaming n := by
  obtain ⟨_,_,a,b,src,rfl⟩ := one
  obtain ⟨_,_,c,d,dst,rfl⟩ := two
  exact (a.symm.trans c).union (b.symm.trans d) src dst

#print axioms IsRenaming.union
#print axioms IsMerge.isRenaming
#print axioms Apart.union_merge
#print axioms exists_merge
#print axioms satisfies_union
#print axioms satisfies_union_iff_agree
#print axioms Apart.satisfies_union
#print axioms IsMerge.satisfies_iff
#print axioms IsMerge.entails_iff
end L4Factoidal.RDF.GraphDen
