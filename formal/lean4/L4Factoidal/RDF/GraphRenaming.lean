/-
RDF 1.1 Concepts §3.6 and SPARQL 1.1 Query §18.3.2.
https://www.w3.org/TR/2014/REC-rdf11-concepts-20140225/#graph-isomorphism
https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#BGPsparqlBNodes

A uniform change of blank nodes on a graph as a set. The operation
also descends into the triple terms of the shared RDF 1.2 syntax.
An isomorphism concerns only the blank nodes occurring in each graph.
-/
import L4Factoidal.RDF.AssignmentAgreement

namespace L4Factoidal.RDF.GraphDen

def renameSubject (f : BNodeId → BNodeId) : Subject → Subject
  | .iri i => .iri i
  | .bnode b => .bnode (f b)

def renameTerm (f : BNodeId → BNodeId) : Term → Term
  | .iri i => .iri i
  | .bnode b => .bnode (f b)
  | .literal l => .literal l
  | .tripleTerm s p o => .tripleTerm (renameSubject f s) p (renameTerm f o)

def renameTriple (f : BNodeId → BNodeId) (t : Triple) : Triple :=
  ⟨renameSubject f t.s,t.p,renameTerm f t.o⟩

/-- Set image. An arbitrary function may identify two blank nodes. -/
def rename (g : GraphDen) (f : BNodeId → BNodeId) : GraphDen :=
  ⟨fun t => ∃ s ∈ g, renameTriple f s = t⟩

/-- Injectivity on the source and equality with the whole image give
a bijection on the two sets of occurring blank nodes. -/
def IsRenaming (g h : GraphDen) : Prop :=
  ∃ f, (∀ x, g.Mentions x → ∀ y, g.Mentions y → f x = f y → x = y) ∧ g.rename f = h

variable {g h k : GraphDen}

theorem mem_rename {f : BNodeId → BNodeId} {t : Triple} :
    t ∈ g.rename f ↔ ∃ s ∈ g, renameTriple f s = t := Iff.rfl

private theorem subject_nodes (f : BNodeId → BNodeId) (s : Subject) :
    subjectBnodes (renameSubject f s) = (subjectBnodes s).map f := by
  cases s <;> rfl

private theorem term_nodes (f : BNodeId → BNodeId) (t : Term) :
    termBnodes (renameTerm f t) = (termBnodes t).map f := by
  induction t with
  | tripleTerm s p o ih =>
    simp only [renameTerm,termBnodes,subject_nodes,ih,List.map_append]
  | _ => rfl

theorem triple_nodes (f : BNodeId → BNodeId) (t : Triple) :
    tripleBnodes (renameTriple f t) = (tripleBnodes t).map f := by
  simp only [tripleBnodes,renameTriple,subject_nodes,term_nodes,List.map_append]

theorem mentions_rename (g : GraphDen) (f : BNodeId → BNodeId) (b : BNodeId) :
    (g.rename f).Mentions b ↔ ∃ x, g.Mentions x ∧ f x = b := by
  constructor
  · rintro ⟨_,⟨s,hs,rfl⟩,hb⟩
    rw [triple_nodes] at hb
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hb
    exact ⟨x,⟨s,hs,hx⟩,e⟩
  · rintro ⟨x,⟨t,ht,hx⟩,rfl⟩
    exact ⟨renameTriple f t,⟨t,ht,rfl⟩,by rw [triple_nodes]; exact List.mem_map_of_mem hx⟩

theorem IsRenaming.finite (r : g.IsRenaming h)
    (bound : ∃ ts : List Triple, ∀ t ∈ g, t ∈ ts) :
    ∃ ts : List Triple, ∀ t ∈ h, t ∈ ts := by
  obtain ⟨f,_,rfl⟩ := r
  obtain ⟨ts,all⟩ := bound
  refine ⟨ts.map (renameTriple f),?_⟩
  rintro _ ⟨s,hs,rfl⟩
  exact List.mem_map_of_mem (all s hs)

private theorem subject_comp (u f : BNodeId → BNodeId) (s : Subject) :
    renameSubject u (renameSubject f s) = renameSubject (u ∘ f) s := by
  cases s <;> rfl

theorem renameTerm_comp (u f : BNodeId → BNodeId) (t : Term) :
    renameTerm u (renameTerm f t) = renameTerm (u ∘ f) t := by
  induction t with
  | tripleTerm s p o ih => simp only [renameTerm,subject_comp,ih]
  | _ => rfl

theorem rename_comp (g : GraphDen) (u f : BNodeId → BNodeId) :
    (g.rename f).rename u = g.rename (u ∘ f) := by
  have comp (t : Triple) : renameTriple u (renameTriple f t) = renameTriple (u ∘ f) t := by
    simp only [renameTriple,subject_comp,renameTerm_comp]
  apply GraphDen.ext
  intro t
  constructor
  · rintro ⟨_,⟨s,hs,rfl⟩,rfl⟩
    exact ⟨s,hs,(comp s).symm⟩
  · rintro ⟨s,hs,rfl⟩
    exact ⟨_,⟨s,hs,rfl⟩,comp s⟩

private theorem subject_fixed {f : BNodeId → BNodeId} {s : Subject}
    (fixed : ∀ x ∈ subjectBnodes s, f x = x) : renameSubject f s = s := by
  cases s with
  | iri => rfl
  | bnode b => exact congrArg Subject.bnode (fixed b List.mem_cons_self)

private theorem term_fixed {f : BNodeId → BNodeId} {t : Term}
    (fixed : ∀ x ∈ termBnodes t, f x = x) : renameTerm f t = t := by
  induction t with
  | iri | literal => rfl
  | bnode b => exact congrArg Term.bnode (fixed b List.mem_cons_self)
  | tripleTerm s p o ih =>
    rw [renameTerm,subject_fixed (s := s) (fun x hx => fixed x (List.mem_append_left _ hx)),
      ih (fun x hx => fixed x (List.mem_append_right _ hx))]

theorem rename_fixed {f : BNodeId → BNodeId} (fixed : ∀ x, g.Mentions x → f x = x) :
    g.rename f = g := by
  have each (t : Triple) (ht : t ∈ g) : renameTriple f t = t := by
    unfold renameTriple
    rw [subject_fixed (s := t.s) (fun x hx => fixed x ⟨t,ht,List.mem_append_left _ hx⟩),
      term_fixed (t := t.o) (fun x hx => fixed x ⟨t,ht,List.mem_append_right _ hx⟩)]
  apply GraphDen.ext
  intro t
  constructor
  · rintro ⟨s,hs,rfl⟩
    rwa [each s hs]
  · exact fun ht => ⟨t,ht,each t ht⟩

theorem IsRenaming.refl (g : GraphDen) : g.IsRenaming g :=
  ⟨id,fun _ _ _ _ e => e,rename_fixed fun _ _ => rfl⟩

theorem IsRenaming.trans (r : g.IsRenaming h) (s : h.IsRenaming k) : g.IsRenaming k := by
  obtain ⟨f,hf,rfl⟩ := r
  obtain ⟨u,hu,rfl⟩ := s
  refine ⟨u ∘ f,?_,(rename_comp g u f).symm⟩
  intro x hx y hy e
  exact hf x hx y hy (hu (f x) ((mentions_rename ..).mpr ⟨x,hx,rfl⟩)
    (f y) ((mentions_rename ..).mpr ⟨y,hy,rfl⟩) e)

theorem IsRenaming.symm (r : g.IsRenaming h) : h.IsRenaming g := by
  obtain ⟨f,hf,rfl⟩ := r
  classical
  let u (y : BNodeId) := if e : ∃ x, g.Mentions x ∧ f x = y then Classical.choose e else y
  have inv (x : BNodeId) (hx : g.Mentions x) : u (f x) = x := by
    have e : ∃ z, g.Mentions z ∧ f z = f x := ⟨x,hx,rfl⟩
    rw [show u (f x) = Classical.choose e from by simp [u,e]]
    exact hf _ (Classical.choose_spec e).1 x hx (Classical.choose_spec e).2
  refine ⟨u,?_,?_⟩
  · intro x hx y hy e
    obtain ⟨a,ha,rfl⟩ := (mentions_rename ..).mp hx
    obtain ⟨b,hb,rfl⟩ := (mentions_rename ..).mp hy
    rw [inv a ha,inv b hb] at e
    exact congrArg f e
  · rw [rename_comp]
    exact rename_fixed inv

private theorem subject_pullback (i : Interp) (a : BnodeAssignment i.idom)
    (f : BNodeId → BNodeId) (s : Subject) :
    denotSubject i a (renameSubject f s) = denotSubject i (a ∘ f) s := by
  cases s <;> rfl

private theorem term_pullback (i : Interp) (a : BnodeAssignment i.idom)
    (f : BNodeId → BNodeId) (t : Term) :
    denotTerm i a (renameTerm f t) = denotTerm i (a ∘ f) t := by
  induction t with
  | tripleTerm s p o ih => simp only [renameTerm,denotTerm,subject_pullback,ih]
  | _ => rfl

/-- Even a map that identifies blank nodes permits pulling back a
satisfying assignment for the image to the original graph. -/
theorem satisfies_of_rename {i : Interp} {f : BNodeId → BNodeId}
    (sat : Satisfies i (g.rename f)) : Satisfies i g := by
  obtain ⟨a,all⟩ := sat
  refine ⟨a ∘ f,fun t ht => ?_⟩
  have ok := all (renameTriple f t) ⟨t,ht,rfl⟩
  simpa only [TripleHolds,renameTriple,subject_pullback,term_pullback] using ok

/-- Renaming preserves satisfaction in each interpretation of the
shared RDF reduct, with fresh existential assignments on each side. -/
theorem IsRenaming.satisfies_iff (r : g.IsRenaming h) (i : Interp) :
    Satisfies i g ↔ Satisfies i h := by
  obtain ⟨u,_,hu⟩ := r.symm
  obtain ⟨f,_,hf⟩ := r
  exact ⟨fun sat => satisfies_of_rename (hu.symm ▸ sat : Satisfies i (h.rename u)),
    fun sat => satisfies_of_rename (hf.symm ▸ sat : Satisfies i (g.rename f))⟩

#print axioms satisfies_of_rename
#print axioms IsRenaming.satisfies_iff
#print axioms mentions_rename
#print axioms IsRenaming.finite
#print axioms IsRenaming.refl
#print axioms IsRenaming.trans
#print axioms IsRenaming.symm
end L4Factoidal.RDF.GraphDen
