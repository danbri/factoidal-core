/-
RDF Concepts §6.3 and RDF Semantics §§0.3, 1.5 (10 February 2004).
https://www.w3.org/TR/2004/REC-rdf-concepts-20040210/
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/

Blank node bijections need only hold on the nodes in the two graphs.
For a binary merge we allow any pair of equivalent representatives
with disjoint blank nodes. One such pair always exists.
-/
import L4Factoidal.RDF.Spec2004Simple

namespace L4Factoidal.RDF.Spec2004

variable {i : Interp} {v : Vocabulary} {l : Assignment i} {ir ip : i.idom → Prop}
  {g h j k : Graph2004} {f r u w : BNodeId → BNodeId} {b : BNodeId} {t : Statement}

/-- A blank-node substitution fixes all URI references and literals. -/
def Statement.rename (t : Statement) (f : BNodeId → BNodeId) : Statement :=
  ⟨match t.s with
    | .bnode x => .bnode (f x)
    | s => s, t.p,
    match t.o with
    | .bnode x => .bnode (f x)
    | o => o⟩

def Statement.Uses (t : Statement) (b : BNodeId) : Prop :=
  t.s = .bnode b ∨ t.o = .bnode b

theorem Statement.uses_rename :
    (t.rename f).Uses b ↔ ∃ x, t.Uses x ∧ f x = b := by
  obtain ⟨s,p,o⟩ := t
  cases s <;> cases o <;> simp [Uses, rename, or_and_right, exists_or]

theorem Statement.rename_comp :
    t.rename (u ∘ f) = (t.rename f).rename u := by
  obtain ⟨s,p,o⟩ := t
  cases s <;> cases o <;> rfl

theorem Statement.rename_congr (eq : ∀ x, t.Uses x → f x = r x) :
    t.rename f = t.rename r := by
  obtain ⟨s,p,o⟩ := t
  cases s <;> cases o <;> simp only [rename, Statement.mk.injEq] <;>
    first | rfl | exact ⟨rfl,rfl,rfl⟩ | skip
  all_goals simp only [Subject.bnode.injEq, Object.bnode.injEq, and_true, true_and]
  all_goals first
    | exact ⟨eq _ (.inl rfl),eq _ (.inr rfl)⟩
    | exact eq _ (.inl rfl)
    | exact eq _ (.inr rfl)

theorem Statement.covers_rename :
    v.CoversStatement (t.rename f) ↔ v.CoversStatement t := by
  obtain ⟨s,p,o⟩ := t
  cases s <;> cases o <;> rfl

theorem Statement.holds_rename {a : BnodeAssignment i.idom} :
    SimpleHolds l ip a (t.rename f) ↔ SimpleHolds l ip (a ∘ f) t := by
  obtain ⟨s,p,o⟩ := t
  cases s <;> cases o <;> rfl

theorem Statement.holds_congr {a c : BnodeAssignment i.idom}
    (eq : ∀ x, t.Uses x → a x = c x) : SimpleHolds l ip a t ↔ SimpleHolds l ip c t := by
  obtain ⟨s,p,o⟩ := t
  cases s <;> cases o <;> simp only [SimpleHolds, denotSubject, Assignment.object] <;>
    first | rfl | skip
  all_goals first
    | rw [eq _ (.inl rfl),eq _ (.inr rfl)]
    | rw [eq _ (.inl rfl)]
    | rw [eq _ (.inr rfl)]

namespace Graph2004

def Uses (g : Graph2004) (b : BNodeId) : Prop := ∃ t, g t ∧ t.Uses b

def Apart (g h : Graph2004) : Prop := ∀ b, g.Uses b → h.Uses b → False

def rename (g : Graph2004) (f : BNodeId → BNodeId) : Graph2004 :=
  fun s => ∃ t, g t ∧ t.rename f = s

theorem uses_rename : (g.rename f).Uses b ↔ ∃ x, g.Uses x ∧ f x = b := by
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,mem⟩
    obtain ⟨x,hx,eq⟩ := Statement.uses_rename.mp mem
    exact ⟨x,⟨t,ht,hx⟩,eq⟩
  · rintro ⟨x,⟨t,ht,hx⟩,rfl⟩
    exact ⟨_,⟨t,ht,rfl⟩,Statement.uses_rename.mpr ⟨x,hx,rfl⟩⟩

/-- One direction of the bijection, with an inverse on this graph. -/
structure Embeds (g h : Graph2004) (f r : BNodeId → BNodeId) : Prop where
  maps : ∀ t, g t → h (t.rename f)
  inverse : ∀ x, g.Uses x → r (f x) = x

/-- Concepts §6.3. Mapping statements in both directions fixes the
named nodes and transports just the occurring blank nodes bijectively. -/
def Iso (g h : Graph2004) : Prop := ∃ f r, g.Embeds h f r ∧ h.Embeds g r f

theorem Embeds.uses (e : g.Embeds h f r) (x : g.Uses b) : h.Uses (f b) := by
  obtain ⟨t,ht,hb⟩ := x
  exact ⟨_,e.maps t ht,Statement.uses_rename.mpr ⟨b,hb,rfl⟩⟩

theorem Embeds.trans (a : g.Embeds h f r) (c : h.Embeds j u w) :
    g.Embeds j (u ∘ f) (r ∘ w) where
  maps t ht := by rw [Statement.rename_comp]; exact c.maps _ (a.maps _ ht)
  inverse x hx := by simp only [Function.comp_apply,c.inverse _ (a.uses hx),a.inverse _ hx]

theorem Embeds.pullback (e : g.Embeds h f r) (sat : SimpleTruth v l ir ip h) :
    SimpleTruth v l ir ip g := by
  obtain ⟨cover,a,res,ok⟩ := sat
  exact ⟨fun t ht => Statement.covers_rename.mp (cover _ (e.maps t ht)),a ∘ f,
    fun b => res (f b),fun t ht => Statement.holds_rename.mp (ok _ (e.maps t ht))⟩

theorem Iso.refl (g : Graph2004) : g.Iso g := by
  have e : g.Embeds g id id := by
    refine ⟨?_,fun _ _ => rfl⟩
    rintro ⟨s,p,o⟩ ht
    cases s <;> cases o <;> exact ht
  exact ⟨id,id,e,e⟩

theorem Iso.symm (iso : g.Iso h) : h.Iso g := by
  obtain ⟨f,r,a,c⟩ := iso
  exact ⟨r,f,c,a⟩

theorem Iso.trans (a : g.Iso h) (c : h.Iso j) : g.Iso j := by
  obtain ⟨f,r,ab,ba⟩ := a
  obtain ⟨u,w,bc,cb⟩ := c
  exact ⟨_,_,ab.trans bc,cb.trans ba⟩

theorem Iso.simple (iso : g.Iso h) : SimpleTruth v l ir ip g ↔ SimpleTruth v l ir ip h := by
  obtain ⟨_,_,a,c⟩ := iso
  exact ⟨c.pullback,a.pullback⟩

theorem Iso.satisfies (iso : g.Iso h) : Satisfies v l g ↔ Satisfies v l h :=
  simpleTruth_rdf.symm.trans (iso.simple.trans simpleTruth_rdf)

theorem iso_rename (inv : ∀ x, g.Uses x → r (f x) = x) : g.Iso (g.rename f) := by
  refine ⟨f,r,⟨fun t h => ⟨t,h,rfl⟩,inv⟩,?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    rw [← Statement.rename_comp, Statement.rename_congr (f := r ∘ f) (r := id)
      (fun x hx => inv x ⟨t,ht,hx⟩)]
    obtain ⟨s,p,o⟩ := t
    cases s <;> cases o <;> exact ht
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := uses_rename.mp hx
    rw [inv y hy]

/-- A merge can be represented using any two disjoint copies. -/
def IsMerge (g h m : Graph2004) : Prop :=
  ∃ j k, g.Iso j ∧ h.Iso k ∧ j.Apart k ∧ j.union k = m

theorem Apart.union_merge (apart : g.Apart h) : g.IsMerge h (g.union h) :=
  ⟨g,h,Iso.refl g,Iso.refl h,apart,rfl⟩

private def mark (c : Char) (x : BNodeId) : BNodeId := String.ofList (c :: x.toList)
private def strip (x : BNodeId) : BNodeId := String.ofList x.toList.tail

private theorem strip_mark (c : Char) (x : BNodeId) : strip (mark c x) = x := by
  simp [strip,mark]

/-- One construction for arbitrary graphs, even when all labels are in use.
The tags are internal blank-node identifiers. -/
def merge (g h : Graph2004) : Graph2004 :=
  (g.rename (mark '0')).union (h.rename (mark '1'))

theorem merge_spec (g h : Graph2004) : g.IsMerge h (g.merge h) := by
  refine ⟨_,_,iso_rename (f := mark '0') (r := strip) (fun x _ => strip_mark _ x),
    iso_rename (f := mark '1') (r := strip) (fun x _ => strip_mark _ x),?_,rfl⟩
  intro b left right
  obtain ⟨x,_,rfl⟩ := uses_rename.mp left
  obtain ⟨y,_,eq⟩ := uses_rename.mp right
  have bad := congrArg String.toList eq
  simp [mark] at bad

/-- The choice on labels unused in either graph is immaterial. -/
private noncomputable def combine {α : Type} (g : Graph2004) (a c : BNodeId → α)
    (b : BNodeId) : α := by
  classical
  exact if g.Uses b then a b else c b

private theorem combine_left {α : Type} (a c : BNodeId → α) (hg : g.Uses b) :
    combine g a c b = a b := by simp [combine,hg]

private theorem combine_right {α : Type} (a c : BNodeId → α)
    (apart : g.Apart h) (hh : h.Uses b) : combine g a c b = c b := by
  have ng : ¬ g.Uses b := fun hg => apart b hg hh
  simp [combine,ng]

theorem Embeds.union (a : g.Embeds j f r) (c : h.Embeds k u w)
    (src : g.Apart h) (dst : j.Apart k) :
    (g.union h).Embeds (j.union k) (combine g f u) (combine j r w) where
  maps t ht := by
    rcases ht with ht | ht
    · rw [Statement.rename_congr (r := f) (fun x hx => combine_left f u ⟨t,ht,hx⟩)]
      exact Or.inl (a.maps t ht)
    · rw [Statement.rename_congr (r := u) (fun x hx => combine_right f u src ⟨t,ht,hx⟩)]
      exact Or.inr (c.maps t ht)
  inverse x hx := by
    obtain ⟨t,ht,hx⟩ := hx
    rcases ht with ht | ht
    · have bx : g.Uses x := ⟨_,ht,hx⟩
      rw [combine_left f u bx,combine_left r w (a.uses bx),a.inverse x bx]
    · have bx : h.Uses x := ⟨_,ht,hx⟩
      rw [combine_right f u src bx,combine_right r w dst (c.uses bx),c.inverse x bx]

theorem Iso.union (a : g.Iso j) (c : h.Iso k) (src : g.Apart h) (dst : j.Apart k) :
    (g.union h).Iso (j.union k) := by
  obtain ⟨_,_,ab,ba⟩ := a
  obtain ⟨_,_,cd,dc⟩ := c
  exact ⟨_,_,ab.union cd src dst,ba.union dc dst src⟩

/-- RDF Semantics §0.3. Any two merges are equivalent. -/
theorem IsMerge.iso (a : g.IsMerge h j) (c : g.IsMerge h k) : j.Iso k := by
  obtain ⟨_,_,ab,cd,src,rfl⟩ := a
  obtain ⟨_,_,ef,ij,dst,rfl⟩ := c
  exact (ab.symm.trans ef).union (cd.symm.trans ij) src dst

theorem Apart.simple_union (sep : g.Apart h) :
    SimpleTruth v l ir ip (g.union h) ↔ SimpleTruth v l ir ip g ∧ SimpleTruth v l ir ip h := by
  constructor
  · exact fun sat => ⟨sat.mono (fun _ ht => .inl ht),sat.mono (fun _ ht => .inr ht)⟩
  · rintro ⟨⟨cg,a,ra,left⟩,⟨ch,c,rc,right⟩⟩
    refine ⟨Vocabulary.covers_union.mpr ⟨cg,ch⟩,combine g a c,?_,?_⟩
    · intro b
      unfold combine
      split
      · exact ra b
      · exact rc b
    · rintro t (ht | ht)
      · exact (Statement.holds_congr (a := combine g a c) (c := a)
          (fun x hx => combine_left a c ⟨t,ht,hx⟩)).mpr (left t ht)
      · exact (Statement.holds_congr (a := combine g a c) (c := c)
          (fun x hx => combine_right a c sep ⟨t,ht,hx⟩)).mpr (right t ht)

theorem Apart.satisfies_union (sep : g.Apart h) :
    Satisfies v l (g.union h) ↔ Satisfies v l g ∧ Satisfies v l h :=
  simpleTruth_rdf.symm.trans (sep.simple_union.trans (and_congr simpleTruth_rdf simpleTruth_rdf))

theorem IsMerge.simple (m : g.IsMerge h j) :
    SimpleTruth v l ir ip j ↔ SimpleTruth v l ir ip g ∧ SimpleTruth v l ir ip h := by
  obtain ⟨_,_,a,c,sep,rfl⟩ := m
  exact sep.simple_union.trans (and_congr a.simple.symm c.simple.symm)

/-- A merge permits the two graphs to use independent assignments. -/
theorem IsMerge.satisfies (m : g.IsMerge h j) :
    Satisfies v l j ↔ Satisfies v l g ∧ Satisfies v l h := by
  obtain ⟨_,_,a,c,sep,rfl⟩ := m
  exact sep.satisfies_union.trans (and_congr a.satisfies.symm c.satisfies.symm)

theorem satisfies_merge :
    Satisfies v l (g.merge h) ↔ Satisfies v l g ∧ Satisfies v l h :=
  (merge_spec g h).satisfies

#print axioms IsMerge.simple
#print axioms Iso.satisfies
#print axioms merge_spec
#print axioms IsMerge.iso
#print axioms IsMerge.satisfies

end Graph2004
end L4Factoidal.RDF.Spec2004
