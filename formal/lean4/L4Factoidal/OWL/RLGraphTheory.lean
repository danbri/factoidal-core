/-
OWL 2 RL/RDF first-order translation on the RDF 2004 abstract syntax.
The conjunction of two graph sentences standardises their blank nodes
apart. An RDF union with shared blanks has a different quantifier scope.
-/
import L4Factoidal.OWL.RLConsequence
import L4Factoidal.RDF.Spec2004Merge

namespace L4Factoidal.OWL.RL.FO
open L4Factoidal.RDF Spec2004 RdfBased.Rdf2004
variable {D A : Type} {g h k : Graph2004}

namespace Model
variable (m : Model D)

theorem atom_rename (a : BNodeId → D) (f : BNodeId → BNodeId) (t : Statement) :
    m.atom a (t.rename f) ↔ m.atom (a ∘ f) t := by
  obtain ⟨s,p,o⟩ := t
  cases s <;> cases o <;> rfl

theorem atom_congr {a b : BNodeId → D} {t : Statement}
    (same : ∀ x, t.Uses x → a x = b x) : m.atom a t ↔ m.atom b t := by
  obtain ⟨s,p,o⟩ := t
  cases s <;> cases o <;> simp only [atom,subject,object] <;>
    first | rfl | skip
  all_goals first
    | rw [same _ (.inl rfl),same _ (.inr rfl)]
    | rw [same _ (.inl rfl)]
    | rw [same _ (.inr rfl)]

theorem rename_back {f : BNodeId → BNodeId}
    (copy : ∀ t, g t → h (t.rename f)) (sat : m.Satisfies h) : m.Satisfies g := by
  obtain ⟨a,ok⟩ := sat
  exact ⟨a ∘ f,fun t ht => (m.atom_rename a f t).mp (ok _ (copy _ ht))⟩

theorem iso (e : g.Iso h) : m.Satisfies g ↔ m.Satisfies h := by
  obtain ⟨_,_,gh,hg⟩ := e
  exact ⟨m.rename_back hg.maps,m.rename_back gh.maps⟩

theorem apart_union (sep : g.Apart h) :
    m.Satisfies (g.union h) ↔ m.Satisfies g ∧ m.Satisfies h := by
  classical
  rw [m.satisfies_union]
  constructor
  · rintro ⟨a,l,r⟩
    exact ⟨⟨a,l⟩,a,r⟩
  · rintro ⟨⟨a,l⟩,⟨b,r⟩⟩
    refine ⟨fun x => if g.Uses x then a x else b x,?_,?_⟩
    · intro t ht
      exact (m.atom_congr (fun x hx => if_pos (show g.Uses x from ⟨t,ht,hx⟩))).mpr (l t ht)
    · intro t ht
      exact (m.atom_congr (fun x hx => if_neg (fun h => sep x h ⟨t,ht,hx⟩))).mpr (r t ht)

theorem merge (e : g.IsMerge h k) : m.Satisfies k ↔ m.Satisfies g ∧ m.Satisfies h := by
  obtain ⟨_,_,a,b,sep,rfl⟩ := e
  exact (m.apart_union sep).trans (and_congr (m.iso a).symm (m.iso b).symm)

end Model

variable {d : Specification A} {extra : Extra}

theorem consequence_iso {g' h' : Graph2004} (left : g.Iso g') (right : h.Iso h') :
    Consequence d g h extra ↔ Consequence d g' h' extra :=
  ⟨fun e {_} m r x s => (m.iso right).mp (e m r x ((m.iso left).mpr s)),
   fun e {_} m r x s => (m.iso right).mpr (e m r x ((m.iso left).mp s))⟩

theorem consequence_merge {j : Graph2004} (e : h.IsMerge k j) :
    Consequence d g j extra ↔ Consequence d g h extra ∧ Consequence d g k extra :=
  ⟨fun p => ⟨fun m r x s => ((m.merge e).mp (p m r x s)).1,
              fun m r x s => ((m.merge e).mp (p m r x s)).2⟩,
   fun ⟨l,r⟩ {_} m rules x sat => (m.merge e).mpr ⟨l m rules x sat,r m rules x sat⟩⟩

#print axioms Model.iso
#print axioms Model.merge
#print axioms consequence_iso
#print axioms consequence_merge
end L4Factoidal.OWL.RL.FO
