/-
OWL 2 RDF-Based Semantics (2012), Tables 5.11 and 5.14.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The possible chains are classified by their actual readings. The
mixed chains retain an impossible final pair of steps. One of the
data properties now has the empty class as its sole source, still
outside the range of the preceding property.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedClassLists

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
open L4Factoidal.RDF RL

variable {M : Family} (n : Numbers M) (lit : WfLiteral → U M)
local notation "I" => ClassList.interp lit
local notation "J" => interp n lit

/-- Witness invariant.
Says: the class changed by the construction has at least two members
both before and after the change.
Does not say: inverse functionality imposes a lower bound on class size. -/
private theorem atMostOne (c : U M) :
    (∀ x y, icext I x c → icext I y c → x = y) ↔ ∀ x y, icext J x c → icext J y c → x = y := by
  by_cases h : tag c = 35
  · have eq : c = cls 10 := pin h (by rw [h]; decide)
    subst c
    have ne : prop (M := M) 11 ≠ prop 5 := by simp +decide [prop]
    have members (p : Pred) (a : Mem (ext 10) (pp p)) (ne : pp p ≠ 15) :
        icext J (prop p) (cls 10) :=
      (classOf 10 _).mpr ⟨a,fun e => ne e.1⟩
    have x := members 11 (by unfold Mem; decide +kernel) (by decide)
    have y := members 5 (by unfold Mem; decide +kernel) (by decide)
    exact iff_of_false (fun f => ne (f _ _ (old_type n lit x) (old_type n lit y)))
      (fun f => ne (f _ _ x y))
  exact forall_congr' fun x => forall_congr' fun y =>
    imp_congr (keepType n lit x h) (imp_congr (keepType n lit y h) Iff.rfl)

/-- Witness invariant.
Says: the universal property retains its extension.
Does not say: the other properties are unchanged. -/
private theorem full (x y : U M) : (I).iext (prop 13) x y :=
  (prop_edge lit 13 x y).mpr ((ordinary (by decide) x y).mpr (top_iff _ _))

/-- Key conditions.
Says: the two single-property keys continue to have an inverse functional entry.
Does not say: sources of all data properties are unique. -/
private theorem retainedKey (c : U M) {ps : List (U M)} {k : Pred}
    (hk : k = 17 ∨ k = 31) (mem : prop k ∈ ps) :
    KeyCondition I c ps ↔ KeyCondition J c ps := by
  apply iff_of_true
  · exact SingletonProperty.key_of_inverse_functional (i := I) c mem
      (fun _ _ _ a b => (ClassList.singleSource lit hk a).trans (ClassList.singleSource lit hk b).symm)
  apply SingletonProperty.key_of_inverse_functional (i := J) c mem
  intro x y z a b
  rcases hk with rfl | rfl
  · change boundEdge n true x z at a
    change boundEdge n true y z at b
    exact a.1.trans b.1.symm
  · exact (ClassList.singleSource lit (.inr rfl) a).trans (ClassList.singleSource lit (.inr rfl) b).symm

/-- Witness verification.
Says: all property sequences satisfy the key biconditional.
Does not say: keys are confined to named individuals. -/
theorem hasKey (c s : U M) (ps : List (U M)) (read : SeqIs J s ps) :
    (J).iext ((J).iIri owlHasKey) c s ↔
      icext J c ((J).iIri RDFS.rdfsClass) ∧
      (∀ p ∈ ps, icext J p ((J).iIri RDFS.rdfProperty)) ∧ KeyCondition J c ps := by
  have seq := classRead n lit read
  refine ((ClassList.properties lit).hasKey c s ps seq).trans
    (and_congr (keepType n lit c (c := cls 0) (by rw [tag_cls]; decide))
      ((and_congr_right fun typed => ?_).trans (and_congr (allTyped n lit ps 1 (by decide)) Iff.rfl)))
  cases ClassList.chainCases lit s ps seq with
  | empty =>
    exact (PropertyList.key_iff (i := I) (ps := []) (by simp) c).trans
      ((atMostOne n lit c).trans (PropertyList.key_iff (i := J) (ps := []) (by simp) c).symm)
  | universal _ rep =>
    exact (PropertyList.key_iff (i := I) (rep.all.mpr (full lit)) c).trans
      ((atMostOne n lit c).trans (PropertyList.key_iff (i := J) (rep.all.mpr (full lit)) c).symm)
  | single hs =>
    rcases hs with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact retainedKey n lit c (.inl rfl) List.mem_cons_self
    · exact retainedKey n lit c (.inr rfl) List.mem_cons_self
  | blocked _ _ => exact retainedKey n lit c (.inr rfl) (by simp)
  | dataBlocked _ _ => exact retainedKey n lit c (.inl rfl) (by simp)
  | untyped _ bad => exact (bad typed).elim

/-- Reduction.
Says: the empty path condition coincides with reflexivity.
Does not say: a nonempty path needs a loop. -/
private theorem emptyChain {i : RDF.Interp}
    (refl : ∀ p, icext i p (i.iIri owlReflexiveProperty) ↔
      icext i p (i.iIri RDFS.rdfProperty) ∧ ∀ x, i.iext p x x) (q : i.idom) :
    icext i q (i.iIri owlReflexiveProperty) ↔
      icext i q (i.iIri RDFS.rdfProperty) ∧
      (∀ a ∈ [], icext i a (i.iIri RDFS.rdfProperty)) ∧
      ∀ x y, PropertyPath i [] x y → i.iext q x y := by
  simp [refl,PropertyPath]

/-- Reduction.
Says: a nonempty chain of universal properties tests subproperty inclusion.
Does not say: every sequence in the model denotes such a chain. -/
private theorem repeated {i : RDF.Interp} (r : RelationTables i)
    {p : i.idom} {ps : List i.idom} (rep : Repeats p ps)
    (typed : icext i p (i.iIri RDFS.rdfProperty)) (total : ∀ x y, i.iext p x y) (q : i.idom) :
    i.iext (i.iIri rdfsSubPropertyOf) p q ↔
      icext i q (i.iIri RDFS.rdfProperty) ∧
      (∀ a ∈ ps, icext i a (i.iIri RDFS.rdfProperty)) ∧
      ∀ x y, PropertyPath i ps x y → i.iext q x y := by
  rw [r.subPropertyOf]
  have ne : ps ≠ [] := by
    rintro rfl
    exact List.not_mem_nil rep.member
  constructor
  · exact fun h => ⟨h.2.1,rep.all.mpr typed,fun x y _ => h.2.2 x y (total x y)⟩
  · exact fun h => ⟨typed,h.1,fun x y _ =>
      h.2.2 x y (PropertyList.path (i := i) (rep.all.mpr total) ne x y)⟩

/-- Witness invariant.
Says: no path can have this two-step suffix.
Does not say: all data property chains are empty. -/
private theorem noDataPath (x y : U M) : ¬ PropertyPath J [prop 35,prop 17] x y := by
  intro path
  obtain ⟨z,e,b⟩ := (PropertyPath.two J _ _ _ _).mp path
  change boundEdge n true z y at b
  have eq : z = cls 5 := b.1
  subst z
  have lv := ((data_right_link x _).mp ((prop_edge lit 35 x (cls 5)).mp e)).2
  exact (by unfold Mem; decide +kernel : ¬ Mem (ext 2) (cc 5)) lv

/-- Witness verification.
Says: the relation table and reflexive condition suffice to verify all
chain axioms of the interpretation.
Does not say: chains are limited to these forms by the specification. -/
theorem chain (r : RelationTables J)
    (refl : ∀ p, icext J p ((J).iIri owlReflexiveProperty) ↔
      icext J p ((J).iIri RDFS.rdfProperty) ∧ ∀ x, (J).iext p x x)
    (q s : U M) (ps : List (U M)) (read : SeqIs J s ps) :
    (J).iext ((J).iIri owlPropertyChainAxiom) q s ↔
      icext J q ((J).iIri RDFS.rdfProperty) ∧
      (∀ p ∈ ps, icext J p ((J).iIri RDFS.rdfProperty)) ∧
      ∀ x y, PropertyPath J ps x y → (J).iext q x y := by
  have seq := classRead n lit read
  have old := (ClassList.properties lit).chain q s ps seq
  have same := keepType n lit q (c := cls 1) (by rw [tag_cls]; decide)
  have transfer := allTyped n lit ps 1 (by decide)
  cases ClassList.chainCases lit s ps seq with
  | empty =>
    exact old.trans ((emptyChain (i := I) (ClassList.properties lit).reflexive q).symm.trans
      ((keepType n lit q (c := cls 13) (by rw [tag_cls]; decide)).trans (emptyChain (i := J) refl q)))
  | universal _ rep =>
    have t := ClassList.isProperty lit 13
    exact old.trans ((repeated (ClassList.relations lit) rep t (full lit) q).symm.trans
      (repeated r rep ((keepType n lit (prop 13) (c := cls 1) (by rw [tag_cls]; decide)).mp t)
        (full lit) q))
  | single _ => exact old.trans ((SingletonProperty.subproperty_iff (ClassList.relations lit) _ _).symm.trans
      (SingletonProperty.subproperty_iff r _ _))
  | @blocked _ pre _ _ =>
    refine old.trans (and_congr same (and_congr transfer (iff_of_true ?_ ?_)))
    · intro x y path
      obtain ⟨z,_,last⟩ := (PropertyPath.append I pre _ x y).mp path
      exact (ClassList.noTerminalPath lit z y last).elim
    · intro x y path
      obtain ⟨z,_,last⟩ := (PropertyPath.append J pre _ x y).mp path
      obtain ⟨w,first,finish⟩ := (PropertyPath.two J _ _ _ _).mp last
      exact (ClassList.noTerminalPath lit z y ((PropertyPath.two I _ _ _ _).mpr
        ⟨w,old_type n lit first,finish⟩)).elim
  | @dataBlocked _ pre _ _ =>
    refine old.trans (and_congr same (and_congr transfer (iff_of_true ?_ ?_)))
    · intro x y path
      obtain ⟨z,_,last⟩ := (PropertyPath.append I pre _ x y).mp path
      exact (ClassList.noDataPath lit z y last).elim
    · intro x y path
      obtain ⟨z,_,last⟩ := (PropertyPath.append J pre _ x y).mp path
      exact (noDataPath n lit z y last).elim
  | untyped _ bad =>
    exact iff_of_false (fun hit => bad ((old.mp hit).2.1))
      (fun h => bad (transfer.mpr h.2.1))

#print axioms hasKey
#print axioms chain
end L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
