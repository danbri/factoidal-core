/-
OWL 2 Direct Semantics, second edition, Tables 5, 6 and 9.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Two interpretations differing only in NAMED. The vocabulary has
individual names for a and b. The third object u need not be in NAMED.
-/
import L4Factoidal.OWL.DirectAxiomLaws
import L4Factoidal.OWL.DirectScope
import L4Factoidal.OWL.DirectKeyEditions
import L4Factoidal.OWL.DirectSingletonKey
import L4Factoidal.OWL.DirectMaximum

namespace L4Factoidal.OWL.DS.DirectKeyTests
open L4Factoidal.RDF Struct

private inductive Node where
  | a | b | u
  deriving DecidableEq

private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def r : WfIri := ⟨"urn:r", rfl⟩
private def d : WfIri := ⟨"urn:d", rfl⟩
private def nameA : WfIri := ⟨"urn:a", rfl⟩
private def nameB : WfIri := ⟨"urn:b", rfl⟩

private def voc : Vocabulary (DatatypeMap.empty Empty) := {
  Vocabulary.minimal _ with
  objects f := f = topObject ∨ f = bottomObject ∨ f = p ∨ f = q ∨ f = r
  data f := f = topData ∨ f = bottomData ∨ f = d
  individuals i := i = .named nameA ∨ i = .named nameB
  hasTopObject := .inl rfl
  hasBottomObject := .inr (.inl rfl)
  hasTopData := .inl rfl
  hasBottomData := .inr (.inl rfl)
}

/-- All three objects have p-value u. Only u has a q-value, b.
The data values of a and b are true and false respectively. Both
values occur for u. -/
private def sample (includeU : Bool) : Interpretation voc Node Bool where
  objNonempty := ⟨.a⟩
  defaultData := false
  embed := Empty.elim
  injective := by intro _ _ x; cases x
  cls c _ := c = DS.thing
  obj f x y :=
    if f = p then y = .u
    else if f = q then x = .u ∧ y = .b
    else if f = r then y = .b
    else f = DS.topObject
  dp f x w :=
    if f = d then
      match x with
      | .a => w = true
      | .b => w = false
      | .u => True
    else f = DS.topData
  named i := if i = nameB then .b else .a
  anonymous _ := .u
  isNamed x := x ≠ .u ∨ includeU = true
  datatype t _ := t = rdfsLiteral
  thing _ := rfl
  nothing _ := by decide
  topObject _ _ := rfl
  bottomObject _ _ := by change DS.bottomObject ≠ DS.topObject; decide
  topData _ _ := rfl
  bottomData _ _ := by change DS.bottomData ≠ DS.topData; decide
  literalTop _ := rfl
  agrees _ h := False.elim h
  named_mem i _ := by split <;> exact .inl (by decide)

private def objectKey : Axiom := .hasKey [] (.cls thing) [.prop p] []
private def dataKey : Axiom := .hasKey [] (.cls thing) [] [d]
private def inclusion (s t : WfIri) : Axiom :=
  .subObjectPropertyOf [] (.chain [.prop s, .prop t]) (.prop r)

theorem scope :
    Scope.axiom voc objectKey ∧ Scope.axiom voc dataKey ∧
    Scope.axiom voc (inclusion p q) ∧ Scope.axiom voc (inclusion q p) := by
  simp [Scope.axiom, objectKey, dataKey, inclusion, Scope.prop, Scope.expr,
    voc, Vocabulary.minimal]

/-- The shared object value has to be in NAMED. -/
theorem object_key : (sample false).holds objectKey ∧ ¬ (sample true).holds objectKey := by
  constructor
  · intro x y _ _ _ _ values _
    obtain ⟨z, hz, _, named⟩ := values (.prop p) (by simp)
    change z = .u at hz
    subst z
    exact absurd named (by simp [sample])
  · intro h
    have eq := h Node.a Node.b (by simp [Interpretation.expr, sample])
      (.inl (by decide)) (by simp [Interpretation.expr, sample]) (.inl (by decide))
      (by intro f hf; simp only [List.mem_singleton] at hf; subst f
          exact ⟨.u, rfl, rfl, .inr rfl⟩) (by simp)
    contradiction

/-- The subjects must also be in NAMED. A single shared data value
suffices, even though u has another value as well. -/
theorem data_key : (sample false).holds dataKey ∧ ¬ (sample true).holds dataKey := by
  constructor
  · intro x y _ nx _ ny _ values
    obtain ⟨w, hx, hy⟩ := values d (by simp)
    cases x <;> cases y <;> simp_all [sample]
  · intro h
    have eq := h Node.a Node.u (by simp [Interpretation.expr, sample])
      (.inl (by decide)) (by simp [Interpretation.expr, sample]) (.inr rfl)
      (by simp) (by intro f hf; simp only [List.mem_singleton] at hf; subst f
                    exact ⟨true, rfl, trivial⟩)
    contradiction

/-- A key on owl:Thing need not imply inverse functionality in
Direct Semantics. The shared object value u is outside NAMED.
For the data key it is one of the two subjects that is outside. -/
theorem singleton_key_limits :
    (sample false).holds objectKey ∧
    ¬ (sample false).characteristic .inverseFunctional (.prop p) ∧
    (sample false).holds dataKey ∧
    ¬ (∀ x y w, (sample false).dp d x w → (sample false).dp d y w → x = y) := by
  refine ⟨object_key.1,fun h => ?_,data_key.1,fun h => ?_⟩
  · exact (by decide : Node.a ≠ Node.b) (h .a .b .u rfl rfl)
  · exact (by decide : Node.a ≠ Node.u) (h .a .u true rfl trivial)

/-- In the same example with all objects named, the two equivalences
apply to the complete relations. Neither relation has unique sources. -/
theorem singleton_key_full :
    ((sample true).holds objectKey ↔
      (sample true).characteristic .inverseFunctional (.prop p)) ∧
    ((sample true).holds dataKey ↔
      ∀ x y w, (sample true).dp d x w → (sample true).dp d y w → x = y) := by
  have all (x : Node) : (sample true).isNamed x := .inr rfl
  exact ⟨(SingletonKey.object_2012 _ _ _ _).trans
          (SingletonKey.thing_object_iff _ _ _ (fun x z _ => ⟨all x,all z⟩)),
         (SingletonKey.data_2012 _ _ _ _).trans
          (SingletonKey.thing_data_iff _ _ _ (fun x _ _ => all x))⟩

private def sub : ClassExpr := .someValuesFrom (.prop q) (.cls thing)

/-- The qualifier selects u alone. Every object has at most one
p-predecessor in this nonempty class. There are three predecessors
of u in the whole domain. A qualified maximum alone therefore
does not give inverse functionality, even with all objects named. -/
theorem qualified_limit :
    let I := sample true
    I.expr sub .u ∧
    (∀ y, I.expr (.maxCard 1 (ObjPropExpr.prop p).converse (some sub)) y) ∧
    ¬ I.characteristic .inverseFunctional (.prop p) := by
  have only (x : Node) (hx : (sample true).expr sub x) : x = .u := by
    rw [sub,Interpretation.expr] at hx
    obtain ⟨_,edge,_⟩ := hx
    exact (show x = .u ∧ _ from edge).1
  refine ⟨?_,?_,fun h => (by decide : Node.a ≠ Node.b) (h .a .b .u rfl rfl)⟩
  · rw [sub,Interpretation.expr]
    exact ⟨.b,⟨rfl,rfl⟩,by rw [Interpretation.expr]; exact (sample true).thing _⟩
  · intro y
    apply ((sample true).objectMaxOne_qualified _ _ y).mpr
    exact fun x z _ hx _ hz => (only x hx).trans (only z hz).symm

/-- In the pattern of Keys-007 the subclass member can be an
unnamed successor. The two subjects share a data value. The named
one still need not belong to the subclass. This example starts with
the value itself and makes no assumption about parsing its spelling. -/
theorem anonymous_witness :
    let I := sample false
    I.holds dataKey ∧ I.isNamed .a ∧ I.dp d .a true ∧
    (∃ y, I.op (.prop p) .b y ∧ I.expr sub y ∧ I.dp d y true ∧ ¬ I.isNamed y) ∧
    ¬ I.expr sub .a := by
  refine ⟨data_key.1,.inl (by decide),rfl,⟨.u,rfl,?_,trivial,?_⟩,?_⟩
  · rw [sub,Interpretation.expr]
    exact ⟨.b,⟨rfl,rfl⟩,by rw [Interpretation.expr]; exact (sample false).thing _⟩
  · simp [sample]
  · rw [sub,Interpretation.expr]
    rintro ⟨_,hit,_⟩
    exact (by decide : Node.a ≠ Node.u) hit.1

/-- p followed by q entails an r-edge. The reversed chain has a
witness u → b → u but there is no r-edge from u to u. -/
theorem ordered_chain :
    (sample false).holds (inclusion p q) ∧ ¬ (sample false).holds (inclusion q p) := by
  constructor
  · rintro x y ⟨z, _, hz⟩
    have qzy := ((sample false).chain_one (.prop q) z y).mp hz
    exact qzy.2
  · intro h
    have bad := h Node.u Node.u ⟨Node.b, ⟨rfl, rfl⟩,
      ((sample false).chain_one (.prop p) _ _).mpr rfl⟩
    contradiction

/-- Structurally distinct operands still need disjoint extensions even
if their denotations coincide. Applying Table 5 to the example in
Structural Specification §2.1 makes the disjointness axiom impossible. -/
theorem equivalent_disjoint_clash {V Obj Data : Type} {D : DatatypeMap V}
    {v : Vocabulary D} (I : Interpretation v Obj Data) (c : ClassExpr) :
    ¬ I.holds (.disjointClasses [] [.union [c, .complement c], .cls DS.thing]) := by
  intro h
  obtain ⟨different, same⟩ := I.union_complement c
  obtain ⟨x⟩ := I.objNonempty
  have hx : I.expr (.cls DS.thing) x := by rw [Interpretation.expr]; exact I.thing x
  exact h _ (by simp) _ (by simp) different x ⟨by rw [same]; exact hx, hx⟩

private def universal : Ontology :=
  fun a => a = .hasKey [] (.cls thing) [.prop topObject] []

private def identify : Ontology :=
  fun a => a = .sameIndividual [] [.named nameA, .named nameB]

/-- In the 2012 reading both vocabulary names denote members of NAMED.
The universal object property supplies a common named value. -/
theorem universal_key_2012 : DS.Entails voc universal identify := by
  rintro o d I ⟨σ, hp⟩
  have k := hp _ rfl
  have na := I.named_mem nameA (.inl rfl)
  have nb := I.named_mem nameB (.inr rfl)
  have eq : I.named nameA = I.named nameB := by
    have all (x : o) : (I.reassign σ).expr (.cls thing) x := by
      rw [Interpretation.expr]
      exact I.thing x
    refine k _ _ (all _) na (all _) nb ?_ (by simp)
    intro f hf
    rw [List.mem_singleton] at hf
    subst f
    exact ⟨_, I.topObject _ _, I.topObject _ _, na⟩
  refine ⟨σ, ?_⟩
  rintro _ (rfl : identify _)
  simp [Interpretation.holds, Interpretation.individual, Interpretation.reassign, eq]

/-- The 2009 reading can see no names in the premise. The conclusion
mentions two names, but those occurrences have no effect on the key. -/
theorem universal_key_2009 : ¬ FirstEdition.Entails voc universal identify := by
  intro ent
  have pm : FirstEdition.Model (sample false) universal := by
    refine ⟨fun _ => .u, ?_⟩
    rintro _ (rfl : universal _) x y _ ⟨i, _, a, ha, hi⟩
    change a = _ at ha
    subst a
    simp [FirstEdition.mentions, FirstEdition.inClass] at hi
  obtain ⟨σ, goal⟩ := ent _ _ _ pm
  have eq := goal _ rfl (.named nameA) (by simp) (.named nameB) (by simp)
  exact absurd (show Node.a = Node.b from eq) (by decide)

private def noAxioms : Ontology := fun _ => False

/-- The reverse comparison puts the universal key in the conclusion.
In 2009 it cannot constrain anything when its closure contains no names. -/
theorem key_conclusion_2009 : FirstEdition.Entails voc noAxioms universal := by
  intro o d I _
  refine ⟨I.anonymous, ?_⟩
  rintro _ (rfl : universal _) x y _ ⟨i, _, a, ha, hi⟩
  change a = _ at ha
  subst a
  simp [FirstEdition.mentions, FirstEdition.inClass] at hi

/-- In 2012 both objects can already be in NAMED, independently
of the names appearing in the conclusion. -/
theorem key_conclusion_2012 : ¬ DS.Entails voc noAxioms universal := by
  intro entails
  let I := sample false
  have model : I.Model noAxioms := ⟨I.anonymous, fun _ h => False.elim h⟩
  obtain ⟨σ, h⟩ := entails _ _ I model
  have k := h _ rfl
  have all (x : Node) : (I.reassign σ).expr (.cls thing) x := by
    rw [Interpretation.expr]
    exact I.thing x
  have na : I.isNamed .a := .inl (by decide)
  have nb : I.isNamed .b := .inl (by decide)
  have eq : Node.a = Node.b := by
    refine k _ _ (all _) na (all _) nb ?_ (by simp)
    intro f hf
    rw [List.mem_singleton] at hf
    subst f
    exact ⟨Node.a, I.topObject .a .a, I.topObject .b .a, na⟩
  contradiction

/-- Consistency is preserved even though the two names of the shared
vocabulary do not occur in the key. The 2012 model can identify them. -/
theorem universal_consistent : DS.Satisfiable voc universal := by
  have names : FirstEdition.NamesIn voc universal := by
    rintro i ⟨a,ha,hi⟩
    change a = _ at ha
    subst a
    simp [FirstEdition.mentions, FirstEdition.inClass] at hi
  apply (FirstEdition.satisfiable_iff names).mp
  let I := sample false
  exact ⟨Node,Bool,I,key_conclusion_2009 _ _ I ⟨I.anonymous, fun _ h => False.elim h⟩⟩

#print axioms universal_consistent
#print axioms key_conclusion_2009
#print axioms key_conclusion_2012
#print axioms universal_key_2012
#print axioms universal_key_2009
#print axioms scope
#print axioms qualified_limit
#print axioms anonymous_witness
#print axioms singleton_key_limits
#print axioms singleton_key_full
#print axioms object_key
#print axioms data_key
#print axioms ordered_chain
#print axioms equivalent_disjoint_clash

end L4Factoidal.OWL.DS.DirectKeyTests
