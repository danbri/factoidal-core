/-
A structural client of DirectProductCardinality and DirectProductModel.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Infer candidate diagrams from an axiom closure. A model must satisfy
every premise. A contradiction may use a subset but must establish
every condition needed for the product law. No domain enumeration or
bounded integer arithmetic enters either check.
-/
import L4Factoidal.OWL.DirectProductModel

namespace L4Factoidal.OWL.ProductCardinalityCheck
open L4Factoidal.RDF Struct DS.ProductCardinality

private inductive Fact where
  | unit (root point : WfIri)
  | existsTo (src prop dst : WfIri)
  | count (dst inv : WfIri) (n : Nat)
  | fn (p : WfIri)
  | inv (p q : WfIri)
  | dom (p c : WfIri)
  | range (p c : WfIri)
  | trivial
  deriving DecidableEq

private def inverse (p q : WfIri) : Fact :=
  if p.val ≤ q.val then .inv p q else .inv q p

private def pair : ClassExpr → ClassExpr → Option Fact
  | .cls c, .oneOf [.named d] => some (.unit c d)
  | .cls c, .someValuesFrom (.prop p) (.cls d) => some (.existsTo c p d)
  | .cls c, .exactCard n (.prop p) none => some (.count c p n)
  | _, _ => none

private def read : Axiom → Option Fact
  | .objectPropertyCharacteristic _ .functional (.prop p) => some (.fn p)
  | .inverseObjectProperties _ (.prop p) (.prop q) => some (inverse p q)
  | .objectPropertyDomain _ (.prop p) (.cls c) => some (.dom p c)
  | .objectPropertyRange _ (.prop p) (.cls c) => some (.range p c)
  | .equivalentClasses _ [a,b] => pair a b <|> pair b a
  | .classAssertion _ (.cls c) _ => if c = DS.thing then some .trivial else none
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => some .trivial
  | _ => none

private def linkFacts (l : Link) (src dst : WfIri) : List Fact :=
  [.fn l.forward, inverse l.forward l.backward, .dom l.forward src,
   .range l.forward dst, .existsTo src l.forward dst, .count dst l.backward l.count]

private def required (t : Diagram) : List Fact :=
  .unit t.root t.point :: (linkFacts t.first t.rows t.root ++
    (linkFacts t.second t.cells t.rows ++ linkFacts t.direct t.cells t.root))

private def inverseOf (p : WfIri) : Fact → Option WfIri
  | .inv f g => if f == p then some g else if g == p then some f else none
  | _ => none

private def countAt (dst inv : WfIri) : Fact → Option Nat
  | .count d g n => if d == dst && g == inv then some n else none
  | _ => none

private def arrows (fs : List Fact) (dst : WfIri) : Fact → List (WfIri × Link)
  | .existsTo src p d =>
    if d == dst then
      (fs.filterMap (inverseOf p)).flatMap fun q =>
        (fs.filterMap (countAt dst q)).map fun n => (src,⟨p,q,n⟩)
    else []
  | _ => []

private def diagrams (fs : List Fact) : Fact → List Diagram
  | .unit root point =>
    let intoRoot := fs.flatMap (arrows fs root)
    intoRoot.flatMap fun (rows,p) =>
      (fs.flatMap (arrows fs rows)).flatMap fun (cells,q) =>
        intoRoot.filterMap fun (src,r) =>
          if src == cells then some ⟨point,root,rows,cells,p,q,r⟩ else none
  | _ => []

private def candidates (xs : List Axiom) : List Diagram :=
  let fs := (xs.filterMap read).eraseDups
  fs.flatMap (diagrams fs)

private def agrees (t : Diagram) : Bool :=
  t.first.count * t.second.count == t.direct.count

private def accepts (xs : List Axiom) (t : Diagram) : Bool :=
  let facts := Fact.trivial :: required t
  agrees t && decide (t.Separate ∧ 0 < t.first.count ∧ 0 < t.second.count) &&
  xs.all fun ax => (read ax).any fun f => decide (f ∈ facts)

private def clashes (xs : List Axiom) (t : Diagram) : Bool :=
  let facts := xs.filterMap read
  !agrees t && (required t).all fun f => decide (f ∈ facts)

/-- The positive case needs separate interpretations for the predicates
and positive factors for both reverse cardinality implications. -/
def consistent (xs : List Axiom) : Bool := (candidates xs).any (accepts xs)

/-- The necessary equality also holds without separation or positivity. -/
def inconsistent (xs : List Axiom) : Bool := (candidates xs).any (clashes xs)

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    (I : DS.Interpretation v Obj Data)

private def holds : Fact → Prop
  | .unit c d => ∀ x, I.cls c x ↔ x = I.named d
  | .existsTo a p b => ∀ x, I.cls a x ↔ ∃ y, I.obj p x y ∧ I.cls b y
  | .count c p n => ∀ x, I.cls c x ↔ Direct.Exact n (I.obj p x)
  | .fn p => ∀ x y z, I.obj p x y → I.obj p x z → y = z
  | .inv p q => ∀ x y, I.obj p x y ↔ I.obj q y x
  | .dom p c => ∀ x y, I.obj p x y → I.cls c x
  | .range p c => ∀ x y, I.obj p x y → I.cls c y
  | .trivial => True

private theorem inverse_iff (p q : WfIri) :
    holds I (inverse p q) ↔ ∀ x y, I.obj p x y ↔ I.obj q y x := by
  unfold inverse
  split
  · rfl
  · exact ⟨fun h x y => (h y x).symm,fun h x y => (h y x).symm⟩

private theorem link_iff (l : Link) (a b : WfIri) :
    (∀ f ∈ linkFacts l a b, holds I f) ↔ l.Realized I a b := by
  simp only [linkFacts, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, inverse_iff]
  rfl

private theorem required_iff (t : Diagram) :
    (∀ f ∈ required t, holds I f) ↔ t.Realized I := by
  simp only [required, List.forall_mem_cons, List.forall_mem_append, link_iff]
  rfl

private theorem pair_iff {a b : ClassExpr} {f : Fact} (h : pair a b = some f) :
    (∀ x, I.expr a x ↔ I.expr b x) ↔ holds I f := by
  unfold pair at h
  split at h <;> cases h
  · simp [DS.Interpretation.expr, DS.Interpretation.individual, holds, eq_comm]
  · rw [holds]
    simp only [DS.Interpretation.expr, DS.Interpretation.op]
  · simp [DS.Interpretation.expr, DS.Interpretation.op, holds, Direct.Exact]

private theorem equiv_iff (anns : List Annotation) (a b : ClassExpr) :
    I.holds (.equivalentClasses anns [a,b]) ↔ ∀ x, I.expr a x ↔ I.expr b x := by
  constructor
  · exact fun h => h a (by simp) b (by simp)
  · intro h u hu w hw x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu hw
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    · rfl
    · exact h x
    · exact (h x).symm
    · rfl

private theorem read_iff {ax : Axiom} {f : Fact} (h : read ax = some f) :
    I.holds ax ↔ holds I f := by
  unfold read at h
  split at h
  · cases h; rfl
  · cases h; exact (inverse_iff I _ _).symm
  · cases h; rw [DS.Interpretation.holds, holds]; simp only [DS.Interpretation.expr]
    rfl
  · cases h; rw [DS.Interpretation.holds, holds]; simp only [DS.Interpretation.expr]
    rfl
  · next anns a b =>
    rw [equiv_iff]
    cases eq : pair a b with
    | some g =>
      have : g = f := by simpa [eq] using h
      subst g
      exact pair_iff I eq
    | none =>
      have rev : pair b a = some f := by simpa [eq] using h
      rw [← pair_iff I rev]
      exact ⟨fun k x => (k x).symm,fun k x => (k x).symm⟩
  · split at h
    · next e =>
      cases h
      cases e
      rw [DS.Interpretation.holds, DS.Interpretation.expr]
      exact iff_true_intro (I.thing _)
    · contradiction
  all_goals cases h <;> rfl

/-- The constructed root and a row witness distinct objects. This does
not imply that every model has distinct named individuals. -/
theorem consistent_nontrivial (v : DS.Vocabulary D) {xs : List Axiom} (h : consistent xs = true) :
    ∃ (Obj Data : Type) (I : DS.Interpretation v Obj Data),
      I.Model (fun ax => ax ∈ xs) ∧ ∃ x y : Obj, x ≠ y := by
  obtain ⟨t,_,ok⟩ := List.any_eq_true.mp h
  simp only [accepts, agrees, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨eq,sep,hn,hm⟩,all⟩ := ok
  obtain ⟨o,d,J,model,distinct⟩ := Diagram.realize v sep hn hm eq
  refine ⟨o,d,J,J.satisfies_model ?_,distinct⟩
  intro ax mem
  have hit := List.all_eq_true.mp all ax mem
  cases rd : read ax with
  | none => simp [rd] at hit
  | some f =>
    apply (read_iff J rd).mpr
    have used : f ∈ Fact.trivial :: required t := by simpa [rd] using hit
    rcases List.mem_cons.mp used with rfl | rest
    · trivial
    · exact (required_iff J t).mpr model f rest

theorem consistent_sound (v : DS.Vocabulary D) {xs : List Axiom} (h : consistent xs = true) :
    DS.Satisfiable v (fun ax => ax ∈ xs) := by
  obtain ⟨o,d,J,model,_⟩ := consistent_nontrivial v h
  exact ⟨o,d,J,model⟩

theorem inconsistent_sound (v : DS.Vocabulary D) {xs : List Axiom} (h : inconsistent xs = true) :
    ¬ DS.Satisfiable v (fun ax => ax ∈ xs) := by
  obtain ⟨t,_,ok⟩ := List.any_eq_true.mp h
  obtain ⟨bad,all⟩ := Bool.and_eq_true_iff.mp ok
  intro sat
  obtain ⟨o,d,J,world⟩ := (DS.satisfiable_iff_satisfied v _).mp sat
  have model : t.Realized J := by
    apply (required_iff J t).mp
    intro f mem
    obtain ⟨ax,ha,rd⟩ := List.mem_filterMap.mp (of_decide_eq_true (List.all_eq_true.mp all f mem))
    exact (read_iff J rd).mp (world ax ha)
  have eq := Diagram.product J model
  simp [agrees,eq] at bad

private theorem candidates_congr {xs ys : List Axiom} (same : ∀ ax, ax ∈ xs ↔ ax ∈ ys)
    (t : Diagram) : t ∈ candidates xs ↔ t ∈ candidates ys := by
  have facts (f : Fact) : f ∈ (xs.filterMap read).eraseDups ↔ f ∈ (ys.filterMap read).eraseDups := by
    simp only [List.mem_eraseDups, List.mem_filterMap, same]
  have links (d : WfIri) (f : Fact) (l : WfIri × Link) :
      l ∈ arrows ((xs.filterMap read).eraseDups) d f ↔ l ∈ arrows ((ys.filterMap read).eraseDups) d f := by
    unfold arrows
    split
    · split
      · simp only [List.mem_flatMap, List.mem_filterMap, List.mem_map, facts]
      · rfl
    · rfl
  have plans (f : Fact) :
      t ∈ diagrams ((xs.filterMap read).eraseDups) f ↔ t ∈ diagrams ((ys.filterMap read).eraseDups) f := by
    unfold diagrams
    split
    · simp only [List.mem_flatMap, List.mem_filterMap, facts, links]
    · rfl
  simp only [candidates, List.mem_flatMap, facts, plans]

theorem consistent_congr {xs ys : List Axiom} (same : ∀ ax, ax ∈ xs ↔ ax ∈ ys) :
    consistent xs = consistent ys := by
  rw [Bool.eq_iff_iff]
  simp only [consistent, List.any_eq_true, candidates_congr same, accepts, Bool.and_eq_true,
    List.all_eq_true, same]

theorem inconsistent_congr {xs ys : List Axiom} (same : ∀ ax, ax ∈ xs ↔ ax ∈ ys) :
    inconsistent xs = inconsistent ys := by
  rw [Bool.eq_iff_iff]
  simp only [inconsistent, List.any_eq_true, candidates_congr same, clashes, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq, List.mem_filterMap, same]

#print axioms consistent_congr
#print axioms inconsistent_congr
#print axioms consistent_nontrivial
#print axioms consistent_sound
#print axioms inconsistent_sound

end L4Factoidal.OWL.ProductCardinalityCheck
