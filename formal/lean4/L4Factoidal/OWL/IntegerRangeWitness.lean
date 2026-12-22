/-
One family of models and countermodels for OWL 2 Direct Semantics,
Tables 3, 4, 7 and 10.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Use a single object and a finite set of distinct integer successors per
ordinary data property. A block may omit one value in its interior.
No bound on cardinalities or enumeration of integer values is required.
Each candidate must satisfy the entire premise. Failure is inconclusive.
-/
import L4Factoidal.OWL.NumericEnumeration
import L4Factoidal.OWL.IntegerCode
import L4Factoidal.OWL.SingletonWitness

namespace L4Factoidal.OWL.IntegerRangeWitness
open L4Factoidal.RDF Struct DS.Numeric RealValue

private structure Block where
  start : Int
  size : Nat
  omitValue : Int

namespace Block
variable (b : Block)

-- Shift the suffix by one to leave a single hole. Placing the hole
-- just beyond the end gives an ordinary contiguous block.
private def point (i : Nat) : Int :=
  let z := b.start + i
  if b.omitValue ≤ z then z + 1 else z

private def value (i : Fin b.size) : Int := b.point i.val

private theorem distinct (i j : Fin b.size) : b.value i = b.value j → i = j := by
  intro h
  apply Fin.ext
  simp only [value, point] at h
  split at h <;> split at h <;> omega

private theorem omits (i : Fin b.size) : b.value i ≠ b.omitValue := by
  simp only [value, point]
  split <;> omega

private theorem monotone {i j : Nat} (le : i ≤ j) : b.point i ≤ b.point j := by
  simp only [point]
  split <;> split <;> omega

private def inside (t : WfIri) : Bool :=
  decide (b.size = 0 ∨ (inBounds t (b.point 0) ∧ inBounds t (b.point (b.size - 1))))

private theorem inside_iff (t : WfIri) :
    b.inside t = true ↔ ∀ i, inBounds t (b.value i) := by
  rw [inside, decide_eq_true_eq]
  constructor
  · rintro (empty | ⟨lo,hi⟩) i
    · have := i.isLt
      omega
    · exact inBounds_between lo hi (b.monotone (Nat.zero_le i.val))
        (b.monotone (by have := i.isLt; omega))
  · intro all
    by_cases empty : b.size = 0
    · exact .inl empty
    · exact .inr ⟨all ⟨0, by omega⟩, all ⟨b.size - 1, by omega⟩⟩

end Block

private abbrev Rows := WfIri → Block

private def ordinary (p : WfIri) : Bool := p != DS.topData && p != DS.bottomData

private def within (b : Block) : DataRange → Bool
  | .datatype t => decide (integerType t) && b.inside t
  | _ => false

-- We only use a qualified count if all successors meet the qualifier.
private def qualifies (rows : Rows) (p : WfIri) (r : Option DataRange) : Bool :=
  ordinary p && r.toList.all (within (rows p))

private def accepts (rows : Rows) : Axiom → Bool
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | .classAssertion _ (.cls t) _ => t != DS.nothing
  | .dataPropertyRange _ p r => ordinary p && within (rows p) r
  | .classAssertion _ (.dataMinCard n p r) _ =>
    qualifies rows p r && decide (n ≤ (rows p).size)
  | .classAssertion _ (.dataMaxCard n p r) _ =>
    qualifies rows p r && decide ((rows p).size ≤ n)
  | .classAssertion _ (.dataExactCard n p r) _ =>
    qualifies rows p r && decide (n = (rows p).size)
  | _ => false

private def requested (p : WfIri) : Axiom → Option Nat
  | .classAssertion _ (.dataMinCard n q _) _
  | .classAssertion _ (.dataExactCard n q _) _ => if p = q then some n else none
  | _ => none

-- Try blocks on either side of zero, touching zero or centred on it.
private def starts : List (Nat → Int) :=
  [fun _ => 0, fun _ => 1, fun n => -(n : Int), fun n => 1 - (n : Int),
   fun n => -((n / 2 : Nat) : Int)]

private def candidate (xs : List Axiom) (extra : Option WfIri) (hole : Option (WfIri × Int))
    (start : Nat → Int) : Rows := fun p =>
  let need := ((xs.filterMap (requested p)).max?).getD 0
  let size := if extra = some p then max 1 need else need
  let lo := start size
  let full : Block := ⟨lo,size,lo + size⟩
  match hole with
  | none => full
  | some (q,z) =>
    -- A hole below the block shifts every index up one. Compensate
    -- at the starting point and leave unrelated properties unchanged.
    if p = q then ⟨if z < lo then lo - 1 else lo, size, z⟩ else full

private def search (xs : List Axiom) (extra : Option WfIri) (hole : Option (WfIri × Int))
    (test : Rows → Bool) : Bool :=
  starts.any fun start =>
    let rows := candidate xs extra hole start
    xs.all (accepts rows) && test rows

def consistent (xs : List Axiom) : Bool := search xs none none (fun _ => true)

-- For a false range axiom we need an actual successor outside the
-- range. For a false assertion we must omit the value itself.
private def refute (xs : List Axiom) : Axiom → Bool
  | .dataPropertyRange _ p (.datatype t) =>
    ordinary p && decide (integerType t) &&
      search xs (some p) none (fun rows => !(rows p).inside t)
  | .dataPropertyAssertion _ p _ l =>
    ordinary p && (IntegerCode.read l).any fun z =>
      search xs none (some (p,z)) (fun rows => decide ((rows p).omitValue = z))
  | _ => false

def negative (xs ys : List Axiom) : Bool := ys.any (refute xs)

private theorem search_congr {xs xs' : List Axiom} (same : ∀ a, a ∈ xs ↔ a ∈ xs') :
    search xs = search xs' := by
  have counts (p : WfIri) :
      (xs.filterMap (requested p)).max? = (xs'.filterMap (requested p)).max? := by
    apply Option.ext
    intro n
    simp only [List.max?_eq_some_iff, List.mem_filterMap, same]
  have plans : candidate xs = candidate xs' := by
    funext extra hole start p
    simp only [candidate, counts]
  funext extra hole test
  rw [Bool.eq_iff_iff]
  simp only [search, plans, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, same]

/-- The search depends on the set of premises, including the set of
cardinality demands on each property. -/
theorem consistent_congr {xs xs' : List Axiom} (same : ∀ a, a ∈ xs ↔ a ∈ xs') :
    consistent xs = consistent xs' := by
  rw [consistent, consistent, search_congr same]

theorem negative_congr {xs xs' ys ys' : List Axiom}
    (left : ∀ a, a ∈ xs ↔ a ∈ xs') (right : ∀ a, a ∈ ys ↔ a ∈ ys') :
    negative xs ys = negative xs' ys' := by
  have eq : refute xs = refute xs' := by
    funext a
    unfold refute
    split <;> first | rfl | simp only [search_congr left]
  rw [Bool.eq_iff_iff]
  simp only [negative, List.any_eq_true, right, eq]

variable {V : Type} {D : DS.DatatypeMap V} {e : RealValue → V}
    (v : DS.Vocabulary D) (laws : Agrees D e)
    {xs : List Axiom} {p : WfIri} {rows : Rows} {x : Unit}

private def model (v : DS.Vocabulary D) (e : RealValue → V) (rows : Rows) :
    DS.Interpretation v Unit (Option V) :=
  { SingletonWitness.witness v with
    dp := fun p _ y => p = DS.topData ∨
      (ordinary p = true ∧ ∃ i, some (e (ofRat ↑((rows p).value i))) = y)
    topData := fun _ _ => .inl rfl
    bottomData := by simp [ordinary]; decide }

private theorem enumeration (e : RealValue → V) (hp : ordinary p = true) :
    IntegerEnumeration (model v e rows) e ((model v e rows).dp p x) (rows p).value := by
  have ne := bne_iff_ne.mp (Bool.and_eq_true_iff.mp hp).1
  exact ⟨(rows p).distinct, fun _ =>
    ⟨fun h => (h.resolve_left ne).2, fun h => .inr ⟨hp,h⟩⟩⟩

include laws

private theorem within_sound {r : DataRange} (hp : ordinary p = true)
    (ok : within (rows p) r = true) :
    ∀ y, (model v e rows).dp p x y → (model v e rows).range r y := by
  unfold within at ok
  split at ok <;> try contradiction
  obtain ⟨ht,inside⟩ := Bool.and_eq_true_iff.mp ok
  simp only [DS.Interpretation.range]
  exact ((enumeration v e hp).subset_iff laws (of_decide_eq_true ht)).mpr
    (((rows p).inside_iff _).mp inside)

private theorem count {r : Option DataRange} (ok : qualifies rows p r = true) (n : Nat) :
    Direct.AtLeast n ((model v e rows).dataFillers x p r) ↔ n ≤ (rows p).size := by
  obtain ⟨hp,all⟩ := Bool.and_eq_true_iff.mp ok
  have eq : (model v e rows).dataFillers x p r = (model v e rows).dp p x := by
    funext y
    apply propext
    refine ⟨And.left, fun hy => ⟨hy,?_⟩⟩
    intro t ht
    exact within_sound v laws hp (List.all_eq_true.mp all t (Option.mem_toList.mpr ht)) _ hy
  rw [eq]
  exact (enumeration v e hp).count laws n

private theorem accepts_sound {a : Axiom} (h : accepts rows a = true) :
    (model v e rows).holds a := by
  unfold accepts at h
  split at h <;> try contradiction
  all_goals rw [DS.Interpretation.holds]
  all_goals try trivial
  · rw [DS.Interpretation.expr]
    exact bne_iff_ne.mp h
  · obtain ⟨hp,ok⟩ := Bool.and_eq_true_iff.mp h
    exact fun _ => within_sound v laws hp ok
  all_goals
    rw [DS.Interpretation.expr]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  · exact (count v laws h.1 _).mpr h.2
  · exact fun many => Nat.not_succ_le_self _ (Nat.le_trans ((count v laws h.1 _).mp many) h.2)
  · rw [count v laws h.1, count v laws h.1, h.2]
    exact ⟨Nat.le_refl _, Nat.not_succ_le_self _⟩

private theorem search_sound {extra : Option WfIri} {hole : Option (WfIri × Int)} {test : Rows → Bool}
    (ok : search xs extra hole test = true) :
    ∃ rows, (model v e rows).Satisfies (fun a => a ∈ xs) ∧ test rows = true := by
  obtain ⟨start,_,hit⟩ := List.any_eq_true.mp ok
  obtain ⟨all,found⟩ := Bool.and_eq_true_iff.mp hit
  exact ⟨candidate xs extra hole start, fun a ha =>
    accepts_sound v laws (List.all_eq_true.mp all a ha), found⟩

omit laws in
theorem consistent_sound (v : DS.Vocabulary D) {e : RealValue → V} (laws : Agrees D e)
    {xs : List Axiom} (h : consistent xs = true) : DS.Satisfiable v (fun a => a ∈ xs) := by
  obtain ⟨rows,sat,_⟩ := search_sound v laws h
  exact ⟨_,_,model v e rows,(model v e rows).satisfies_model sat⟩

private theorem refute_sound {a : Axiom} (h : refute xs a = true) :
    ∃ rows, (model v e rows).Satisfies (fun b => b ∈ xs) ∧
      ∀ σ, ¬ ((model v e rows).reassign σ).holds a := by
  unfold refute at h
  split at h
  · rename_i _ p t
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rows,sat,miss⟩ := search_sound v laws h.2
    refine ⟨rows,sat,?_⟩
    intro σ holds
    have sub : ∀ y, (model v e rows).dp p () y → (model v e rows).datatype t y := by
      intro y hy
      have inside := holds () y hy
      rwa [DS.Interpretation.range] at inside
    have all := ((enumeration v e h.1.1).subset_iff laws h.1.2).mp sub
    rw [((rows p).inside_iff t).mpr all] at miss
    contradiction
  · rename_i _ p i l
    simp only [Bool.and_eq_true, Option.any_eq_true] at h
    obtain ⟨hp,z,read,found⟩ := h
    obtain ⟨rows,sat,eq⟩ := search_sound v laws found
    refine ⟨rows,sat,?_⟩
    intro σ holds
    have edge : (model v e rows).dp p () ((model v e rows).literal l) := holds
    obtain ⟨j,hit⟩ := ((enumeration v e hp).literal_mem laws (IntegerCode.sound read)).mp edge
    exact (rows p).omits j (hit.trans (of_decide_eq_true eq).symm)
  · contradiction

omit laws in
theorem negative_sound (v : DS.Vocabulary D) {e : RealValue → V} (laws : Agrees D e)
    {xs ys : List Axiom} (h : negative xs ys = true) :
    ¬ DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  obtain ⟨a,mem,hit⟩ := List.any_eq_true.mp h
  obtain ⟨rows,sat,bad⟩ := refute_sound v laws hit
  intro entails
  let J := model v e rows
  obtain ⟨σ,all⟩ := entails _ _ J (J.satisfies_model sat)
  exact bad σ (all a mem)

#print axioms consistent_congr
#print axioms negative_congr
#print axioms consistent_sound
#print axioms negative_sound
end L4Factoidal.OWL.IntegerRangeWitness
