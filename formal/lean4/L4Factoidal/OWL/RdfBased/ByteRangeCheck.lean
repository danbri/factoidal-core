/-
Finite certificates for OWL 2 RDF-Based Semantics, Tables 5.6 and 5.8.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Two ranges on one property give a finite cover of its values.
The checker finds inclusive endpoints and compares the interval
length with a lower bound. It need not enumerate any values.
-/
import L4Factoidal.OWL.RdfBased.ByteRange
import L4Factoidal.OWL.RdfBased.CardinalityInput
import L4Factoidal.OWL.NumericRangeBounds

namespace L4Factoidal.OWL.RdfBased.ByteRangeCheck
open L4Factoidal.RDF Spec2004 RL DS.Numeric RestrictionTables
open CardinalityInput (entries)

/-- Candidates for the two endpoints. The tests against the value spaces
below, including the adjacent integer outside the interval, certify them. -/
private def lows : List Int := [0, 1, -128, -32768, -2147483648, -9223372036854775808]
private def highs : List Int :=
  [-1, 0, 127, 255, 32767, 65535, 2147483647, 4294967295, 9223372036854775807,
   18446744073709551615]

private def ranges (xs : List Triple) (q : Subject) : List WfIri :=
  xs.filterMap fun t => match t.o with
    | .iri d => if t.s = q ∧ t.p = rdfsRange then some d else none
    | _ => none

private theorem range_iff {xs : List Triple} {q : Subject} {d : WfIri} :
    d ∈ ranges xs q ↔ (⟨q,rdfsRange,.iri d⟩ : Triple) ∈ xs := by
  rw [ranges,List.mem_filterMap]
  constructor
  · rintro ⟨⟨s,p,t⟩,mem,eq⟩
    cases t <;> try contradiction
    rename_i j
    change (if s = q ∧ p = rdfsRange then some j else none) = some d at eq
    split at eq <;> try contradiction
    next h => obtain ⟨rfl,rfl⟩ := h; cases eq; exact mem
  · intro mem
    exact ⟨_,mem,if_pos ⟨rfl,rfl⟩⟩

private def lower : Bound → Bool
  | .minimum | .exactly => true
  | .maximum => false

/-- The two endpoints may be supplied by the same range assertion. A
class with an impossible restriction can still be empty, so the check
requires evidence of an instance. -/
private def search (xs : List Triple) (accept : Subject → Subject → Nat → Int → Int → Bool) : Bool :=
  (xs.any fun t => t.p == rdfsRange) &&
  (entries xs).any fun e =>
    lower e.kind && xs.any fun t =>
      t.p == rdfType && t.o == e.node.toTerm &&
      (ranges xs e.property).any fun a => lows.any fun lo =>
        decide (inBounds a lo ∧ ¬ inBounds a (lo - 1)) &&
        (ranges xs e.property).any fun b => highs.any fun hi =>
          decide (inBounds b hi ∧ ¬ inBounds b (hi + 1)) &&
          accept t.s e.property e.n lo hi

def clash (xs : List Triple) : Bool :=
  search xs (fun _ _ n lo hi => decide ((hi - lo + 1).toNat < n)) &&
    AliasProjection.compatible xs

private theorem search_congr {xs ys : List Triple} (source : ∀ t, t ∈ xs ↔ t ∈ ys)
    (accept : Subject → Subject → Nat → Int → Int → Bool) :
    search xs accept = search ys accept := by
  apply Bool.eq_iff_iff.mpr
  simp only [search,List.any_eq_true,range_iff,CardinalityInput.entries_congr source,
    Bool.and_eq_true,source]

theorem clash_congr {xs ys : List Triple} (source : ∀ t, t ∈ xs ↔ t ∈ ys) :
    clash xs = clash ys := by
  rw [clash,clash,search_congr source,AliasProjection.compatible_congr source]

section
variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
  {r : Reading} {multiple : Bool} {v : Vocabulary} {i : RDF.Interp} {l : Assignment i}
  {p : Parameters i} {embed : JointDatatypes.Domain o → i.idom}
  {xs : List Triple} {g : Graph2004} {pg : g.Projectable} {α : BnodeAssignment i.idom}
  (sem : Rdf2004.Interpretation (JointDatatypes.rdf o iri tag r) multiple v l p embed)
  (proj : g.project pg = .ofList xs) (cover : v.Covers g) (sat : ∀ t, g t → Holds l α t)
include sem proj cover sat

private theorem result {accept : Subject → Subject → Nat → Int → Int → Bool}
    (ok : search xs accept = true) :
    ∃ x q n lo hi, accept x q n lo hi = true ∧ n ≤ (hi - lo + 1).toNat ∧
      (n = (hi - lo + 1).toNat → ∀ k : Nat, lo ≤ k → (k : Int) ≤ hi →
        i.iext (denotSubject i α q) (denotSubject i α x) (p.numbers.value k)) := by
  simp only [search,List.any_eq_true,range_iff,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨_,e,mem,kind,⟨x,_,_⟩,member,⟨hp,hu⟩,a,left,lo,_,⟨al,below⟩,b,right,hi,_,
    ⟨bh,above⟩,hit⟩ := ok
  simp only at hp hu
  cases hp
  cases hu
  have bounds (t : Int) (at' : inBounds a t) (bt : inBounds b t) : lo ≤ t ∧ t ≤ hi := by
    constructor
    · by_cases lt : t < lo
      · exact (below (inBounds_between at' al (by omega) (by omega))).elim
      · omega
    · by_cases lt : hi < t
      · exact (above (inBounds_between bh bt (by omega) (by omega))).elim
      · omega
  obtain ⟨onP,count⟩ := CardinalityInput.read proj sat sem cover mem
  refine ⟨x,e.property,e.n,lo,hi,hit,ByteRange.cardinality sem (inBounds_type al)
    (inBounds_type bh) bounds (CardinalityInput.link proj sat (y := .iri a) left)
    (CardinalityInput.link proj sat (y := .iri b) right)
    (CardinalityInput.link proj sat (y := e.node) member) onP ?_⟩
  generalize e.kind = how at kind count
  cases how with
  | maximum => contradiction
  | minimum => exact .inr count
  | exactly => exact .inl count
end

variable (o : JointDatatypes.Options) (iri : WfIri → Prop) (tag : String → Prop)
  (r : Reading) (multiple : Bool) {xs : List Triple}

theorem clash_sound (ok : clash xs = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
      ¬ Rdf2004.Consistent (JointDatatypes.rdf o iri tag r) multiple (· = g) := by
  obtain ⟨checked,compatible⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨AliasProjection.exists_compatible compatible,?_⟩
  intro g pg proj consistent
  obtain ⟨v,i,l,p,embed,sem,cover,α,sat⟩ := Rdf2004.consistent_singleton.mp consistent
  obtain ⟨_,_,_,_,_,over,le,_⟩ := result sem proj cover sat checked
  exact Nat.not_lt_of_ge le (of_decide_eq_true over)

#print axioms clash_congr
#print axioms clash_sound
end L4Factoidal.OWL.RdfBased.ByteRangeCheck
