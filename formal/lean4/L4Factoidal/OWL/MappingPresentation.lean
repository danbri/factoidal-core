/-
A fixed enumeration for finite OWL mapping clients. Only the set of
triples determines the result. Blank node identifiers are taken in a
shared scope. This operation preserves them and does no relabelling.
-/
import L4Factoidal.RDF.GraphDenotation

namespace L4Factoidal.OWL.Mapping.Presentation
open L4Factoidal.RDF

-- Prefix each subject and predicate in separate fields. The subject
-- tag is independent of its spelling, even for arbitrary blank labels.
private def prefixFields : Subject → WfIri → List String → List String
  | .iri i, p, rest => "I" :: i.val :: p.val :: rest
  | .bnode b, p, rest => "B" :: b :: p.val :: rest

private theorem prefixFields_eq {s t : Subject} {p q : WfIri} {x y : List String} :
    prefixFields s p x = prefixFields t q y ↔ s = t ∧ p = q ∧ x = y := by
  cases s <;> cases t <;> simp [prefixFields, Subtype.ext_iff]

private def direction : Option TextDirection → String
  | none => ""
  | some .ltr => "ltr"
  | some .rtl => "rtl"

private theorem direction_eq {x y : Option TextDirection} : direction x = direction y ↔ x = y := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> decide

private theorem lang_eq {x y : Option String} : x.toList = y.toList ↔ x = y := by
  cases x <;> cases y <;> simp

private def termFields : Term → List String
  | .iri i => ["I", i.val]
  | .bnode b => ["B", b]
  | .literal l =>
    "L" :: l.val.lexicalForm :: l.val.datatype.val :: direction l.val.direction :: l.val.langTag.toList
  | .tripleTerm s p o => "T" :: prefixFields s p (termFields o)

private theorem termFields_inj {x y : Term} (eq : termFields x = termFields y) : x = y := by
  induction x generalizing y <;> cases y <;>
    simp [termFields, prefixFields_eq, direction_eq, lang_eq] at eq
  case iri.iri => exact congrArg Term.iri (Subtype.ext eq)
  case bnode.bnode => exact congrArg Term.bnode eq
  case literal.literal =>
    apply congrArg Term.literal
    apply Subtype.ext
    exact (Literal.mk.injEq ..).mpr ⟨eq.1, Subtype.ext eq.2.1, eq.2.2.2, eq.2.2.1⟩
  case tripleTerm.tripleTerm _ _ _ ih _ _ _ =>
    exact (Term.tripleTerm.injEq ..).mpr ⟨eq.1, eq.2.1, ih eq.2.2⟩

private def key (t : Triple) := prefixFields t.s t.p (termFields t.o)

private theorem key_inj {x y : Triple} (h : key x = key y) : x = y := by
  obtain ⟨s, p, o⟩ := prefixFields_eq.mp h
  exact (Triple.mk.injEq ..).mpr ⟨s, p, termFields_inj o⟩

-- Compute the structural keys once before the comparison sort.
private structure Row where
  triple : Triple
  fields : List String
  ok : fields = key triple

private def row (t : Triple) : Row := ⟨t, key t, rfl⟩
private def before (x y : Row) : Bool := (compare x.fields y.fields).isLE
private def rows (xs : List Triple) : List Row := (xs.eraseDups.map row).mergeSort before

private theorem antisymm {x y : Row} (xy : before x y) (yx : before y x) : x = y := by
  have eq : x.fields = y.fields :=
    Std.LawfulEqOrd.eq_of_compare (Std.OrientedCmp.isLE_antisymm xy yx)
  rw [x.ok, y.ok] at eq
  have h := key_inj eq
  cases x
  cases y
  simp_all

private theorem sorted (xs : List Triple) : (rows xs).Pairwise fun x y => before x y = true := by
  refine List.pairwise_mergeSort (le := before) ?_ ?_ _
  · exact fun _ _ _ => Std.TransOrd.isLE_trans
  intro x y
  unfold before
  rw [Std.OrientedOrd.eq_swap]
  cases compare y.fields x.fields <;> rfl

private theorem unique (xs : List Triple) : xs.eraseDups.Nodup := by
  match xs with
  | [] => exact .nil
  | t :: ts =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, unique (ts.filter fun u => !u == t)⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Finite execution order within a fixed blank node scope. -/
def canonical (xs : List Triple) : List Triple := (rows xs).map Row.triple

private theorem perm (xs : List Triple) : (canonical xs).Perm xs.eraseDups := by
  have p := (List.mergeSort_perm (xs.eraseDups.map row) before).map Row.triple
  simpa [canonical, rows, List.map_map, Function.comp_def, row] using p

theorem nodup (xs : List Triple) : (canonical xs).Nodup :=
  (perm xs).nodup_iff.mpr (unique xs)

theorem den (xs : List Triple) : GraphDen.ofList (canonical xs) = .ofList xs := by
  apply GraphDen.ofList_eq_iff.mpr
  intro t
  rw [(perm xs).mem_iff, List.mem_eraseDups]

theorem congr {xs ys : List Triple} (same : GraphDen.ofList xs = .ofList ys) :
    canonical xs = canonical ys := by
  apply congrArg (List.map Row.triple)
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ => antisymm) (sorted xs) (sorted ys) ?_
  have p : xs.eraseDups.Perm ys.eraseDups := by
    apply (List.perm_ext_iff_of_nodup (unique xs) (unique ys)).mpr
    simpa only [List.mem_eraseDups] using GraphDen.ofList_eq_iff.mp same
  exact (List.mergeSort_perm _ _).trans
    ((p.map row).trans (List.mergeSort_perm _ _).symm)

theorem idempotent (xs : List Triple) : canonical (canonical xs) = canonical xs :=
  congr (den xs)

#print axioms key_inj
#print axioms nodup
#print axioms den
#print axioms congr
#print axioms idempotent

end L4Factoidal.OWL.Mapping.Presentation
