/-
OWL 2 Direct Semantics §§2.1–2.5, second edition (11 December 2012).
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Proofs about definite JSON answers from the restricted graph reader.
The ontology in each conclusion is the structural translation of the
logical axioms assigned by AtomicGraph to the original default graph.
The renaming below supplies a vocabulary for those logical symbols.
It makes no claim about conformance of the source RDF mapping, validity
under OWL 2 DL global restrictions, parsing, or the compiled artefact.
-/
import Wasm.Ops.ReasonDl
import L4Factoidal.OWL.DirectFragment

namespace L4Wasm.Ops
open L4Factoidal.RDF L4Factoidal.OWL

namespace StructuralReading
open DS

/-! ## A faithful renaming

One block of 32 binary digits per Lean character suffices. The initial
letter after the namespace keeps the IRI nonempty even for the empty
name. This construction is confined to the proof. Neither JSON producer
computes a renamed IRI. -/

private noncomputable def digits : Nat → Nat → List Char
  | 0, _ => []
  | k+1, n => (if n % 2 = 0 then '0' else '1') :: digits k (n / 2)

private theorem digits_length (k n : Nat) : (digits k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ _ ih => simp [digits, ih]

private theorem digits_inj {k a b : Nat} (ha : a < 2^k) (hb : b < 2^k)
    (eq : digits k a = digits k b) : a = b := by
  induction k generalizing a b with
  | zero => simp at ha hb; omega
  | succ k ih =>
    rw [Nat.pow_succ] at ha hb
    obtain ⟨bit, rest⟩ := List.cons.inj eq
    have high := ih (a := a / 2) (b := b / 2) (by omega) (by omega) rest
    split at bit <;> split at bit <;> first | contradiction | omega

private noncomputable def block (c : Char) := digits 32 c.toNat

private theorem block_inj {l r : List Char}
    (eq : l.flatMap block = r.flatMap block) : l = r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons c cs => cases eq
  | cons c cs ih =>
    cases r with
    | nil => cases eq
    | cons d ds =>
      rw [List.flatMap_cons, List.flatMap_cons] at eq
      obtain ⟨head, tail⟩ := List.append_inj eq (by simp [block, digits_length])
      have hd : c = d := Char.toNat_inj.mp (digits_inj c.val.toNat_lt d.val.toNat_lt head)
      rw [hd, ih tail]

private noncomputable def iri (s : String) : WfIri :=
  ⟨String.ofList ('u' :: 'r' :: 'n' :: ':' :: 'e' :: 'x' :: 'a' :: 'm' ::
    'p' :: 'l' :: 'e' :: ':' :: 'n' :: s.toList.flatMap block), by simp [isIri]⟩

private theorem iri_inj {a b : String} (h : iri a = iri b) : a = b := by
  have eq := congrArg (fun i : WfIri => i.val.toList) h
  simp only [iri, String.toList_ofList, List.cons.injEq, true_and] at eq
  exact String.toList_inj.mp (block_inj eq)

private theorem urn (s : String) : (iri s).val.toList.head? = some 'u' := by
  simp [iri]

/-- The same renaming is used in both ontologies and across the three
sorts of names. Their interpretations remain independent. -/
noncomputable def names : Encoding := ⟨iri, iri, iri⟩

theorem faithful : names.Faithful := by
  refine ⟨iri_inj, iri_inj, iri_inj, ?_, ?_⟩
  · intro a
    constructor
    · intro bad
      exact (by decide : thing.val.toList.head? ≠ some 'u') (bad ▸ urn a)
    · intro bad
      exact (by decide : nothing.val.toList.head? ≠ some 'u') (bad ▸ urn a)
  · intro r
    constructor
    · intro bad
      exact (by decide : topObject.val.toList.head? ≠ some 'u') (bad ▸ urn r)
    · intro bad
      exact (by decide : bottomObject.val.toList.head? ≠ some 'u') (bad ▸ urn r)

/-- Any reference map may be used unchanged. No logical axiom of the
fragment contains a datatype, literal, data property or facet. -/
private theorem agrees {V : Type} (D : DatatypeMap V) : D.AgreesWith D :=
  fun _ _ _ => ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩

variable {V : Type} (D : DatatypeMap V)

noncomputable def context : Context D := names.context (agrees D)

noncomputable def theory (g : GraphDen) : (context D).Theory :=
  names.theory (agrees D) (AtomicGraph.ontology g)

theorem consistent_iff (g : GraphDen) :
    (context D).Consistent (theory D g) ↔ Direct.Satisfiable (AtomicGraph.ontology g) :=
  names.consistent_iff (agrees D) faithful _

theorem consequence_iff (g h : GraphDen) :
    (context D).Consequence (theory D g) (theory D h) ↔
      Direct.Entails (AtomicGraph.ontology g) (AtomicGraph.ontology h) :=
  names.consequence_iff (agrees D) faithful _ _

private theorem polarities {b : Bool} {P Q : Prop} (result : b = true ↔ P) (bridge : Q ↔ P) :
    (b = true ↔ Q) ∧ (b = false ↔ ¬ Q) := by
  have yes := result.trans bridge.symm
  exact ⟨yes, by rw [← yes]; cases b <;> simp⟩

end StructuralReading
open StructuralReading

/-- Both polarities of the consistency field for any datatype map.
A missing or null field does not meet the premise. -/
theorem owlConsistencyJson_structural {V : Type} (D : DS.DatatypeMap V)
    (ds : Dataset) (fuel : Nat) {b : Bool}
    (reported : (owlConsistencyJson ds fuel).getBool? "consistent" = some b) :
    AtomicDirect.Accepted ds.default ∧
      (b = true ↔ (context D).Consistent (theory D (.ofList ds.default))) ∧
      (b = false ↔ ¬ (context D).Consistent (theory D (.ofList ds.default))) := by
  obtain ⟨accepted, result⟩ := owlConsistencyJson_direct ds fuel reported
  exact ⟨accepted, polarities result (consistent_iff D _)⟩

/-- Both polarities of the entailment field, with one vocabulary for
the entire premise and conclusion together. -/
theorem owlEntailsJson_structural {V : Type} (D : DS.DatatypeMap V)
    (dsP dsC : Dataset) (optsJson : String) {b : Bool}
    (reported : (owlEntailsJson dsP dsC optsJson).getBool? "entailed" = some b) :
    AtomicDirect.Accepted dsP.default ∧ AtomicDirect.Accepted dsC.default ∧
      (b = true ↔ (context D).Consequence
        (theory D (.ofList dsP.default)) (theory D (.ofList dsC.default))) ∧
      (b = false ↔ ¬ (context D).Consequence
        (theory D (.ofList dsP.default)) (theory D (.ofList dsC.default))) := by
  obtain ⟨premise, conclusion, result⟩ := owlEntailsJson_direct dsP dsC optsJson reported
  exact ⟨premise, conclusion, polarities result (consequence_iff D _ _)⟩

#print axioms StructuralReading.faithful
#print axioms owlConsistencyJson_structural
#print axioms owlEntailsJson_structural

namespace StructuralReading.Tests

/- The two ontologies here conflict. The examples check both fields
in both directions. They evaluate the unmodified JSON producers. -/
private def a : WfIri := ⟨"urn:a", rfl⟩
private def b : WfIri := ⟨"urn:b", rfl⟩
private def same : Dataset := ⟨[⟨.iri a, AtomicDirect.sameAs, .iri b⟩], []⟩
private def different : Dataset := ⟨[⟨.iri a, AtomicDirect.differentFrom, .iri b⟩], []⟩
private def clash : Dataset := ⟨same.default ++ different.default, []⟩

#guard (owlConsistencyJson same 8).getBool? "consistent" == some true
#guard (owlConsistencyJson clash 8).getBool? "consistent" == some false
#guard (owlEntailsJson same same "").getBool? "entailed" == some true
#guard (owlEntailsJson same different "").getBool? "entailed" == some false

/-- The logical fragment rejects a self-inequality even though a set of
names would retain just one copy. The structural translation preserves
the contradiction for every reference map. -/
theorem self_difference {V : Type} (D : DS.DatatypeMap V) (s : Ind) :
    ¬ (context D).Consistent
      (names.theory (agrees D) (fun a => a = .different s s)) := by
  change ¬ (names.context (agrees D)).Consistent _
  rw [names.consistent_iff (agrees D) faithful]
  rintro ⟨α, J, σ, m⟩
  exact m (.different s s) rfl rfl

/-- Two syntactically distinct names may denote one object. -/
theorem same_consistent {V : Type} (D : DS.DatatypeMap V) (s t : Ind) :
    (context D).Consistent
      (names.theory (agrees D) (fun a => a = .same s t)) := by
  change (names.context (agrees D)).Consistent _
  rw [names.consistent_iff (agrees D) faithful]
  refine ⟨Unit, ⟨fun _ _ => False, fun _ _ _ => False⟩, fun _ => (), ?_⟩
  rintro _ rfl
  exact rfl

/-- Binary disjointness with the same universal class on both sides
fails on every nonempty object domain. -/
theorem disjoint_top {V : Type} (D : DS.DatatypeMap V) :
    ¬ (context D).Consistent
      (names.theory (agrees D) (fun a => a = .disjoint .top .top)) := by
  change ¬ (names.context (agrees D)).Consistent _
  rw [names.consistent_iff (agrees D) faithful]
  rintro ⟨α, J, σ, m⟩
  exact m (.disjoint .top .top) rfl (σ "") ⟨trivial, trivial⟩

/-- The property assertion in the conclusion uses the same names as
the premise in reverse order. -/
theorem inverse_entails {V : Type} (D : DS.DatatypeMap V) (r p : Role) (x y : Ind) :
    (context D).Consequence
      (names.theory (agrees D) (fun a => a = .inverse r p ∨ a = .propertyAssertion r x y))
      (names.theory (agrees D) (fun a => a = .propertyAssertion p y x)) := by
  change (names.context (agrees D)).Consequence _ _
  rw [names.consequence_iff (agrees D) faithful]
  rintro α J σ m _ rfl
  exact (m (.inverse r p) (.inl rfl) (σ x) (σ y)).mp
    (m (.propertyAssertion r x y) (.inr rfl))

#print axioms disjoint_top
#print axioms inverse_entails
#print axioms self_difference
#print axioms same_consistent

end StructuralReading.Tests
end L4Wasm.Ops
