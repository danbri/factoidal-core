/-
RDF 1.2 Semantics §§7–9. The mandatory datatype map.
Match certificates in this fragment can be checked by interpolation.
The choice of search order and the bindability filter affect which
certificates the search finds.
-/
import L4Factoidal.RDF.EditionStrings
import L4Factoidal.RDF.Spec12Refinement

namespace L4Factoidal.RDF.Spec12
open Witness

def mandatory : List WfIri := [xsdString, rdfLangString, rdfDirLangString]

theorem mandatory_known : ∀ d ∈ mandatory, strings.recognises d := by
  simp [mandatory, strings]

private theorem rejects (i : DModel strings) (l : WfLiteral)
    (bad : literalIllFormed mandatory l.val = true) : i.IL l = none := by
  have known := mandatory_known _ (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp bad).1)
  rw [i.denotes l known]
  rcases known with dt | dt | dt
  · have ill : literalIllFormed [xsdString] l.val = true := by
      rw [literalIllFormed, dt] at bad ⊢
      exact bad
    simp [strings, lexical, dt, (string_bad_iff dt).mp ill]
  · rw [literalIllFormed, dt] at bad
    contradiction
  · rw [literalIllFormed, dt] at bad
    contradiction

theorem illFormed_unsat {g : Graph} (bad : hasIllFormedLiteral mandatory g = true)
    (i : DModel strings) : ¬ Satisfies i.toModel (.ofList g) := by
  obtain ⟨t, ht, ill⟩ := hasIllFormedLiteral_iff.mp bad
  rintro ⟨a, sat⟩
  obtain ⟨v, hv, _⟩ := sat t ht
  rw [ill_missing a (rejects i) t.o ill] at hv
  contradiction

private theorem nonnumeric (d : WfIri) (mem : mandatory.contains d = true) :
    isNumericDatatype d = false := by
  rcases mandatory_known d (List.contains_iff_mem.mp mem) with rfl | rfl | rfl <;> rfl

/-- The three recognised lexical mappings are injective on canonical
terms in their respective lexical spaces and have disjoint ranges. No
other datatype activates a value comparison on this map. -/
theorem mandatory_eq {l k : WfLiteral} (hit : dtValueLeq mandatory l.val k.val = true) :
    l = k := by
  have f64 : mandatory.contains xsdDouble = false := rfl
  have f32 : mandatory.contains xsdFloat = false := rfl
  have json : mandatory.contains rdfJSON = false := rfl
  have boolean : mandatory.contains xsdBoolean = false := rfl
  simp only [dtValueLeq, f64, f32, json, Bool.and_false, Bool.false_eq_true, if_false,
    literalValueEq, booleanValueEq, boolean, Bool.false_and, Bool.or_false] at hit
  rcases Bool.or_eq_true_iff.mp hit with eq | num
  · exact Term.literal.inj (Term.eq_of_eqb (a := .literal l) (b := .literal k) eq)
  · obtain ⟨⟨⟨⟨hd, _⟩, hm⟩, _⟩, _⟩ := by
      simp only [Bool.and_eq_true] at num
      exact num
    rw [nonnumeric _ hm] at hd
    contradiction

private theorem term_eq (a b : Term) (hit : termMatch (dtValueLeq mandatory) a b = true) :
    a = b := by
  induction a generalizing b with
  | iri | bnode => cases b <;> simp_all [termMatch, Subtype.ext_iff]
  | literal l =>
    cases b <;> try contradiction
    exact congrArg Term.literal (mandatory_eq hit)
  | tripleTerm s p o ih =>
    cases b <;> try contradiction
    simp only [termMatch, Bool.and_eq_true, beq_iff_eq] at hit
    rw [hit.1.1, hit.1.2, ih _ hit.2]

/-- The actual final certificate, including repeated variables and
blank nodes inside triple terms, supplies a graph instance. -/
theorem match_entails {g h : Graph} {allow : Term → Bool}
    (hit : entailsWith (dtValueLeq mandatory) allow g h = true) :
    Entails (.ofList g) (.ofList h) := by
  apply interpolation.mpr
  apply (spec_iff_simpleEntails g h).mpr
  unfold entailsWith at hit
  split at hit
  case _ m _ =>
    refine ⟨m.toFun, fun t ht => ?_⟩
    have ok := List.all_eq_true.mp hit t ht
    cases he : t.instance? m.toFun with
    | none => rw [he] at ok; contradiction
    | some t' =>
      rw [he] at ok
      obtain ⟨u, hu, hm⟩ := List.any_eq_true.mp ok
      simp only [tripleMatch, Bool.and_eq_true, beq_iff_eq] at hm
      have eq : u = t' := by
        obtain ⟨⟨hs, hp⟩, ho⟩ := hm
        have e := term_eq _ _ ho
        cases u; cases t'
        simp_all only
      exact ⟨t', rfl, eq ▸ hu⟩
  · contradiction

#print axioms illFormed_unsat
#print axioms match_entails

end L4Factoidal.RDF.Spec12
