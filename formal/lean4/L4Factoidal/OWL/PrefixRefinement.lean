import L4Factoidal.OWL.PrefixSpec
import L4Factoidal.OWL.FunctionalSyntax
import L4Factoidal.RDF.IriSyntax

/-!
A diagnostic for OWL 2 Functional-Style prefix declarations (§3.7).
The FS reader accepts explicit rebindings with first-match precedence.
This separate check identifies which headers meet the strict declaration
rules or the optional coherent-repetition policy. Both use the necessary
IRI checks in RDF.IriSyntax, which allow some malformed IP literals. The
theorems refer to that explicit predicate, without claiming full RFC 3987
validation or validity of any other part of the ontology.
-/
namespace L4Factoidal.OWL.FS.Prefix
open L4Factoidal.RDF

/-- Strict mode checks §3.7. Tolerant mode is an implementation option
that permits repeated names only if all bindings, including Table 2,
agree on the associated IRI. -/
inductive Mode where
  | strict
  | tolerant
  deriving DecidableEq, Repr

def Accepts (iri : String → Prop) (mode : Mode) (ds : List Declaration) : Prop :=
  match mode with
  | .strict => Valid iri ds
  | .tolerant => (∀ d ∈ ds, Spelling iri d) ∧ Coherent (ds ++ standard)

theorem Accepts.coherent {iri : String → Prop} {m : Mode} {ds : List Declaration}
    (h : Accepts iri m ds) : Coherent (ds ++ standard) := by
  cases m with
  | strict => exact Valid.coherent h
  | tolerant => exact h.2

theorem accepts_tolerant {iri : String → Prop} {ds : List Declaration}
    (h : Valid iri ds) : Accepts iri .tolerant ds := ⟨h.1, h.coherent⟩

/-- Reuse the reader through the opening Ontology parenthesis. The whole
input must tokenize. Subsequent tokens need not form a valid body. -/
def extract (input : String) : Option (List Declaration) := do
  let toks ← lex input
  let (declared, i0) ← parsePrefixes toks (toks.size + 1) 0 []
  let ps : PS := { toks := toks, pfx := declared ++ defaultPrefixes }
  let some ("Ontology", _) := ps.kwAt i0 | none
  return declared

/-- The diagnostic reaches every document accepted by the existing FS reader. -/
theorem extract_of_parseOntology {input : String} {o : Struct.Ontology}
    (h : parseOntology input = some o) : ∃ ds, extract input = some ds := by
  unfold parseOntology at h
  obtain ⟨toks, ht, hp⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨ds, i⟩, hd, body⟩ := Option.bind_eq_some_iff.mp hp
  refine ⟨ds, ?_⟩
  simp only [extract, ht, hd, Option.bind_some, bind] at body ⊢
  split at body <;> simp_all

/-- Apply the selected name policy before checking any particular IRI grammar. -/
def namesAllowed (mode : Mode) (ds : List Declaration) : Bool :=
  match mode with
  | .strict => decide (ds.map Prod.fst).Nodup &&
      ds.all (fun d => !(standard.map Prod.fst).contains d.1)
  | .tolerant => decide ((ds ++ standard).Pairwise (fun a b => a.1 = b.1 → a.2 = b.2))

def check (mode : Mode) (ds : List Declaration) : Bool :=
  ds.all (fun d => decide (Stem d.1.toList) && isAbsoluteIri d.2) && namesAllowed mode ds

/-- `none` indicates failed tokenization or header extraction. A successful
extraction is assessed under the strict declaration policy by default. -/
def diagnose (input : String) (mode : Mode := .strict) : Option Bool :=
  (extract input).map (check mode)

theorem check_iff (mode : Mode) (ds : List Declaration) :
    check mode ds = true ↔ Accepts (fun s => isAbsoluteIri s = true) mode ds := by
  cases mode <;> simp [check, namesAllowed, Accepts, Valid, Spelling,
    Reserved, Coherent, List.all_eq_true]

theorem check_strict_iff (ds : List Declaration) :
    check .strict ds = true ↔ Valid (fun s => isAbsoluteIri s = true) ds :=
  check_iff .strict ds

theorem diagnose_iff (input : String) (mode : Mode) :
    diagnose input mode = some true ↔
      ∃ ds, extract input = some ds ∧ Accepts (fun s => isAbsoluteIri s = true) mode ds := by
  simp [diagnose, Option.map_eq_some_iff, check_iff]

theorem diagnose_strict_iff (input : String) :
    diagnose input = some true ↔
      ∃ ds, extract input = some ds ∧ Valid (fun s => isAbsoluteIri s = true) ds :=
  diagnose_iff input .strict

theorem diagnose_eq {input : String} {ds : List Declaration}
    (h : extract input = some ds) (mode : Mode) :
    diagnose input mode = some true ↔ Accepts (fun s => isAbsoluteIri s = true) mode ds := by
  simp [diagnose, h, check_iff]

theorem diagnose_strict_eq {input : String} {ds : List Declaration}
    (h : extract input = some ds) :
    diagnose input = some true ↔ Valid (fun s => isAbsoluteIri s = true) ds :=
  diagnose_eq h .strict

private theorem lookup_coherent {ds : List Declaration} (ok : Coherent ds) (p ns : String) :
    lookupPfx ds p = some ns ↔ (p, ns) ∈ ds := by
  induction ds with
  | nil => simp [lookupPfx]
  | cons head tail ih =>
    rcases head with ⟨n, y⟩
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp ok
    by_cases eq : n = p
    · subst n
      simp only [lookupPfx, List.find?_cons, BEq.rfl, Option.map_some, Option.some.injEq,
        List.mem_cons, Prod.mk.injEq, true_and]
      constructor
      · intro e; exact .inl e.symm
      · rintro (e|mem)
        · exact e.symm
        · exact first _ mem rfl
    · have hd : (p, ns) ≠ (n, y) := fun h => eq (Prod.mk.inj h).1.symm
      simp only [List.mem_cons, hd, false_or]
      simpa [lookupPfx, List.find?_cons, eq] using ih rest

/-- On either policy, first-match lookup implements the entire binding
relation, including the four implicit prefixes. -/
theorem lookup_iff {iri : String → Prop} {m : Mode} {ds : List Declaration}
    (ok : Accepts iri m ds) (p ns : String) :
    lookupPfx (ds ++ defaultPrefixes) p = some ns ↔ Binds ds p ns := by
  rw [Binds, ← List.mem_append]
  exact lookup_coherent ok.coherent p ns

#print axioms accepts_tolerant
#print axioms check_strict_iff
#print axioms diagnose_strict_iff
#print axioms extract_of_parseOntology
#print axioms check_iff
#print axioms diagnose_iff
#print axioms lookup_iff

end L4Factoidal.OWL.FS.Prefix
