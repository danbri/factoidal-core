/-
L4Factoidal.SPARQL.ExprRefinement — port of `SPARQL11.Expression.Refinement`.

The F* module does one thing per operator: it writes an INDEPENDENT
transcription of the W3C table, then proves the engine's arm equal to
it. `L4Factoidal.SPARQL.ExprTheorems` states row facts about the engine
directly; it does not carry a second transcription, so it does not do
this module's job. The two are complementary and both are kept.

Scope, same as the F* source:
  * §17.2.2 — `ebvSpec`, a transcription of the effective-boolean-value
    operand-mapping table, and its agreement with the engine's `ebv`
    and with the `ebvOrFalse` fold that FILTER uses;
  * §17.3 — `specAnd`/`specOr`/`specNot`, the error-tolerant and
    error-preserving truth tables, their agreement with the engine's
    `boolAnd`/`boolOr`/`boolNot`, and UNCONDITIONAL statements of what
    the `.and`/`.or`/`.not` arms of `Expr.evalIn` compute;
  * §17.4.1.7 — `eqSpecNum` and `eqSpecPlainString` for the same-kind
    integer and plain-string classes, their agreement with
    `valueCompare`, and the two documented type-error / definite-false
    rows for literals.

F* issue #365 recorded two divergences here (a language-tagged literal
read as truthy, and the connectives folding an error to a definite
Boolean) and then aligned the engine. The Lean port was made from the
aligned engine, so every agreement below holds with no carve-out; the
`ebvSpec_langString` and `eval_and_true_error_agrees` theorems pin the
two former divergence witnesses so a later edit cannot reopen them.

No `sorry`, no user `axiom`, no `native_decide`.
-/
import L4Factoidal.SPARQL.Expr
import L4Factoidal.SPARQL.ExprTheorems
import L4Factoidal.Fn.ComparisonTheorems

namespace L4Factoidal.SPARQL.ExprRefinement

open L4Factoidal.RDF
open L4Factoidal.SPARQL

/-! ## §17.2.2 — an independent transcription of the EBV table

Written from the specification text, over the vocabulary constants,
without reading the engine's `ebv` match arms. Numeric and Boolean rows share
XSD lexical-value adapters; independence here covers the operand table, not a
second implementation of XSD parsing. `none` is the table's
"type error" row. The String row is the un-language-tagged case only,
so `rdf:langString` and `rdf:dirLangString` fall to "any other
argument". -/
def ebvSpec : EvalResult → Option Bool
  | .bool b => some b
  | .num n  => some (n ≠ 0)
  | .dec s  => numericLexicalEbv xsdDecimal s
  | .dbl s  => numericLexicalEbv xsdDouble s
  | .term (.literal l) =>
      if l.val.datatype == xsdBoolean then
        -- SPARQL 1.2 §17.2: valid boolean lexical forms only
        -- (XSD 1.1 §3.3.2). SPARQL 1.1 additionally sent an
        -- ill-formed boolean to `false`; 1.2 removed that row, so it
        -- falls to "any other argument" — a type error.
        XSD.parseBooleanLex l.val.lexicalForm
      else if l.val.datatype == xsdString then
        some (l.val.lexicalForm.length > 0)
      else if isNumericDatatype l.val.datatype then
        numericLexicalEbv l.val.datatype l.val.lexicalForm
      else none
  | .term (.iri _) => none
  | .term (.bnode _) => none
  | .term (.tripleTerm _ _ _) => none
  | .error => none

/-- AGREEMENT: the engine computes the transcribed table, for every
argument, with no fragment excluded. -/
theorem ebvSpec_agrees (v : EvalResult) : ebvSpec v = ebv v := by
  cases v with
  | term t => cases t <;> rfl
  | _ => rfl

/-- SPARQL 1.1 §17.2.2 takes false for an invalid Boolean or numeric
literal. The two editions agree on every other argument class. This
specification shares lexical parsing with the default table above. -/
def ebvSpecFor : EbvVersion → EvalResult → Option Bool
  | .v12, v => ebvSpec v
  | .v11, .dec s => some ((numericLexicalEbv xsdDecimal s).getD false)
  | .v11, .dbl s => some ((numericLexicalEbv xsdDouble s).getD false)
  | .v11, .term (.literal l) =>
    if l.val.datatype == xsdBoolean then
      some ((XSD.parseBooleanLex l.val.lexicalForm).getD false)
    else if l.val.datatype == xsdString then
      some (l.val.lexicalForm.length > 0)
    else if isNumericDatatype l.val.datatype then
      some ((numericLexicalEbv l.val.datatype l.val.lexicalForm).getD false)
    else none
  | .v11, v => ebvSpec v

theorem ebvSpecFor_agrees (version : EbvVersion) (v : EvalResult) :
    ebvSpecFor version v = ebvFor version v := by
  cases version with
  | v12 => exact ebvSpec_agrees v
  | v11 =>
    cases v with
    | dec s => simp only [ebvSpecFor, ebvFor, ebv]; cases numericLexicalEbv xsdDecimal s <;> rfl
    | dbl s => simp only [ebvSpecFor, ebvFor, ebv]; cases numericLexicalEbv xsdDouble s <;> rfl
    | term t =>
      cases t with
      | literal l =>
        simp only [ebvSpecFor, ebvFor, ebv]
        split
        · rename_i h
          cases XSD.parseBooleanLex l.val.lexicalForm <;> simp [h]
        · rename_i h
          split
          · rfl
          · split
            · rename_i hn
              cases numericLexicalEbv l.val.datatype l.val.lexicalForm <;> simp [hn]
            · rename_i hn
              simp [h, hn]
      | _ => rfl
    | _ => rfl

#print axioms ebvSpecFor_agrees

/-- AGREEMENT, determinate rows: where the table gives a Boolean, the
FILTER fold gives that Boolean. -/
theorem ebvOrFalse_of_spec_some {v : EvalResult} {b : Bool}
    (h : ebvSpec v = some b) : ebvOrFalse v = b := by
  simp [ebvOrFalse, ← ebvSpec_agrees, h]

/-- AGREEMENT, type-error rows: every type-error class the table names
folds to `false` at a FILTER, so the "drops the row" behaviour is
uniform across those classes with no exception to name. -/
theorem ebvOrFalse_of_spec_none {v : EvalResult}
    (h : ebvSpec v = none) : ebvOrFalse v = false := by
  simp [ebvOrFalse, ← ebvSpec_agrees, h]

/-- The first of the two F* issue #365 divergence witnesses, pinned. A
non-empty language-tagged literal is a type error under the table, the
engine agrees, and the FILTER fold reports `false`. -/
theorem ebvSpec_langString (lex tag : String) :
    ebvSpec (.term (.literal (Literal.langString lex tag))) = none ∧
    ebv (.term (.literal (Literal.langString lex tag))) = none ∧
    ebvOrFalse (.term (.literal (Literal.langString lex tag))) = false := by
  simp [ebvSpec_agrees, ebv_langString, ebvOrFalse]

/-- A plain `xsd:string` literal does have an effective Boolean value:
the String row of the table is reached only without a tag. -/
theorem ebvSpec_string (lex : String) :
    ebvSpec (.term (.literal (Literal.string lex))) = some (decide (lex.length > 0)) := rfl

/-! ## §17.3 — an independent transcription of the connective tables

logical-and: a determinate `false` on either side dominates; two
determinate `true`s give `true`; every remaining row is an error.
logical-or is the dual with `true` dominating. fn:not carries an error
argument through to an error result. -/

def specAnd : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def specOr : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

def specNot : Option Bool → Option Bool
  | some b => some (!b)
  | none => none

theorem specAnd_agrees (a b : Option Bool) : specAnd a b = boolAnd a b := by
  cases a <;> cases b <;> rfl

theorem specOr_agrees (a b : Option Bool) : specOr a b = boolOr a b := by
  cases a <;> cases b <;> rfl

theorem specNot_agrees (a : Option Bool) : specNot a = boolNot a := by
  cases a <;> rfl

/-! ### What the evaluator arms compute

These are unconditional: no hypothesis about the operands, so no row of
the table can be lost by a hypothesis that never holds. -/

theorem eval_and_matches_spec (env : EvalEnv) (mu : Binding) (e1 e2 : Expr) :
    Expr.evalIn env mu (.and e1 e2) =
      (match specAnd (ebvSpecFor env.ebvVersion (Expr.evalIn env mu e1))
                     (ebvSpecFor env.ebvVersion (Expr.evalIn env mu e2)) with
       | some b => .bool b
       | none => .error) := by
  simp only [Expr.evalIn, ebvSpecFor_agrees, specAnd_agrees]
  rfl

theorem eval_or_matches_spec (env : EvalEnv) (mu : Binding) (e1 e2 : Expr) :
    Expr.evalIn env mu (.or e1 e2) =
      (match specOr (ebvSpecFor env.ebvVersion (Expr.evalIn env mu e1))
                    (ebvSpecFor env.ebvVersion (Expr.evalIn env mu e2)) with
       | some b => .bool b
       | none => .error) := by
  simp only [Expr.evalIn, ebvSpecFor_agrees, specOr_agrees]
  rfl

theorem eval_not_matches_spec (env : EvalEnv) (mu : Binding) (e1 : Expr) :
    Expr.evalIn env mu (.not e1) =
      (match specNot (ebvSpecFor env.ebvVersion (Expr.evalIn env mu e1)) with
       | some b => .bool b
       | none => .error) := by
  simp only [Expr.evalIn, ebvSpecFor_agrees, specNot_agrees]
  rfl

/-- The second F* issue #365 divergence witness, pinned: `true AND
error` is an error, and the engine signals it rather than folding it to
a definite Boolean. The second operand is a bare IRI, a type-error EBV
class. -/
theorem eval_and_true_error_agrees (env : EvalEnv) (mu : Binding) (i : WfIri) :
    ebvSpecFor env.ebvVersion (Expr.evalIn env mu (.iri i)) = none ∧
    specAnd (some true) (ebvSpecFor env.ebvVersion (Expr.evalIn env mu (.iri i))) = none ∧
    Expr.evalIn env mu (.and (.boolLit true) (.iri i)) = .error := by
  simp only [Expr.evalIn]
  cases env.ebvVersion <;> exact ⟨rfl, rfl, rfl⟩

/-- `false OR error` is an error, by the same reading of the table. -/
theorem eval_or_false_error_agrees (env : EvalEnv) (mu : Binding) (i : WfIri) :
    ebvSpecFor env.ebvVersion (Expr.evalIn env mu (.iri i)) = none ∧
    specOr (some false) (ebvSpecFor env.ebvVersion (Expr.evalIn env mu (.iri i))) = none ∧
    Expr.evalIn env mu (.or (.boolLit false) (.iri i)) = .error := by
  simp only [Expr.evalIn]
  cases env.ebvVersion <;> exact ⟨rfl, rfl, rfl⟩

/-- `fn:not` of an error is an error, not `true`. -/
theorem eval_not_error_agrees (env : EvalEnv) (mu : Binding) (i : WfIri) :
    ebvSpecFor env.ebvVersion (Expr.evalIn env mu (.iri i)) = none ∧
    specNot (ebvSpecFor env.ebvVersion (Expr.evalIn env mu (.iri i))) = none ∧
    Expr.evalIn env mu (.not (.iri i)) = .error := by
  simp only [Expr.evalIn]
  cases env.ebvVersion <;> exact ⟨rfl, rfl, rfl⟩

/-! ## §17.4.1.7 — the value-comparison path

Two same-kind classes get an independent spec here: `op:numeric-equal`
on two `xsd:integer`-denoting operands, and `op:equal` on two plain
(un-language-tagged) `xsd:string` literals. General cross-lexical value
equality over decimals and doubles needs a spec for the scaled-value
parse and is not stated here; the two reflexivity theorems below need
no such spec, because the parse is a total function of the lexical form
and is applied to the same string twice. -/

/-- `op:numeric-equal` on two integer-denoting operands: mathematical
integer equality. -/
def eqSpecNum (a b : Int) : Bool := a == b

/-- `op:equal` on two plain `xsd:string` literals: the same codepoint
sequence. -/
def eqSpecPlainString (l1 l2 : WfLiteral) : Bool :=
  l1.val.lexicalForm == l2.val.lexicalForm

/-! ### Groundwork: the three-way comparison is zero exactly on equals -/

theorem intCompare_eq_zero_iff (a b : Int) : intCompare a b = 0 ↔ a = b := by
  unfold intCompare
  constructor
  · intro h
    split at h
    · omega
    · next hne => split at h <;> omega
  · intro h; subst h; simp

theorem listCharCompare_eq_zero_iff (cs ds : List Char) :
    listCharCompare cs ds = 0 ↔ cs = ds := by
  induction cs generalizing ds with
  | nil => cases ds <;> simp [listCharCompare]
  | cons a as ih =>
      cases ds with
      | nil => simp [listCharCompare]
      | cons b bs =>
          simp only [listCharCompare]
          by_cases hc : intCompare (a.toNat : Int) (b.toNat : Int) = 0
          · have hn : a.toNat = b.toNat :=
              Int.ofNat.inj ((intCompare_eq_zero_iff (a.toNat : Int) (b.toNat : Int)).mp hc)
            have hab : a = b := Char.ext (UInt32.toNat.inj hn)
            subst hab
            simp [ih]
          · simp only [hc, beq_iff_eq]
            constructor
            · intro h; exact absurd h hc
            · intro h
              cases h
              exact absurd (((intCompare_eq_zero_iff _ _).mpr rfl)) hc

/-- The Boolean form the operator mapping actually uses. -/
theorem intCompare_beq_zero (a b : Int) : (intCompare a b == 0) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact intCompare_eq_zero_iff a b

theorem strCompare_eq_zero_iff (a b : String) : strCompare a b = 0 ↔ a = b := by
  unfold strCompare
  rw [listCharCompare_eq_zero_iff]
  constructor
  · intro h
    have : String.ofList a.toList = String.ofList b.toList := by rw [h]
    rwa [String.ofList_toList, String.ofList_toList] at this
  · intro h; rw [h]

theorem strCompare_beq_zero (a b : String) : (strCompare a b == 0) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact strCompare_eq_zero_iff a b

/-! ### Literals that are not of a type derived from `xsd:integer`

`valueCompare` reads a literal of a type derived from `xsd:integer` as
its value (`numericView`). The agreement theorems below are about
literals of other datatypes; these lemmas discharge that side condition. -/

theorem integerDerivedValue?_none_of_iri (l : WfLiteral)
    (h : integerDerivedBuiltinOfIri? l.val.datatype.val = none) :
    integerDerivedValue? l = none := by
  simp [integerDerivedValue?, h]

theorem integerDerivedValue?_of_xsdString (l : WfLiteral)
    (h : l.val.datatype = xsdString) : integerDerivedValue? l = none :=
  integerDerivedValue?_none_of_iri l (by rw [h]; rfl)

/-- A literal with a language tag has datatype `rdf:langString` or
`rdf:dirLangString` (`literalWf`), and neither is derived from
`xsd:integer`. -/
theorem integerDerivedBuiltinOfIri?_of_langTag (l : WfLiteral)
    (h : l.val.langTag ≠ none) :
    integerDerivedBuiltinOfIri? l.val.datatype.val = none := by
  rcases l with ⟨l, wf⟩
  simp only at h ⊢
  cases ht : l.langTag with
  | none => exact absurd ht h
  | some _ =>
      cases hd : l.direction with
      | none =>
          have : l.datatype.val = rdfLangString.val := by
            simp [literalWf, ht, hd] at wf; exact wf.1
          rw [this]; rfl
      | some _ =>
          have : l.datatype.val = rdfDirLangString.val := by
            simp [literalWf, ht, hd] at wf; exact wf.1
          rw [this]; rfl

/-- A literal of datatype `rdf:langString` or `rdf:dirLangString` has no
value for the operators: `literalOperandView` keeps the term. -/
theorem literalOperandView_of_langDatatype (l : WfLiteral)
    (h : l.val.datatype = rdfLangString ∨ l.val.datatype = rdfDirLangString) :
    literalOperandView l = .term (.literal l) := by
  rcases h with e | e <;>
    exact literalOperandView_of_datatype l (by rw [e]; rfl) (by rw [e]; decide)
      (by rw [e]; decide) (by rw [e]; decide) (by rw [e]; decide) (by rw [e]; decide)

/-- A literal with a language tag has datatype `rdf:langString` or
`rdf:dirLangString` (`literalWf`). -/
theorem langDatatype_of_langTag (l : WfLiteral) (h : l.val.langTag ≠ none) :
    l.val.datatype = rdfLangString ∨ l.val.datatype = rdfDirLangString := by
  rcases l with ⟨l, wf⟩
  simp only at h ⊢
  cases ht : l.langTag with
  | none => exact absurd ht h
  | some _ =>
      cases hd : l.direction with
      | none =>
          have : l.datatype.val = rdfLangString.val := by
            simp [literalWf, ht, hd] at wf; exact wf.1
          exact Or.inl (Subtype.ext this)
      | some _ =>
          have : l.datatype.val = rdfDirLangString.val := by
            simp [literalWf, ht, hd] at wf; exact wf.1
          exact Or.inr (Subtype.ext this)

/-- An `xsd:string` literal has no value for the operators. -/
theorem literalOperandView_of_xsdString (l : WfLiteral) (h : l.val.datatype = xsdString) :
    literalOperandView l = .term (.literal l) :=
  literalOperandView_of_datatype l (by rw [h]; rfl) (by rw [h]; decide)
    (by rw [h]; decide) (by rw [h]; decide) (by rw [h]; decide) (by rw [h]; decide)

/-! ### Agreement -/

theorem eq_num_matches_spec (a b : Int) :
    valueCompare (.num a) (.num b) .eq = some (eqSpecNum a b) ∧
    valueCompare (.num a) (.num b) .ne = some (!eqSpecNum a b) := by
  have hc : (compare a b == Ordering.eq) = (a == b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Int.compare_eq_eq]
  constructor <;>
    simp [valueCompare, EvalResult.isNumericOperand, numericEquality, numericValueCompare, EvalResult.numericValue?,
      Fn.Comparison.numericCompare, XSD.Dec.cmp, XSD.Dec.ofInt, Fn.Comparison.Op.apply,
      eqSpecNum, bne, hc]

theorem lexicalValueDatatype_string : lexicalValueDatatype xsdString = true := by
  simp [lexicalValueDatatype]

/-- Two literals of `xsd:string`, `rdf:langString` or `rdf:dirLangString`
    compare by their lexical forms. -/
theorem sameDatatypeLiteralEq_lexical (l1 l2 : Literal) (op : CompOp)
    (h : lexicalValueDatatype l1.datatype = true) :
    sameDatatypeLiteralEq l1 l2 op = some (applyCompOp (strCompare l1.lexicalForm l2.lexicalForm) op) := by
  simp [sameDatatypeLiteralEq, h]

theorem eq_plain_string_matches_spec (l1 l2 : WfLiteral)
    (h1 : l1.val.datatype = xsdString) (h2 : l2.val.datatype = xsdString)
    (t1 : l1.val.langTag = none) (t2 : l2.val.langTag = none) :
    valueCompare (.term (.literal l1)) (.term (.literal l2)) .eq
        = some (eqSpecPlainString l1 l2) ∧
    valueCompare (.term (.literal l1)) (.term (.literal l2)) .ne
        = some (!eqSpecPlainString l1 l2) := by
  have d1 := noDirection_of_noTag l1 t1
  have d2 := noDirection_of_noTag l2 t2
  have n1 : Fn.Comparison.numericDatatype l1.val.datatype = false := by
    rw [h1]; exact Fn.Comparison.numericDatatype_string
  have n2 : Fn.Comparison.numericDatatype l2.val.datatype = false := by
    rw [h2]; exact Fn.Comparison.numericDatatype_string
  simp only [valueCompare, EvalResult.isNumericOperand, n1, n2,
    Bool.false_or, Bool.false_eq_true, if_false]
  have hl : lexicalValueDatatype l1.val.datatype = true := by rw [h1]; exact lexicalValueDatatype_string
  constructor <;>
    simp [EvalResult.promoteLiteral, literalPromote, h1, h2, t1, t2, d1, d2, sameDatatypeLiteralEq_lexical _ _ _ hl,
          langTagOptionEq, xsdString, xsdInteger, xsdDecimal, xsdDouble, xsdFloat, xsdBoolean,
          applyCompOp, eqSpecPlainString,
          strCompare_beq_zero, bne]

/-- Valid decimal values are reflexive under the shared F&O comparison. -/
theorem eq_dec_reflexive (s : String) (h : (XSD.parseDecimalLex s).isSome) :
    valueCompare (.dec s) (.dec s) .eq = some true := by
  cases hp : XSD.parseDecimalLex s with
  | none => rw [hp] at h; exact absurd h (by simp)
  | some v =>
      simp [valueCompare, EvalResult.isNumericOperand, numericEquality, numericValueCompare,
        EvalResult.numericValue?, hp, Fn.Comparison.numericCompare_dec_refl]

/-- Double reflexivity requires a valid parsed value other than NaN.
    Infinity and either signed zero satisfy this premise. -/
theorem eq_dbl_reflexive (s : String) (f : XSD.Fval)
    (h : XSD.lexicalFor .xsd10 .double s = some (.dbl f))
    (hn : f.cls ≠ .nan) :
    valueCompare (.dbl s) (.dbl s) .eq = some true := by
  simp [valueCompare, EvalResult.isNumericOperand, numericEquality, numericValueCompare,
    EvalResult.numericValue?, h, Fn.Comparison.numericCompare_dbl_refl f hn]

/-- Different datatypes remain a type error in the unpromoted literal
fallback when neither datatype is `rdf:langString` or `xsd:dateTime`
(`distinctLiteralsEq` gives `false` only for those).
Numeric literals are deliberately excluded: integer and decimal values can
compare equal despite having different datatype IRIs. Until 2026-10-23 this
theorem needed no `k1`/`k2`: every pair of different datatypes was a type
error, also `rdf:langString` against `xsd:string` and `xsd:dateTime` against
`xsd:date`, which the W3C open-world tests expect to be `false`. -/
theorem eq_literal_different_datatype_typeerror (l1 l2 : WfLiteral)
    (p1 : literalPromote l1 = .term (.literal l1))
    (p2 : literalPromote l2 = .term (.literal l2))
    (n1 : Fn.Comparison.numericDatatype l1.val.datatype = false)
    (n2 : Fn.Comparison.numericDatatype l2.val.datatype = false)
    (h : l1.val.datatype ≠ l2.val.datatype)
    (k1 : l1.val.datatype ≠ rdfLangString) (k2 : l2.val.datatype ≠ rdfLangString)
    (k3 : l1.val.datatype ≠ xsdDateTime) (k4 : l2.val.datatype ≠ xsdDateTime) :
    valueCompare (.term (.literal l1)) (.term (.literal l2)) .eq = none := by
  have hne : (l1.val.datatype == l2.val.datatype) = false := beq_eq_false_iff_ne.mpr h
  have hv : l1.val.datatype.val ≠ l2.val.datatype.val := fun e => h (Subtype.ext e)
  have k1' : l1.val.datatype.val ≠ rdfLangString.val := fun e => k1 (Subtype.ext e)
  have k2' : l2.val.datatype.val ≠ rdfLangString.val := fun e => k2 (Subtype.ext e)
  have k3' : l1.val.datatype.val ≠ xsdDateTime.val := fun e => k3 (Subtype.ext e)
  have k4' : l2.val.datatype.val ≠ xsdDateTime.val := fun e => k4 (Subtype.ext e)
  have k1b : (l1.val.datatype.val == rdfLangString.val) = false := beq_eq_false_iff_ne.mpr k1'
  have k2b : (l2.val.datatype.val == rdfLangString.val) = false := beq_eq_false_iff_ne.mpr k2'
  simp [valueCompare, EvalResult.isNumericOperand, n1, n2, EvalResult.promoteLiteral, p1, p2, hne, hv,
    termEqualFallback, EvalResult.toTerm?, rdfTermEqualFallback, Literal.sameTerm,
    distinctLiteralsEq, dateTimeDatePair, k1b, k2b, k3', k4']

/-- Promotion turns a literal into a value or keeps the literal; it never
gives an IRI. -/
theorem literalPromote_ne_iri (l : WfLiteral) (j : WfIri) :
    literalPromote l ≠ .term (.iri j) := by
  intro h
  simp only [literalPromote] at h
  repeat' split at h
  all_goals simp_all

/-- §17.4.1.7: an IRI and a literal are not the same RDF term and are not
both literals, so RDFterm-equal is false: `=` is `false` and `!=` is `true`,
for every literal (also an ill-formed one, or one of an unknown datatype). -/
theorem eq_iri_literal_false (i : WfIri) (l : WfLiteral) :
    valueCompare (.term (.iri i)) (.term (.literal l)) .eq = some false ∧
    valueCompare (.term (.iri i)) (.term (.literal l)) .ne = some true := by
  constructor <;>
  · unfold valueCompare
    cases hn : Fn.Comparison.numericDatatype l.val.datatype
    · simp only [EvalResult.isNumericOperand, hn, Bool.or_false, Bool.false_eq_true, if_false,
        EvalResult.promoteLiteral]
      split <;> simp_all [termEqualFallback, EvalResult.toTerm?, rdfTermEqualFallback,
        literalPromote_ne_iri]
    · simp [EvalResult.isNumericOperand, hn, numericEquality, numericValueCompare,
        EvalResult.numericValue?, termEqualFallback, EvalResult.toTerm?, rdfTermEqualFallback]

/-- §17.4.1.7: a blank node and an IRI are not the same RDF term. -/
theorem eq_bnode_iri_false (b : BNodeId) (i : WfIri) :
    valueCompare (.term (.bnode b)) (.term (.iri i)) .eq = some false ∧
    valueCompare (.term (.bnode b)) (.term (.iri i)) .ne = some true := by
  constructor <;> simp [valueCompare, EvalResult.isNumericOperand, EvalResult.promoteLiteral,
    termEqualFallback, EvalResult.toTerm?, rdfTermEqualFallback]

/-- Unequal language tags after case normalization make unpromoted literals
unequal. A difference only in letter case does not satisfy this premise. -/
theorem eq_literal_same_datatype_diff_lang (l1 l2 : WfLiteral)
    (p1 : literalPromote l1 = .term (.literal l1))
    (p2 : literalPromote l2 = .term (.literal l2))
    (n2 : Fn.Comparison.numericDatatype l2.val.datatype = false)
    (hd : l1.val.datatype = l2.val.datatype)
    (ht : langTagOptionEq l1.val.langTag l2.val.langTag = false) :
    valueCompare (.term (.literal l1)) (.term (.literal l2)) .eq = some false ∧
    valueCompare (.term (.literal l1)) (.term (.literal l2)) .ne = some true := by
  constructor <;> simp [valueCompare, EvalResult.isNumericOperand, n2,
    EvalResult.promoteLiteral, p1, p2, hd, ht]

/-- The expression-level corollary: the `.compare .eq` arm over two
integer-denoting sub-expressions computes the transcribed spec. -/
theorem eval_eq_num_matches_spec (env : EvalEnv) (mu : Binding)
    (e1 e2 : Expr) (a b : Int)
    (h1 : Expr.evalIn env mu e1 = .num a)
    (h2 : Expr.evalIn env mu e2 = .num b) :
    Expr.evalIn env mu (.compare .eq e1 e2) = .bool (eqSpecNum a b) := by
  simp only [Expr.evalIn, h1, h2, (eq_num_matches_spec a b).1]

/-! ## Build-time checks -/

#guard ebvSpec (.num 0) == some false
#guard ebvSpec (.num 7) == some true
#guard ebvSpec (.term (.literal (Literal.langString "yes" "en"))) == none
#guard specAnd (some true) none == none
#guard specAnd (some false) none == some false
#guard specOr (some false) none == none
#guard specNot none == none
#guard eqSpecNum 3 3 == true
#guard eqSpecPlainString (Literal.string "a") (Literal.string "a") == true

/-! ## Axiom audit -/

#print axioms ebvSpec_agrees
#print axioms ebvOrFalse_of_spec_none
#print axioms eval_and_matches_spec
#print axioms eval_and_true_error_agrees
#print axioms strCompare_beq_zero
#print axioms eq_num_matches_spec
#print axioms eq_plain_string_matches_spec
#print axioms eq_literal_same_datatype_diff_lang
#print axioms eq_literal_different_datatype_typeerror
#print axioms eq_iri_literal_false
#print axioms eq_bnode_iri_false
#print axioms eval_eq_num_matches_spec

end L4Factoidal.SPARQL.ExprRefinement
