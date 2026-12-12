/-
L4Factoidal.RDF.EntailmentRdfsDatatypeClash — D-inconsistency
detection under RDFS D-entailment.

Port of `formal/fstar/RDF.Entailment.RDFS.DatatypeClash.fst` (280
lines).

Baseline: RDF 1.1 Semantics §7 (datatyped interpretations) and §9. A
datatype map fixes, for each recognised datatype IRI, a value space and
a lexical-to-value mapping. A graph is D-INCONSISTENT when it forces a
term into two incompatible positions in that scheme. Two shapes are
decidable here.

## (a) Ill-formed literal under a recognised datatype

§7: "if E is not in the lexical space of a recognized datatype … every
triple containing lit is false". Gated on the RECOGNISED list the
caller supplies — an unrecognised datatype's lexical form is not
checked, per the rdf-mt suite's own framing: a test passes when the
implementation is "configured to recognize all the datatypes in the
list of recognized datatypes".

## (b) Range / type clash

RDF 1.1 Semantics §§7–9 require the object of a property with a
recognised datatype range to denote a value in that datatype. Different
datatype IRIs need not have disjoint value spaces. §7 explicitly gives
integer 25 and decimal 25.0 as the same value. We use only disjoint
families of known value spaces here. Both sides must be recognised,
counting the two mandatory RDF datatypes on the literal side.

This is a sufficient test for inconsistency. For example, this range
test deliberately leaves the decimal 25.5 versus integer case undecided.
The full executable regime has a separate numeric membership test.
-/
import L4Factoidal.RDF.EntailmentRdfsSpec
import L4Factoidal.RDF.Datatypes
import L4Factoidal.RDF.Entailment

namespace L4Factoidal.RDF

open L4Factoidal.RDFS (rdfsRange)

/-! ## (a) Ill-formed literal under a recognised datatype

`literalIllFormed` is reused verbatim from `RDF.Datatypes`, not
re-derived: it already carries the whitespace-strict numeric lexical
grammar the XSD whitespace-facet tests probe.

The occurrence set is the CANONICAL collector `termIllTypedMention`
(`RDF/Entailment.lean`): mentioned literals, triple-term interiors
included. Before 2026-08-25 this module scanned top-level objects only
through a catch-all `_` arm, the OPPOSITE polarity from
`hasIllFormedLiteral` in the same tree, and nothing decided between
them — the issue-602 defect class. The interior polarity is RDF 1.2
Semantics WD (7 April 2026) §5 + §7.1 plus the rdf12 `malformed-literal`
test; the F\* source (`RDF.Entailment.RDFS.DatatypeClash.fst`) still
scans top level only, tracked in
https://github.com/danbri/factoidal/issues/604. -/

def hasIllFormedRecognizedLiteral (g : Graph) (recognized : List WfIri) : Bool :=
  g.any (fun t => termIllTypedMention recognized t.o)

/-! ## (b) Range / datatype clash -/

/-- Coarse disjoint parts of the value universe for a fragment of the
RDF 1.1 datatype map. XSD 1.1 Datatypes §§3.3.1–3, 3.4.13, 3.4.17
and RDF 1.1 Semantics §7. Sharing a family does not imply sharing all
values. In particular the family of decimal values includes integers. -/
inductive ValueFamily where
  | string | languageString | boolean | decimal
  deriving DecidableEq

def valueFamily (d : WfIri) : Option ValueFamily :=
  if d = xsdString then some .string
  else if d = rdfLangString then some .languageString
  else if d = xsdBoolean then some .boolean
  else if d = xsdInteger ∨ d = xsdInt ∨ d = xsdDecimal then some .decimal
  else none

/-- Evidence for disjointness, independent of the graph search.
The caller separately checks recognition of the target datatype. -/
def RangeExclusion (D : List WfIri) (source target : WfIri) : Prop :=
  (source ∈ D ∨ dMinimal source) ∧
    valueFamily source ≠ none ∧ valueFamily target ≠ none ∧
    valueFamily source ≠ valueFamily target

instance (D : List WfIri) (s t : WfIri) : Decidable (RangeExclusion D s t) := by
  unfold RangeExclusion dMinimal
  infer_instance

theorem integer_decimal_overlap (D : List WfIri) :
    ¬ RangeExclusion D xsdInteger xsdDecimal :=
  fun h => h.2.2.2 (by decide)

def existsRangeLiteralMismatch (g : Graph) (recognized : List WfIri)
    (pDescribed c : WfIri) : Bool :=
  g.any (fun t => t.p == pDescribed &&
    (match t.o with
     | .literal l => decide (RangeExclusion recognized l.val.datatype c)
     | _ => false))

/-- The whole graph is threaded through, NOT the shrinking recursion
suffix.

That is not a stylistic choice. Searching the suffix would silently
miss a clash whenever the matching literal triple sorts BEFORE the
`rdfs:range` declaration — which is exactly the order the rdf-mt
range-clash fixtures come in. The F\* source records that its own
single-parameter version failed its vacuity guards for this reason, and
the guards below are the same shape. -/
def hasRangeDatatypeClash (g : Graph) (recognized : List WfIri) : Bool :=
  g.any (fun decl =>
    decl.p == rdfsRange &&
    (match decl.o with
     | .iri c => recognized.contains c &&
         (match decl.s with
          | .iri pDescribed => existsRangeLiteralMismatch g recognized pDescribed c
          | _ => false)
     | _ => false))

/-- A positive range verdict carries two graph members and a licence
for their incompatible typings, in either enumeration order. -/
theorem hasRangeDatatypeClash_witness {g : Graph} {D : List WfIri}
    (h : hasRangeDatatypeClash g D = true) :
    ∃ (decl data : Triple) (p c : WfIri) (l : WfLiteral),
      decl ∈ g ∧ decl.p = rdfsRange ∧ decl.s = .iri p ∧ decl.o = .iri c ∧ c ∈ D ∧
      data ∈ g ∧ data.p = p ∧ data.o = .literal l ∧ RangeExclusion D l.val.datatype c := by
  obtain ⟨decl, hd, h⟩ := List.any_eq_true.mp h
  obtain ⟨hp, h⟩ := Bool.and_eq_true_iff.mp h
  cases ho : decl.o <;> simp only [ho] at h
  case bnode | literal | tripleTerm => contradiction
  case iri c =>
    obtain ⟨hc, h⟩ := Bool.and_eq_true_iff.mp h
    cases hs : decl.s <;> simp only [hs] at h
    case bnode => contradiction
    case iri p =>
      obtain ⟨data, ht, h⟩ := List.any_eq_true.mp h
      obtain ⟨hpred, h⟩ := Bool.and_eq_true_iff.mp h
      cases hl : data.o <;> simp only [hl] at h
      case bnode | iri | tripleTerm => contradiction
      case literal l =>
        exact ⟨decl, data, p, c, l, hd, eq_of_beq hp, hs, ho, List.contains_iff_mem.mp hc,
          ht, eq_of_beq hpred, hl, of_decide_eq_true h⟩

/-! ## The detector -/

def rdfsDInconsistent (g : Graph) (recognized : List WfIri) : Bool :=
  hasIllFormedRecognizedLiteral g recognized || hasRangeDatatypeClash g recognized

/-! ## Vacuity guard

A detector that degenerated to "always true" or "always false" would
pass every negative test for free. These fixtures pin BOTH answers on
each of the two rules, and pin the recognised-list gate in both
directions — which is the part that decides whether the detector is
doing anything at all.

The F\* module makes the same checks at verification time; here they
are `#guard`s, which fail the build the same way. -/

section Checks

private def iriW (s : String) : WfIri :=
  if h : isIri s then ⟨s, h⟩ else ⟨"http://e.org/", by decide⟩

private def exFoo : WfIri := iriW "http://example.org/foo"
private def exBar : WfIri := iriW "http://example.org/bar"
private def exS : Subject := .iri (iriW "http://example.org/s")

private def litOf (lex : String) (dt : WfIri) : Term :=
  let l : Literal := { lexicalForm := lex, datatype := dt, langTag := none,
                       direction := none }
  if h : literalWf l then .literal ⟨l, h⟩ else .literal (Literal.string lex)

/-! ### Rule (a): an ill-formed integer IS a clash, and only when the
datatype is recognised -/

private def illFormed : Graph := [⟨exS, exFoo, litOf "flargh" xsdInteger⟩]

#guard rdfsDInconsistent illFormed [xsdInteger]
#guard !rdfsDInconsistent illFormed []

/-! An ill-formed literal INSIDE a triple term is a clash too (rdf12
`malformed-literal`; WD §5 + §7.1) — and this detector now agrees with
`Regime.inconsistent`'s `hasIllFormedLiteral` on the quote polarity
instead of silently answering the opposite (issue 602). -/

private def illFormedInterior : Graph :=
  [⟨exS, exFoo, .tripleTerm exS exBar (litOf "flargh" xsdInteger)⟩]

#guard rdfsDInconsistent illFormedInterior [xsdInteger]
#guard !rdfsDInconsistent illFormedInterior []

/-! A WELL-formed literal of the same recognised datatype is not a
clash — without this the rule could be "always true on a recognised
datatype". -/

#guard !rdfsDInconsistent [⟨exS, exFoo, litOf "25" xsdInteger⟩] [xsdInteger]

/-! ### Rule (b): a range onto a recognised datatype, used with a
literal of a different one -/

private def rangeClash : Graph :=
  [ ⟨.iri exFoo, rdfsRange, .iri xsdInteger⟩,
    ⟨exS, exFoo, litOf "25" xsdString⟩ ]

#guard rdfsDInconsistent rangeClash [xsdInteger]
#guard !rdfsDInconsistent rangeClash []

/-! The declaration order does NOT matter — which is the property the
whole-graph threading exists for, and the one a shrinking-suffix
version gets wrong. -/

private def rangeClashReversed : Graph :=
  [ ⟨exS, exFoo, litOf "25" xsdString⟩,
    ⟨.iri exFoo, rdfsRange, .iri xsdInteger⟩ ]

#guard rdfsDInconsistent rangeClashReversed [xsdInteger]

/-! A literal whose datatype MATCHES the range is not a clash. -/

#guard !rdfsDInconsistent
  [ ⟨.iri exFoo, rdfsRange, .iri xsdInteger⟩,
    ⟨exS, exFoo, litOf "25" xsdInteger⟩ ] [xsdInteger]

/-! Neither is a range declaration with no matching data triple: rule
(b) fires only where rdfs3's premise is actually present. -/

#guard !rdfsDInconsistent [⟨.iri exFoo, rdfsRange, .iri xsdInteger⟩] [xsdInteger]

/-! And a triple on a DIFFERENT property is not caught by the
declaration for `exFoo`. -/

#guard !rdfsDInconsistent
  [ ⟨.iri exFoo, rdfsRange, .iri xsdInteger⟩,
    ⟨exS, exBar, litOf "25" xsdString⟩ ] [xsdInteger]

/-! Recognised numeric types can overlap. Unknown source and target
types supply no disjointness evidence, even with different IRIs. -/

private def rangeTest (src target : WfIri) : Graph :=
  [⟨.iri exFoo, rdfsRange, .iri target⟩, ⟨exS, exFoo, litOf "25" src⟩]

#guard !rdfsDInconsistent (rangeTest xsdInteger xsdDecimal) (withMinimalD [xsdInteger, xsdDecimal])
#guard !rdfsDInconsistent (rangeTest xsdDecimal xsdInteger) (withMinimalD [xsdInteger, xsdDecimal])
#guard !rdfsDInconsistent (rangeTest xsdInteger xsdString) (withMinimalD [])
#guard !rdfsDInconsistent (rangeTest exBar xsdInteger) (withMinimalD [xsdInteger])
#guard !rdfsDInconsistent (rangeTest xsdString exBar) (withMinimalD [exBar])
#guard hasRangeDatatypeClash (rangeTest xsdInteger xsdString) (withMinimalD [xsdInteger])

/-! ### The empty graph is consistent

The degenerate case, pinned because a detector that answered `true`
here would report every graph inconsistent. -/

#guard !rdfsDInconsistent [] [xsdInteger]
#guard !rdfsDInconsistent [] []

end Checks

end L4Factoidal.RDF
