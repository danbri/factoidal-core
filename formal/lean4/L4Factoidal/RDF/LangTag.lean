/-
L4Factoidal.RDF.LangTag — BCP 47 language-tag WELL-FORMEDNESS.

Spec: RFC 5646 "Tags for Identifying Languages", section 2.1 (the ABNF),
with the grandfathered tags of section 2.2.8. RDF 1.1 Concepts section
3.3 requires the language tag of a literal to be well-formed under
BCP 47; RML-Core (term generation rules, rule 5) raises a data error
when a language map yields a tag that is not.

This module decides WELL-FORMEDNESS only, which is the ABNF. It does not
consult the IANA registry, so `qaa-Qaaa-QM-x-private` and an unassigned
but well-formed `abc` pass, as RFC 5646 section 2.2.9 says they should.

The two-way proof connects this client to the RFC 5646 reading in
RDF.Bcp47. OWL 2 uses a different production, Check.ordinary.
-/
import L4Factoidal.RDF.Bcp47Check

namespace L4Factoidal.RDF

/-- All irregular and regular grandfathered forms in RFC 5646 §2.1. -/
def grandfatheredTags : List String := Bcp47.grandfathered

def isWellFormedLangTag (tag : String) : Bool := Bcp47.Check.current tag

theorem isWellFormedLangTag_iff (tag : String) (registered : String → Prop) :
    isWellFormedLangTag tag = true ↔ Bcp47.wellFormed .rfc5646 registered tag :=
  Bcp47.Check.current_iff tag

#print axioms isWellFormedLangTag_iff

/-! ## Build-time checks

Positive cases come from RFC 5646 appendix A; the negative ones are the
shapes each production rejects, so a recogniser that answers `true` for
everything fails here. -/

-- RFC 5646 appendix A: simple language subtag, with script, with region.
#guard isWellFormedLangTag "de"
#guard isWellFormedLangTag "fr"
#guard isWellFormedLangTag "ja"
#guard isWellFormedLangTag "zh-Hant"
#guard isWellFormedLangTag "zh-Hans-CN"
#guard isWellFormedLangTag "sr-Latn-RS"
#guard isWellFormedLangTag "de-CH"
#guard isWellFormedLangTag "es-419"
-- extlang, variant, extension, private use, grandfathered.
#guard isWellFormedLangTag "zh-cmn-Hans-CN"
#guard isWellFormedLangTag "sl-rozaj-biske"
#guard isWellFormedLangTag "de-CH-1901"
#guard isWellFormedLangTag "en-a-bbb-x-a-ccc"
#guard isWellFormedLangTag "x-whatever"
#guard isWellFormedLangTag "qaa-Qaaa-QM-x-southern"
#guard isWellFormedLangTag "i-klingon"
#guard isWellFormedLangTag "en-GB-oed"
-- Case does not matter for well-formedness.
#guard isWellFormedLangTag "EN-gb"
-- The corpus's own tags.
#guard isWellFormedLangTag "en"
#guard isWellFormedLangTag "es"
#guard isWellFormedLangTag "en-GB"

-- The invalid tag of RMLTC0015b: a one-letter language subtag.
#guard !isWellFormedLangTag "a-english"
#guard !isWellFormedLangTag "a-spanish"
-- Empty tag, empty subtag, over-long subtag, bad characters.
#guard !isWellFormedLangTag ""
#guard !isWellFormedLangTag "en-"
#guard !isWellFormedLangTag "-en"
#guard !isWellFormedLangTag "en--GB"
#guard !isWellFormedLangTag "abcdefghi"
#guard !isWellFormedLangTag "en_GB"
#guard !isWellFormedLangTag "en GB"
#guard !isWellFormedLangTag "1en"
-- A private-use subtag with nothing after the singleton.
#guard !isWellFormedLangTag "x"
#guard !isWellFormedLangTag "en-x"
-- An extension singleton with no subtag after it.
#guard !isWellFormedLangTag "en-a"
-- Four extlang-shaped subtags is one too many.
#guard !isWellFormedLangTag "abc-def-ghi-jkl-mno"
-- A region that is neither two letters nor three digits, and a lone
-- singleton with nothing after it.
#guard !isWellFormedLangTag "en-12"
#guard !isWellFormedLangTag "en-1"

end L4Factoidal.RDF
