/-
BCP 47 §2.1 compared with §2.2.9 in the two editions.
The 2006 lookup takes a lowercase key. The singleton below
isolates this dependency, without claiming a registry snapshot.
-/
import L4Factoidal.RDF.LangTag

namespace L4Factoidal.RDF.Bcp47.Tests
open Check

private def absent (_ : String) := false
private def exampleRegistry (key : String) := key == "i-klingon"

#guard shape .rfc4646 "a-value"
#guard !shape .rfc5646 "a-value"
#guard !formed .rfc4646 absent "a-value"
#guard !formed .rfc4646 absent "i-Klingon"
#guard formed .rfc4646 exampleRegistry "i-Klingon"
#guard formed .rfc5646 absent "i-Klingon"
#guard !ordinary "i-Klingon"
#guard ordinary "zh-min-nan"
#guard !ordinary "x-private"
#guard isWellFormedLangTag "x-private"
#guard ordinary "en-fubar"
#guard ordinary "en-a-xx-A-zz"
#guard !formed .rfc4646 absent "en-a-xx-A-zz"
#guard formed .rfc5646 absent "en-a-xx-A-zz"
#guard formed .rfc4646 absent "en-a-xx-x-A-zz"
#guard formed .rfc5646 absent "de-1901-1901"
#guard !ordinary "en-1234-AB"
#guard ordinary "zh-abc-def-ghi-Hant-419-1901-vAriant-a-12-z-xy-x-y"
#guard !ordinary "abcd-abc"
#guard !ordinary "de-a-1"
#guard !ordinary "dé"
#guard !ordinary "en-ＡＢ"
#guard !ordinary "en-2@xx"
#guard grandfathered.length == 26
#guard grandfathered.all isWellFormedLangTag

theorem ordinary_admitted {s : String} (h : ordinary s = true) : isWellFormedLangTag s = true :=
  (current_iff s).mpr (langtag_in_languageTagShape ((ordinary_iff .rfc5646 _).mp h))

theorem private_distinction :
    isWellFormedLangTag "x-a" = true ∧ ordinary "x-a" = false := by decide +kernel

#print axioms ordinary_admitted
#print axioms private_distinction
end L4Factoidal.RDF.Bcp47.Tests
