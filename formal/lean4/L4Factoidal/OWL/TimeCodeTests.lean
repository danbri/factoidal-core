/-
Executable agreement controls for OWL 2 §4.7 and XSD 1.1 Part 2
§§3.3.7 and 3.4.28. These check the full lexical mappings on examples,
including the calendar conditions that follow spelling recognition.
-/
import L4Factoidal.OWL.TimeCode

namespace L4Factoidal.OWL.DS.Time.CodeTests
open L4Factoidal.RDF

private def date := readLexical dateTime
private def stamp := readLexical dateTimeStamp
private def bad (s : String) := (date s).isNone

-- Proleptic Gregorian dates, including year zero and negative years.
#guard date "0000-02-29T00:00:00" == some ⟨0, 2, 29, 0, 0, 0, none⟩
#guard date "-0000-02-29T00:00:00" == some ⟨0, 2, 29, 0, 0, 0, none⟩
#guard date "-0400-02-29T00:00:00" == some ⟨-400, 2, 29, 0, 0, 0, none⟩
#guard bad "-0100-02-29T00:00:00"
#guard bad "1900-02-29T00:00:00"
#guard date "2000-02-29T00:00:00" == some ⟨2000, 2, 29, 0, 0, 0, none⟩
#guard bad "2024-00-01T00:00:00"
#guard bad "2024-13-01T00:00:00"
#guard bad "2024-01-00T00:00:00"
#guard bad "2024-01-32T00:00:00"
#guard bad "2024-02-30T00:00:00"
#guard bad "2024-04-31T00:00:00"
#guard bad "2023-02-29T24:00:00"

-- Midnight advances the local date while preserving the written offset.
#guard stamp "-0001-12-31T24:00:00+14:00" == some ⟨0, 1, 1, 0, 0, 0, some 840⟩
#guard stamp "0000-12-31T24:00:00.000-14:00" == some ⟨1, 1, 1, 0, 0, 0, some (-840)⟩
#guard date "2000-02-28T24:00:00" == some ⟨2000, 2, 29, 0, 0, 0, none⟩
#guard date "2000-02-29T24:00:00.0" == some ⟨2000, 3, 1, 0, 0, 0, none⟩
#guard date "1900-02-28T24:00:00" == some ⟨1900, 3, 1, 0, 0, 0, none⟩
#guard bad "2024-01-01T24:00:00.0001"
#guard bad "2024-01-01T24:01:00"
#guard bad "2024-01-01T24:00:01"
#guard bad "2024-01-01T25:00:00"
#guard bad "2024-01-01T00:60:00"
#guard bad "2024-01-01T23:59:60Z"

-- Offset omission differs from zero. All three written zeros coincide.
private def utc : Value := ⟨2008, 10, 8, 19, 44, 11, some 0⟩
#guard date "2008-10-08T19:44:11" == some ⟨2008, 10, 8, 19, 44, 11, none⟩
#guard (stamp "2008-10-08T19:44:11").isNone
#guard stamp "2008-10-08T19:44:11Z" == some utc
#guard stamp "2008-10-08T19:44:11+00:00" == some utc
#guard stamp "2008-10-08T19:44:11-00:00" == some utc
#guard stamp "2008-10-08T14:14:11-05:30" == some ⟨2008, 10, 8, 14, 14, 11, some (-330)⟩
#guard bad "2008-10-08T19:44:11+14:01"
#guard bad "2008-10-08T19:44:11-14:01"

-- Exact decimal seconds have no machine precision bound.
#guard stamp "2008-10-08T20:44:11.656000+01:00" ==
  some ⟨2008, 10, 8, 20, 44, 1457 / 125, some 60⟩
#guard stamp "2008-10-08T20:44:11.656+01:00" == stamp "2008-10-08T20:44:11.656000+01:00"
#guard date "12345678901234567890-12-31T00:00:00.00000000000000000001" ==
  some ⟨12345678901234567890, 12, 31, 0, 0, 1 / 100000000000000000000, none⟩
#guard bad "2008-10-08T20:44:11.Z"

-- The RDF carrier's datatype remains significant.
private def sample := "2008-10-08T19:44:11Z"
#guard readCode ⟨⟨sample, dateTimeStamp, none, none⟩, rfl⟩ == some utc
#guard readCode ⟨⟨sample, dateTime, none, none⟩, rfl⟩ == some utc
#guard (readCode ⟨⟨sample, xsdString, none, none⟩, rfl⟩).isNone
#guard (readCode ⟨⟨sample, rdfLangString, some "en", none⟩, rfl⟩).isNone
#guard (readCode ⟨⟨sample, rdfDirLangString, some "en", some .ltr⟩, rfl⟩).isNone

end L4Factoidal.OWL.DS.Time.CodeTests
