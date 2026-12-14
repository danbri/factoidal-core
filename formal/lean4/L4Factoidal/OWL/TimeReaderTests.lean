/-
Controls for the XSD 1.1 dateTime and dateTimeStamp spelling reader.
Calendar validity and the dateTimeStamp offset requirement are separate.
-/
import L4Factoidal.OWL.TimeReader

namespace L4Factoidal.OWL.DS.Time.Reader.Tests

private def read (s : String) := decode s.toList

private def base : Spelling where
  minus := false
  year := "2008".toList
  month := ('1','0')
  day := ('0','8')
  hour := ('2','0')
  minute := ('4','4')
  second := ('1','1')
  fraction := []
  zone := .absent

#guard read "2008-10-08T20:44:11" == some base
#guard read "2008-10-08T20:44:11Z" == some { base with zone := .zulu }
#guard read "2008-10-08T20:44:11.656+01:00" ==
  some { base with fraction := "656".toList, zone := .offset false ('0','1') ('0','0') }
#guard read "-12345-10-08T20:44:11.0100-14:00" ==
  some { base with
    minus := true
    year := "12345".toList
    fraction := "0100".toList
    zone := .offset true ('1','4') ('0','0') }
#guard read "2008-10-08T20:44:11-00:00" ==
  some { base with zone := .offset true ('0','0') ('0','0') }
#guard read "2008-10-08T20:44:11+00:00" ==
  some { base with zone := .offset false ('0','0') ('0','0') }
#guard (read "0000-01-01T00:00:00+14:00").isSome
#guard (read "12345678901234567890-12-31T24:00:00.000Z").isSome
-- February 29 is a well-shaped spelling even in a non-leap year.
#guard (read "2019-02-29T00:00:00Z").isSome

private def rejected (s : String) : Bool := (read s).isNone

#guard rejected "008-10-08T20:44:11"
#guard rejected "02008-10-08T20:44:11"
#guard rejected "+2008-10-08T20:44:11"
#guard rejected "--2008-10-08T20:44:11"
#guard rejected "2008-10-8T20:44:11"
#guard rejected "2008-10-08t20:44:11"
#guard rejected "2008-10-08T20:44"
#guard rejected "2008-10-08T20:4x:11"
#guard rejected "2008-10-08T20:44:11."
#guard rejected "2008-10-08T20:44:11.Z"
#guard rejected "2008-10-08T20:44:11.1.2"
#guard rejected "2008-10-08T20:44:11.1Z+01:00"
#guard rejected "2008-10-08T20:44:11+14:01"
#guard rejected "2008-10-08T20:44:11-14:01"
#guard rejected "2008-10-08T20:44:11+12:60"
#guard rejected "2008-10-08T20:44:11+01:0"
#guard rejected "2008-10-08T20:44:11z"
#guard rejected "2008-10-08T20:44:11.٣Z"

end L4Factoidal.OWL.DS.Time.Reader.Tests
