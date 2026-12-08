/-
L4Factoidal.LWS.UrlParts — the RFC 3339 date-times and the URL parts that the LWS
notifications (`LWS/Notifications.lean`) and the LWS client (`LWS/Client/Wire.lean`,
`Client/Machine.lean`) both read. In their own module so that the client does not import the
notification server, and with it the Solid server, JSON-LD and SPARQL (the Foafnaut engine
links the client for the bookmarks pod: https://github.com/danbri/factoidal-core/issues/1500).
The names stay in namespace `L4Factoidal.LWS.Notifications`.
-/

namespace L4Factoidal.LWS.Notifications

/-! ## RFC 3339 date-times (the `expires` member) -/

def digits? (cs : List Char) : Option Nat :=
  if !cs.isEmpty && cs.all Char.isDigit then (String.ofList cs).toNat? else none

def leapYear (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 2 => if leapYear y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- Days since 1970-01-01 of a civil date in or after 1970: the inverse of
`Binding.civilOfDays` (Howard Hinnant's era algorithm). -/
def daysFromCivil (y m d : Nat) : Nat :=
  let y' := if m ≤ 2 then y - 1 else y
  let era := y' / 400
  let yoe := y' - era * 400
  let mp := if m > 2 then m - 3 else m + 9
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- An RFC 3339 §5.6 `date-time` to seconds since the Unix epoch. A
fraction of a second is dropped and a leap second counts as second 59.
`none` for anything else, and for a time before 1970. -/
def parseRfc3339? (s : String) : Option Nat := do
  let cs := s.toList
  let num (a b : Nat) : Option Nat := digits? ((cs.drop a).take (b - a))
  let at? (i : Nat) (c : Char) : Bool := cs[i]? == some c
  if !(at? 4 '-' && at? 7 '-' && (at? 10 'T' || at? 10 't') && at? 13 ':' && at? 16 ':') then
    none
  let y ← num 0 4
  let mo ← num 5 7
  let d ← num 8 10
  let h ← num 11 13
  let mi ← num 14 16
  let se ← num 17 19
  let rest := cs.drop 19
  let rest := match rest with
    | '.' :: r =>
        let ds := r.takeWhile Char.isDigit
        if ds.isEmpty then ['!'] else r.drop ds.length
    | r => r
  let off : Int ← match rest with
    | ['Z'] | ['z'] => some 0
    | [sg, h1, h2, ':', m1, m2] =>
        if sg == '+' || sg == '-' then do
          let oh ← digits? [h1, h2]
          let om ← digits? [m1, m2]
          if oh < 24 && om < 60 then
            some (if sg == '+' then ((oh * 3600 + om * 60 : Nat) : Int)
                  else -((oh * 3600 + om * 60 : Nat) : Int))
          else none
        else none
    | _ => none
  if !(1970 ≤ y && 1 ≤ mo && mo ≤ 12 && 1 ≤ d && d ≤ daysInMonth y mo &&
       h < 24 && mi < 60 && se ≤ 60) then none
  let localSecs : Nat := daysFromCivil y mo d * 86400 + h * 3600 + mi * 60 + min se 59
  let utc : Int := (localSecs : Int) - off
  if utc < 0 then none else some utc.toNat

/-- The scheme, the authority and the path of an `http` or `https` URL, as
RFC 9421 §2.2 derives `@scheme`, `@authority` (lower case, default port
removed) and `@path` (`/` when empty). `none` for any other URL, or one
with user information, white space or a control character. -/
def urlParts? (u : String) : Option (String × String × String) :=
  if u.length > 2048 || u.any (fun (c : Char) => decide (c.toNat ≤ 32) || c.toNat == 127) then none else
  match u.splitOn "://" with
  | [scheme, rest] =>
      let sch := scheme.toLower
      if sch != "http" && sch != "https" then none else
      let authCs := rest.toList.takeWhile (fun (c : Char) => c != '/' && c != '?' && c != '#')
      let after := rest.toList.drop authCs.length
      let pathCs := (after.takeWhile (fun (c : Char) => c != '#')).takeWhile (fun (c : Char) => c != '?')
      let auth := (String.ofList authCs).toLower
      if auth == "" || authCs.contains '@' then none else
      let auth :=
        if sch == "http" && auth.endsWith ":80" then (auth.dropEnd 3).toString
        else if sch == "https" && auth.endsWith ":443" then (auth.dropEnd 4).toString
        else auth
      some (sch, auth, if pathCs.isEmpty then "/" else String.ofList pathCs)
  | _ => none

end L4Factoidal.LWS.Notifications
