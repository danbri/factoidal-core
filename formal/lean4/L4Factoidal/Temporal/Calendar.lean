import L4Factoidal.Temporal.Iso
import L4Factoidal.Temporal.Lunisolar
import L4Factoidal.Temporal.Umalqura

/-!
# Temporal: calendars other than ISO 8601

The calendars of the Intl era and monthCode proposal (https://tc39.es/proposal-intl-era-monthcode/,
Tables 1 to 4) that are arithmetic: `gregory`, `japanese`, `buddhist`, `roc`, `coptic`,
`ethiopic`, `ethioaa`, `indian`, `islamic-civil`, `islamic-tbla`, `persian`, `hebrew`
(https://github.com/danbri/factoidal-core/issues/1548). `chinese` and `dangi` are computed
(`Temporal.Lunisolar`). Not here: `islamic-umalqura` (KACST tables); it stays an unknown calendar.

A calendar date is (arithmetic year, ordinal month, day). Each calendar converts it to and from
a day count (`rd`: Rata Die, day 1 is 0001-01-01 ISO, as in Reingold and Dershowitz,
"Calendrical Calculations"); the ISO date is `Iso.fromEpochDays` of that count.

- `gregory`, `japanese`: the ISO year; `buddhist` +543; `roc` -1911.
- `coptic` (epoch RD 103605), `ethiopic` (epoch RD 2796; `ethioaa` the same days, year +5500):
  twelve months of 30 days and a 13th of 5, or 6 in a year whose number is 3 modulo 4.
- `indian` (Saka): year = ISO year - 78, the year starts on March 22 (March 21 in an ISO leap
  year); Chaitra has 30 days (31 in a leap year), months 2 to 6 have 31, 7 to 12 have 30.
- `islamic-civil` (epoch RD 227015, Friday) and `islamic-tbla` (RD 227014, Thursday): the 30-year
  cycle with leap years 2, 5, 7, 10, 13, 16, 18, 21, 24, 26, 29.
- `persian`: the 33-year rule of ICU (day 0 at RD 226895; a year starts 365 (y-1) + ⌊(8y+21)/33⌋
  days after it); the proposal asks for the published leap years of 1206 to 1498 AP, with which
  this rule agrees in that range.
- `hebrew`: the arithmetic calendar (molad of Tishri, the four postponements), months from
  Tishri; a leap year has 13 months and Adar I is month code M05L.

Every loop is bounded by a small constant (an adjustment of an estimate by at most a few steps).
-/

namespace L4Factoidal.Temporal.Calendar
open L4Factoidal.Temporal

inductive Cal where
  | gregory | japanese | buddhist | roc | coptic | ethiopic | ethioaa | indian
  | islamicCivil | islamicTbla | islamicUmalqura | persian | hebrew | chinese | dangi
  deriving BEq, Repr, Inhabited, DecidableEq

def Cal.id : Cal → String
  | .gregory => "gregory" | .japanese => "japanese" | .buddhist => "buddhist" | .roc => "roc"
  | .coptic => "coptic" | .ethiopic => "ethiopic" | .ethioaa => "ethioaa" | .indian => "indian"
  | .islamicCivil => "islamic-civil" | .islamicTbla => "islamic-tbla"
  | .islamicUmalqura => "islamic-umalqura" | .persian => "persian"
  | .hebrew => "hebrew" | .chinese => "chinese" | .dangi => "dangi"

def all : List Cal :=
  [.gregory, .japanese, .buddhist, .roc, .coptic, .ethiopic, .ethioaa, .indian, .islamicCivil,
   .islamicTbla, .islamicUmalqura, .persian, .hebrew, .chinese, .dangi]

/-- A calendar identifier (ASCII case-insensitive), with the aliases of Table 1. -/
def ofId (s : String) : Option Cal :=
  let l := s.toLower
  let l := if l == "islamicc" then "islamic-civil" else if l == "ethiopic-amete-alem" then "ethioaa" else l
  all.find? (·.id == l)

/-- Day counts: RD of an ISO date, and the ISO date of an RD. -/
def rdOfIso (y : Int) (m d : Nat) : Int := epochDays y m d + 719163
def isoOfRd (rd : Int) : Int × Nat × Nat := fromEpochDays (rd - 719163)

#guard rdOfIso 1 1 1 == 1
#guard isoOfRd 1 == (1, 1, 1)

/-! ## Each calendar's year, months and days -/

def gregOffset : Cal → Int
  | .buddhist => 543 | .roc => -1911 | _ => 0

def copticEpoch : Int := 103605
def ethiopicEpoch : Int := 2796

def copticLike : Cal → Bool
  | .coptic | .ethiopic | .ethioaa => true | _ => false

def gregLike : Cal → Bool
  | .gregory | .japanese | .buddhist | .roc => true | _ => false

def islamicEpoch : Cal → Int
  | .islamicTbla => 227014 | _ => 227015

-- the day count of ICU's 33-year rule starts at RD 226895 (Julian day 1948320 at noon)
def persianEpoch : Int := 226895
def persianStart (y : Int) : Int := persianEpoch + 365 * (y - 1) + fdiv (8 * y + 21) 33

def hebrewEpoch : Int := -1373427
def hebrewElapsed (y : Int) : Int :=
  let monthsElapsed := fdiv (235 * y - 234) 19
  let parts := 12084 + 13753 * monthsElapsed
  let days := 29 * monthsElapsed + fdiv parts 25920
  if fmod (3 * (days + 1)) 7 < 3 then days + 1 else days
def hebrewCorrection (y : Int) : Int :=
  let n0 := hebrewElapsed (y - 1)
  let n1 := hebrewElapsed y
  let n2 := hebrewElapsed (y + 1)
  if n2 - n1 == 356 then 2 else if n1 - n0 == 382 then 1 else 0
def hebrewNewYear (y : Int) : Int := hebrewEpoch + hebrewElapsed y + hebrewCorrection y
/-- Months before year `y` (from the epoch): 235 in each 19 years. -/
def hebrewMonthsBefore (y : Int) : Int := fdiv (235 * y - 234) 19
def hebrewLeap (y : Int) : Bool := fmod (7 * y + 1) 19 < 7

/-- The start of the calendar's year `y`, as RD (Indian: the ISO year y + 78). -/
def indianStart (y : Int) : Int :=
  let g := y + 78
  rdOfIso g 3 (if isLeapYear g then 21 else 22)

/-- The lunisolar calendars (`Temporal.Lunisolar`). -/
def lunar? : Cal → Option Lunisolar.Kind
  | .chinese => some .chinese | .dangi => some .dangi | _ => none

/-- The months of a lunisolar year: first day, month number, leap mark. -/
def lunarMonths (k : Lunisolar.Kind) (y : Int) : Array (Int × Nat × Bool) := Lunisolar.months k y

def monthsInYear (c : Cal) (y : Int) : Nat :=
  if let some k := lunar? c then (lunarMonths k y).size else
  if copticLike c then 13 else if c == .hebrew then (if hebrewLeap y then 13 else 12) else 12

/-- The year's first day, as RD. -/
def yearStart (c : Cal) (y : Int) : Int :=
  match c with
  | .gregory | .japanese | .buddhist | .roc => rdOfIso (y - gregOffset c) 1 1
  | .coptic => copticEpoch - 1 + 365 * (y - 1) + fdiv y 4 + 1
  | .ethiopic => ethiopicEpoch - 1 + 365 * (y - 1) + fdiv y 4 + 1
  | .ethioaa => ethiopicEpoch - 1 + 365 * (y - 5501) + fdiv (y - 5500) 4 + 1
  | .indian => indianStart y
  | .islamicCivil | .islamicTbla => islamicEpoch c - 1 + (y - 1) * 354 + fdiv (3 + 11 * y) 30 + 1
  | .islamicUmalqura =>
    if Umalqura.inTable y then islamicEpoch c + Umalqura.yearStartDays y
    else islamicEpoch c - 1 + (y - 1) * 354 + fdiv (3 + 11 * y) 30 + 1
  | .persian => persianStart y
  | .hebrew => hebrewNewYear y
  | .chinese => Lunisolar.yearStart .chinese y
  | .dangi => Lunisolar.yearStart .dangi y

def daysInYear (c : Cal) (y : Int) : Nat := (yearStart c (y + 1) - yearStart c y).toNat

def inLeapYear (c : Cal) (y : Int) : Bool :=
  if c == .hebrew then hebrewLeap y else
  if (lunar? c).isSome then monthsInYear c y == 13 else
  daysInYear c y == (if c == .islamicCivil || c == .islamicTbla || c == .islamicUmalqura then 355
    else 366)

def daysInMonth (c : Cal) (y : Int) (m : Nat) : Nat :=
  match c with
  | .gregory | .japanese | .buddhist | .roc => Temporal.daysInMonth (y - gregOffset c) m
  | .coptic | .ethiopic | .ethioaa => if m ≤ 12 then 30 else if daysInYear c y == 366 then 6 else 5
  | .indian =>
    if m == 1 then (if daysInYear c y == 366 then 31 else 30) else if m ≤ 6 then 31 else 30
  | .islamicUmalqura =>
    if Umalqura.inTable y then Umalqura.monthLength y m
    else if m == 12 then (if daysInYear c y == 355 then 30 else 29) else if m % 2 == 1 then 30 else 29
  | .islamicCivil | .islamicTbla =>
    if m == 12 then (if daysInYear c y == 355 then 30 else 29) else if m % 2 == 1 then 30 else 29
  | .persian => if m ≤ 6 then 31 else if m ≤ 11 then 30 else (if daysInYear c y == 366 then 30 else 29)
  | .hebrew =>
    let n := daysInYear c y
    let leap := hebrewLeap y
    -- Tishri, Heshvan, Kislev, Tevet, Shevat, [Adar I], Adar, Nisan, Iyar, Sivan, Tammuz, Av, Elul
    let k := if leap || m < 6 then m else m + 1
    match k with
    | 1 => 30
    | 2 => if n % 10 == 5 then 30 else 29
    | 3 => if n % 10 == 3 then 29 else 30
    | 4 => 29 | 5 => 30 | 6 => 30 | 7 => 29 | 8 => 30 | 9 => 29 | 10 => 30 | 11 => 29 | 12 => 30
    | _ => 29
  | .chinese | .dangi =>
    let ms := lunarMonths (if c == .chinese then .chinese else .dangi) y
    let start := (ms[m - 1]?.map (·.1)).getD 0
    let next := (ms[m]?.map (·.1)).getD (yearStart c (y + 1))
    (next - start).toNat

/-- RD of a calendar date. -/
def toRd (c : Cal) (y : Int) (m d : Nat) : Int := Id.run do
  if gregLike c then return rdOfIso (y - gregOffset c) m d
  if let some k := lunar? c then
    return ((lunarMonths k y)[m - 1]?.map (·.1)).getD (yearStart c y) + d - 1
  let mut r := yearStart c y
  for k in [1:m] do r := r + daysInMonth c y k
  return r + d - 1

/-- The calendar date of an RD. The year from an estimate, moved at most a few years. -/
def fromRd (c : Cal) (rd : Int) : Int × Nat × Nat := Id.run do
  if gregLike c then
    let (y, m, d) := isoOfRd rd
    return (y + gregOffset c, m, d)
  let (iy, _, _) := isoOfRd rd
  -- the calendar year that starts in or before ISO year iy
  let mut y : Int := match c with
    | .coptic => iy - 283 | .ethiopic => iy - 7 | .ethioaa => iy + 5493 | .indian => iy - 78
    | .islamicCivil | .islamicTbla | .islamicUmalqura => fdiv (30 * (rd - islamicEpoch c) + 10646) 10631
    | .persian => iy - 621 | .hebrew => iy + 3761 | _ => iy
  if let some k := lunar? c then
    let ly := if yearStart c iy > rd then iy - 1 else iy
    let ms := lunarMonths k ly
    let mut lm := 1
    for i in [0:ms.size] do
      if ms[i]!.1 ≤ rd then lm := i + 1
    return (ly, lm, (rd - ms[lm - 1]!.1 + 1).toNat)
  for _ in [0:4] do
    if yearStart c y > rd then y := y - 1
  for _ in [0:4] do
    if yearStart c (y + 1) ≤ rd then y := y + 1
  let mut r := yearStart c y
  let mut m := 1
  for k in [1:monthsInYear c y] do
    let n := daysInMonth c y k
    if r + n ≤ rd then
      r := r + n
      m := k + 1
    else break
  return (y, m, (rd - r + 1).toNat)

/-! ## Month codes -/

/-- The month code of ordinal month `m` of year `y`: its number and whether it is a leap month. -/
def monthCode (c : Cal) (y : Int) (m : Nat) : Nat × Bool :=
  if let some k := lunar? c then ((lunarMonths k y)[m - 1]?.map (·.2)).getD (m, false) else
  if c == .hebrew && hebrewLeap y then
    if m < 6 then (m, false) else if m == 6 then (5, true) else (m - 1, false)
  else (m, false)

def codeString (code : Nat × Bool) : String :=
  "M" ++ (if code.1 < 10 then "0" else "") ++ toString code.1 ++ (if code.2 then "L" else "")

/-- A month code as text: its number and leap mark, when it is well formed (`M01` to `M99`,
optional `L`). -/
def parseCode (s : String) : Option (Nat × Bool) :=
  let cs := s.toList
  match cs with
  | ['M', a, b] => if a.isDigit && b.isDigit then some ((a.toNat - 48) * 10 + (b.toNat - 48), false) else none
  | ['M', a, b, 'L'] => if a.isDigit && b.isDigit then some ((a.toNat - 48) * 10 + (b.toNat - 48), true) else none
  | _ => none

/-- A code that the calendar has in some year (Table 3). -/
def codeValid (c : Cal) (code : Nat × Bool) : Bool :=
  if (lunar? c).isSome then 1 ≤ code.1 && code.1 ≤ 12 else
  if code.2 then c == .hebrew && code.1 == 5
  else 1 ≤ code.1 && code.1 ≤ (if copticLike c then 13 else 12)

/-- The ordinal month of a code in year `y`, or none when the year does not have it. -/
def ordinalOf (c : Cal) (y : Int) (code : Nat × Bool) : Option Nat :=
  if !codeValid c code then none
  else if let some k := lunar? c then
    ((lunarMonths k y).toList.findIdx? (·.2 == code)).map (· + 1)
  else if c == .hebrew && hebrewLeap y then
    if code.2 then some 6 else if code.1 ≤ 5 then some code.1 else some (code.1 + 1)
  else if code.2 then none else some code.1

/-- ConstrainMonthCode: a leap month the year lacks becomes the month after it (Hebrew M05L
becomes M06). -/
def constrainOrdinal (c : Cal) (y : Int) (code : Nat × Bool) : Option Nat :=
  match ordinalOf c y code with
  | some m => some m
  | none =>
    if !codeValid c code then none
    -- Chinese and Dangi skip backward (MxxL becomes Mxx); Hebrew forward (M05L becomes M06)
    else if (lunar? c).isSome then ordinalOf c y (code.1, false)
    else ordinalOf c y (code.1 + (if code.2 then 1 else 0), false)

/-- A key that orders the month codes of a calendar as months fall in a year. -/
def codeKey (code : Nat × Bool) : Nat := code.1 * 2 + (if code.2 then 1 else 0)

/-! ## Eras -/

def japaneseEras : List (String × Int × Nat × Nat × Int) :=
  -- name, start (ISO), and the arithmetic year of eraYear 1
  [("reiwa", 2019, 5, 1, 2019), ("heisei", 1989, 1, 8, 1989), ("showa", 1926, 12, 25, 1926),
   ("taisho", 1912, 7, 30, 1912), ("meiji", 1873, 1, 1, 1868)]

/-- The era and era year of a date (Table 2). -/
def eraOf (c : Cal) (y : Int) (rd : Int) : String × Int :=
  match c with
  | .chinese | .dangi => ("", y)
  | .gregory => if y ≥ 1 then ("ce", y) else ("bce", 1 - y)
  | .japanese =>
    match japaneseEras.find? (fun (_, sy, sm, sd, _) => rd ≥ rdOfIso sy sm sd) with
    | some (n, _, _, _, off) => (n, y - off + 1)
    | none => if y ≥ 1 then ("ce", y) else ("bce", 1 - y)
  | .buddhist => ("be", y)
  | .roc => if y ≥ 1 then ("roc", y) else ("broc", 1 - y)
  | .coptic => ("am", y)
  | .ethiopic => if y ≥ 1 then ("am", y) else ("aa", y + 5500)
  | .ethioaa => ("aa", y)
  | .indian => ("shaka", y)
  | .islamicCivil | .islamicTbla | .islamicUmalqura => if y ≥ 1 then ("ah", y) else ("bh", 1 - y)
  | .persian => ("ap", y)
  | .hebrew => ("am", y)

/-- The arithmetic year of an era and era year, or none for an era the calendar lacks
(CalendarDateArithmeticYearForEraYear, with the aliases `ad`, `bc`). -/
def yearOfEra (c : Cal) (era : String) (eraYear : Int) : Option Int :=
  let e := if era == "ad" then "ce" else if era == "bc" then "bce" else era
  match c, e with
  | .gregory, "ce" | .japanese, "ce" => some eraYear
  | .gregory, "bce" | .japanese, "bce" => some (1 - eraYear)
  | .japanese, n => (japaneseEras.find? (·.1 == n)).map fun (_, _, _, _, off) => off + eraYear - 1
  | .buddhist, "be" => some eraYear
  | .roc, "roc" => some eraYear
  | .roc, "broc" => some (1 - eraYear)
  | .coptic, "am" | .hebrew, "am" | .ethiopic, "am" => some eraYear
  | .ethiopic, "aa" => some (eraYear - 5500)
  | .ethioaa, "aa" => some eraYear
  | .indian, "shaka" => some eraYear
  | .islamicCivil, "ah" | .islamicTbla, "ah" | .islamicUmalqura, "ah" => some eraYear
  | .islamicCivil, "bh" | .islamicTbla, "bh" | .islamicUmalqura, "bh" => some (1 - eraYear)
  | .persian, "ap" => some eraYear
  | _, _ => none

/-! ## The calendar's operations on ISO dates -/

/-- The facts of an ISO date in the calendar. -/
structure Facts where
  year : Int
  month : Nat
  monthCode : String
  day : Nat
  era : String
  eraYear : Int
  daysInMonth : Nat
  daysInYear : Nat
  monthsInYear : Nat
  inLeapYear : Bool
  dayOfYear : Nat

def facts (c : Cal) (iy : Int) (im id : Nat) : Facts :=
  let rd := rdOfIso iy im id
  let (y, m, d) := fromRd c rd
  let (e, ey) := eraOf c y rd
  { year := y, month := m, monthCode := codeString (monthCode c y m), day := d, era := e,
    eraYear := ey, daysInMonth := daysInMonth c y m, daysInYear := daysInYear c y,
    monthsInYear := monthsInYear c y, inLeapYear := inLeapYear c y,
    dayOfYear := (rd - yearStart c y + 1).toNat }

/-- The fields of a property bag that a date reads (absent: none). -/
structure Fields where
  year : Option Int := none
  era : Option String := none
  eraYear : Option Int := none
  month : Option Int := none
  monthCode : Option String := none
  day : Option Int := none

/-- The arithmetic year of the fields (CalendarResolveFields): from `year`, or from `era` and
`eraYear`; both must agree. -/
def resolveYear (c : Cal) (f : Fields) : Except String Int :=
  -- a calendar with no eras reads no era fields
  let f := if (lunar? c).isSome then { f with era := none, eraYear := none } else f
  match f.era, f.eraYear with
  | some e, some ey =>
    match yearOfEra c e ey with
    | none => .error s!"'{e}' is not an era of the {c.id} calendar"
    | some y =>
      match f.year with
      | some y' => if y' == y then .ok y else .error "year and era/eraYear do not agree"
      | none => .ok y
  | some _, none | none, some _ => .error "era and eraYear go together"
  | none, none =>
    match f.year with
    | some y => .ok y
    | none => .error "year is required"

/-- The ordinal month of the fields in year `y` (constrained or rejected), checking `month`
against `monthCode`. -/
def resolveMonth (c : Cal) (y : Int) (f : Fields) (reject : Bool) : Except String Nat := do
  let miy := monthsInYear c y
  match f.monthCode with
  | some s =>
    let some code := parseCode s | throw s!"'{s}' is not a month code"
    if !codeValid c code then throw s!"'{s}' is not a month code of the {c.id} calendar"
    let m ← match ordinalOf c y code with
      | some m => pure m
      | none =>
        if reject then throw s!"year {y} has no month {s}"
        else match constrainOrdinal c y code with
          | some m => pure m
          | none => throw s!"year {y} has no month {s}"
    if let some mm := f.month then
      if mm != (m : Int) && (ordinalOf c y code).isSome then throw "month and monthCode do not agree"
    return m
  | none =>
    match f.month with
    | some mm =>
      if mm < 1 then throw "month must be positive"
      if mm > miy then
        if reject then throw s!"month {mm} is out of range"
        return miy
      return mm.toNat
    | none => throw "month or monthCode is required"

/-- The day, constrained or rejected. -/
def regulateDay (dim : Nat) (d : Int) (reject : Bool) : Except String Nat :=
  if d < 1 then .error "day must be positive"
  else if d > dim then (if reject then .error s!"day {d} is out of range" else .ok dim)
  else .ok d.toNat

/-- CalendarDateFromFields: the ISO date. -/
def dateFromFields (c : Cal) (f : Fields) (reject : Bool) : Except String (Int × Nat × Nat) := do
  let y ← resolveYear c f
  let m ← resolveMonth c y f reject
  let some d := f.day | throw "day is required"
  let d ← regulateDay (daysInMonth c y m) d reject
  return isoOfRd (toRd c y m d)

/-- CalendarYearMonthFromFields: the ISO date of the month's first day. -/
def yearMonthFromFields (c : Cal) (f : Fields) (reject : Bool) : Except String (Int × Nat × Nat) := do
  let y ← resolveYear c f
  let m ← resolveMonth c y f reject
  return isoOfRd (toRd c y m 1)

/-- A month's index from the epoch: years times months, or the Hebrew 235 months in 19 years. -/
def monthIndex (c : Cal) (y : Int) (m : Nat) : Int :=
  if let some k := lunar? c then
    -- the lunation number of the new moon that starts the month
    Lunisolar.newMoonIndexBefore (Lunisolar.midnight k (toRd c y m 1) + 1.0)
  else
  if c == .hebrew then hebrewMonthsBefore y + m else y * (monthsInYear c 0 : Int) + m

/-- The year and ordinal month of a month index (the inverse of `monthIndex`). -/
def ofMonthIndex (c : Cal) (i : Int) : Int × Nat := Id.run do
  if let some k := lunar? c then
    let (y, m, _) := fromRd c (Lunisolar.localDay k (Lunisolar.nthNewMoon i))
    return (y, m)
  if c != .hebrew then
    let miy : Int := monthsInYear c 0
    let y := fdiv (i - 1) miy
    return (y, (i - y * miy).toNat)
  let mut y := fdiv (19 * i) 235
  for _ in [0:4] do
    if hebrewMonthsBefore y ≥ i then y := y - 1
  for _ in [0:4] do
    if hebrewMonthsBefore (y + 1) < i then y := y + 1
  return (y, (i - hebrewMonthsBefore y).toNat)

/-- The calendar date after adding years and months (with the month code kept across years),
before the day is regulated: year, ordinal month, and whether the year lacked the month code. -/
def addYearsMonths (c : Cal) (y : Int) (m : Nat) (years months : Int) (reject : Bool) :
    Except String (Int × Nat) := do
  let code := monthCode c y m
  let y1 := y + years
  let m1 ← match ordinalOf c y1 code with
    | some m1 => pure m1
    | none =>
      if reject then throw s!"year {y1} has no month {codeString code}"
      else pure ((constrainOrdinal c y1 code).getD (monthsInYear c y1))
  return ofMonthIndex c (monthIndex c y1 m1 + months)

/-- CalendarDateAdd: the ISO date. -/
def dateAdd (c : Cal) (iy : Int) (im id : Nat) (years months weeks days : Int) (reject : Bool) :
    Except String (Int × Nat × Nat) := do
  let (y, m, d) := fromRd c (rdOfIso iy im id)
  let (y2, m2) ← addYearsMonths c y m years months reject
  let d2 ← regulateDay (daysInMonth c y2 m2) d reject
  return isoOfRd (toRd c y2 m2 d2 + 7 * weeks + days)

/-- CalendarDateUntil: years and months (largest 0 or 1), weeks (2) or days (3). -/
def dateUntil (c : Cal) (a b : Int × Nat × Nat) (largest : Nat) : Int × Int × Int × Int := Id.run do
  let ra := rdOfIso a.1 a.2.1 a.2.2
  let rb := rdOfIso b.1 b.2.1 b.2.2
  if ra == rb then return (0, 0, 0, 0)
  let sign : Int := if rb > ra then 1 else -1
  if largest ≥ 2 then
    let days := rb - ra
    if largest == 2 then return (0, 0, (days.natAbs / 7 : Nat) * sign, (days.natAbs % 7 : Nat) * sign)
    return (0, 0, 0, days)
  let (ya, ma, da) := fromRd c ra
  let (yb, mb, db) := fromRd c rb
  let kb := codeKey (monthCode c yb mb)
  -- the date moved to year y and ordinal month m, day unconstrained, is past `b`
  -- (NonISODateSurpasses: the month code as moved, before ConstrainMonthCode)
  let surpassesK (y : Int) (k : Nat) : Bool :=
    let cmp : Int := if y != yb then (if y > yb then 1 else -1)
      else if k != kb then (if k > kb then 1 else -1)
      else if da != db then (if da > db then 1 else -1) else 0
    sign * cmp > 0
  let surpasses (y : Int) (m : Nat) : Bool := surpassesK y (codeKey (monthCode c y m))
  let codeA := monthCode c ya ma
  let atYears (n : Int) : Int × Nat :=
    let y1 := ya + n
    (y1, (constrainOrdinal c y1 codeA).getD (monthsInYear c y1))
  -- whole years, the month code kept
  let mut years : Int := 0
  if largest == 0 then
    years := yb - ya
    for _ in [0:3] do
      -- NonISODateSurpasses: the month code as moved, then the month as constrained
      if years != 0 && (surpassesK (ya + years) (codeKey codeA) ||
          (let (y1, m1) := atYears years; surpasses y1 m1)) then
        years := years - sign
  let (y1, m1) := atYears years
  -- then whole months, by month index
  let i1 := monthIndex c y1 m1
  let mut months := monthIndex c yb mb - i1
  for _ in [0:3] do
    let (y2, m2) := ofMonthIndex c (i1 + months)
    if months != 0 && surpasses y2 m2 then months := months - sign
  let (y2, m2) := ofMonthIndex c (i1 + months)
  let d2 := min da (daysInMonth c y2 m2)
  return (years, months, 0, rb - toRd c y2 m2 d2)

/-- The reference ISO year of a month and day (NonISOMonthDayToISOReferenceDate): the latest
ISO date in 1900 to 1972 that is that calendar month and day, else the earliest in 1973 to 2035. -/
def monthDayReference (c : Cal) (code : Nat × Bool) (d : Nat) : Option (Int × Nat × Nat) := Id.run do
  let (y0, _, _) := fromRd c (rdOfIso 1972 12 31)
  for k in [0:80] do
    let y := y0 - k
    if let some m := ordinalOf c y code then
      if d ≤ daysInMonth c y m then
        let iso := isoOfRd (toRd c y m d)
        if iso.1 ≤ 1972 && iso.1 ≥ 1900 then return some iso
  for k in [1:70] do
    let y := y0 + k
    if let some m := ordinalOf c y code then
      if d ≤ daysInMonth c y m then
        let iso := isoOfRd (toRd c y m d)
        if iso.1 ≥ 1973 && iso.1 ≤ 2035 then return some iso
  return none

/-- The most days month code `code` has in any year near the reference years. -/
def maxDays (c : Cal) (code : Nat × Bool) : Nat := Id.run do
  let (y0, _, _) := fromRd c (rdOfIso 1972 12 31)
  let mut n := 0
  -- the reference years: back to 1900, then forward to 2035 (monthDayReference)
  for k in [0:80] do
    if let some m := ordinalOf c (y0 - k) code then n := max n (daysInMonth c (y0 - k) m)
  for k in [1:70] do
    if let some m := ordinalOf c (y0 + k) code then n := max n (daysInMonth c (y0 + k) m)
  return n

/-- CalendarMonthDayFromFields: the reference ISO date. With a year, the month and day are
regulated in that year first; without one, a month code is required and the day is regulated
against the month's longest length. -/
def monthDayFromFields (c : Cal) (f : Fields) (reject : Bool) : Except String (Int × Nat × Nat) := do
  let some d := f.day | throw "day is required"
  let hasYear := f.year.isSome || f.era.isSome || f.eraYear.isSome
  -- CalendarResolveFields (Intl era and monthCode proposal): outside ISO, a month-day with an
  -- ordinal month needs a year; this TypeError comes before a month and monthCode conflict
  if f.month.isSome && !hasYear then
    throw "a month-day with month needs a year: year is required"
  -- a leap month that never has day `d` in the reference years constrains to the common month
  -- with the same day (Chinese and Dangi M01L to M12L)
  if !hasYear && !reject then
    if let some s := f.monthCode then
      if let some code := parseCode s then
        -- NonISOMonthDayToISOReferenceDate 4.c: the day is first constrained to 30
        let d1 := min d.toNat (maxDays c (code.1, false))
        if codeValid c code && code.2 && d1 > maxDays c code then
          if let some r := monthDayReference c (code.1, false) d1 then return r
  let (code, d) ← if hasYear then do
      let y ← resolveYear c f
      let m ← resolveMonth c y f reject
      let d ← regulateDay (daysInMonth c y m) d reject
      pure (monthCode c y m, d)
    else do
      let some s := f.monthCode | throw "a month-day without a year needs monthCode: year is required"
      let some code := parseCode s | throw s!"'{s}' is not a month code"
      if !codeValid c code then throw s!"'{s}' is not a month code of the {c.id} calendar"
      let d ← regulateDay (maxDays c code) d reject
      pure (code, d)
  match monthDayReference c code d with
  | some r => return r
  | none =>
    if reject then throw "no reference year has that month and day"
    -- a leap month that no reference year has with that day: the common month (Chinese and
    -- Dangi M01L to M12L, the proposal's table of reference years), then a day less
    let tries := (if code.2 then [((code.1, false), d)] else []) ++ [(code, d - 1)]
    for (c2, d2) in tries do
      if let some r := monthDayReference c c2 d2 then return r
    throw "no reference year has that month and day"

/-! ## The operations the page's Temporal classes call (`n.temporal(17, calendar, k, ...)`) -/

/-- An argument: an integer, a string, or absent (`undefined`). -/
inductive Arg where
  | int (i : Int)
  | str (s : String)
  | none
  deriving Inhabited

/-- A value of an answer. -/
inductive Out where
  | int (i : Int)
  | str (s : String)
  | bool (b : Bool)
  | undef
  deriving Inhabited, BEq, Repr

def Arg.toInt : Arg → Option Int
  | .int i => some i | _ => Option.none
def Arg.toStr : Arg → Option String
  | .str s => some s | _ => Option.none

def isoOut (r : Int × Nat × Nat) : List Out := [.int r.1, .int r.2.1, .int r.2.2]

/-- Operation `k` of calendar `cal` (its identifier). An error whose text starts with
`TypeError: ` is a TypeError, any other a RangeError. 0 facts (iy, im, id) → year, month,
monthCode, day, era, eraYear, daysInMonth, daysInYear, monthsInYear, inLeapYear, dayOfYear;
1 date, 2 year-month, 3 month-day from fields (year, era, eraYear, month, monthCode, day,
reject) → ISO date; 4 add (iy, im, id, years, months, weeks, days, reject) → ISO date; 5 until
(three and three, largest) → years, months, weeks, days; 6 the canonical identifier, or nothing. -/
def op (cal : String) (k : Nat) (xs : Array Arg) : Except String (List Out) := do
  let c? := ofId cal
  if k == 6 then return (match c? with | some c => [.str c.id] | Option.none => [])
  let some c := c? | throw s!"unknown calendar '{cal}'"
  let i (j : Nat) : Int := ((xs[j]?).bind Arg.toInt).getD 0
  let n (j : Nat) : Nat := (i j).toNat
  let gi (j : Nat) : Option Int := match xs[j]? with | some (.int v) => some v | _ => Option.none
  let gs (j : Nat) : Option String := match xs[j]? with | some (.str v) => some v | _ => Option.none
  let fields : Fields := Fields.mk (gi 0) (gs 1) (gi 2) (gi 3) (gs 4) (gi 5)
  let reject := i 6 != 0
  let typeErr := fun (m : String) => m.endsWith "required" || m.endsWith "go together"
  let lift := fun (r : Except String (Int × Nat × Nat)) => match r with
    | .ok r => Except.ok (isoOut r)
    | .error m => Except.error (if typeErr m then "TypeError: " ++ m else m)
  match k with
  | 0 =>
    let f := facts c (i 0) (n 1) (n 2)
    let noEra := (lunar? c).isSome
    return [.int f.year, .int f.month, .str f.monthCode, .int f.day, (if noEra then .undef else .str f.era),
      (if noEra then .undef else .int f.eraYear),
      .int f.daysInMonth, .int f.daysInYear, .int f.monthsInYear, .bool f.inLeapYear, .int f.dayOfYear]
  | 1 => lift (dateFromFields c fields reject)
  | 2 => lift (yearMonthFromFields c fields reject)
  | 3 => lift (monthDayFromFields c fields reject)
  | 4 => lift (dateAdd c (i 0) (n 1) (n 2) (i 3) (i 4) (i 5) (i 6) (i 7 != 0))
  | 5 =>
    let (a, b, w, d) := dateUntil c (i 0, n 1, n 2) (i 3, n 4, n 5) (n 6)
    return [.int a, .int b, .int w, .int d]
  | _ => throw "temporal calendar: unknown operation"

/-! ## Checks against dates of the Test262 suite and of published conversions -/

#guard (facts .gregory 2021 7 16).era == "ce"
#guard (facts .gregory 0 6 1).eraYear == 1
#guard (let f := facts .japanese 2019 3 15; (f.era, f.eraYear)) == ("heisei", 31)
#guard (let f := facts .japanese 2019 6 12; (f.era, f.eraYear)) == ("reiwa", 1)
#guard (let f := facts .japanese 1872 12 31; (f.era, f.eraYear)) == ("ce", 1872)
#guard (let f := facts .japanese 1873 1 1; (f.era, f.eraYear)) == ("meiji", 6)
#guard (facts .buddhist 2021 1 1).year == 2564
#guard (let f := facts .roc 1911 1 1; (f.year, f.era, f.eraYear)) == (0, "broc", 1)
-- 2021-09-11 is Coptic 1 Thout 1738 and Ethiopic 1 Meskerem 2014
#guard (let f := facts .coptic 2021 9 11; (f.year, f.month, f.day)) == (1738, 1, 1)
#guard (let f := facts .ethiopic 2021 9 11; (f.year, f.month, f.day)) == (2014, 1, 1)
#guard (facts .ethioaa 2021 9 11).year == 7514
-- 2022-03-22 is Saka 1 Chaitra 1944
#guard (let f := facts .indian 2022 3 22; (f.year, f.month, f.day)) == (1944, 1, 1)
-- 2023-07-19 is 1 Muharram 1445 (civil); 2025-03-21 is 1 Farvardin 1404
#guard (let f := facts .islamicCivil 2023 7 19; (f.year, f.month, f.day)) == (1445, 1, 1)
-- Umm al-Qura: 1 Ramadan 1445 was 2024-03-11, 1 Muharram 1446 was 2024-07-07
#guard (let f := facts .islamicUmalqura 2024 3 11; (f.year, f.month, f.day)) == (1445, 9, 1)
#guard (let f := facts .islamicUmalqura 2024 7 7; (f.year, f.month, f.day)) == (1446, 1, 1)
#guard (let f := facts .persian 2025 3 21; (f.year, f.month, f.day)) == (1404, 1, 1)
-- 2023-09-16 is 1 Tishri 5784; 2024 (5784) is a leap year: 2024-03-11 is 1 Adar II = M06
#guard (let f := facts .hebrew 2023 9 16; (f.year, f.month, f.day)) == (5784, 1, 1)
#guard (let f := facts .hebrew 2024 3 11; (f.monthCode, f.month, f.day)) == ("M06", 7, 1)
#guard (let f := facts .hebrew 2024 2 10; (f.monthCode, f.month, f.day)) == ("M05L", 6, 1)
#guard (facts .hebrew 2023 9 16).monthsInYear == 13
-- round trips over many days of every calendar
#guard all.all fun c => (List.range 400).all fun k =>
  let rd := 700000 + 97 * (k : Int)
  let (y, m, d) := fromRd c rd
  toRd c y m d == rd && 1 ≤ m && m ≤ monthsInYear c y && 1 ≤ d && d ≤ daysInMonth c y m
#guard (dateAdd .japanese 2018 3 15 1 0 0 0 true).toOption == some (2019, 3, 15)
#guard (dateFromFields .japanese { era := some "heisei", eraYear := some 31, monthCode := some "M04", day := some 15 } true).toOption == some (2019, 4, 15)
#guard dateUntil .gregory (1997, 12, 1) (2001, 6, 18) 0 == (3, 6, 0, 17)
-- 2023-03-22 is the first day of the leap second month of 4720 (M02L)
#guard (let f := facts .chinese 2023 3 22; (f.year, f.month, f.monthCode, f.day, f.monthsInYear)) == (2023, 3, "M02L", 1, 13)
#guard (let f := facts .chinese 2024 2 10; (f.year, f.month, f.monthCode, f.day)) == (2024, 1, "M01", 1)
#guard (dateAdd .chinese 2023 2 20 0 1 0 0 true).toOption == some (2023, 3, 22)

end L4Factoidal.Temporal.Calendar
