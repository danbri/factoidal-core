import L4Factoidal.Temporal.Iso

/-!
# Temporal: the Chinese and Korean (Dangi) calendars

The astronomical lunisolar calendar of Reingold and Dershowitz, "Calendrical Calculations"
(chapters 14 and 19): solar longitude (49 periodic terms, aberration, nutation), the n-th new
moon (Meeus's series), ΔT, the winter solstice on or before a day, the new year of a sui, and
the month of a day with its leap mark. The Chinese calendar counts days at Beijing (local mean
time 116°25′E before 1929, UTC+8 after); Dangi at Seoul (the offsets Korea used: 126°58′E local
mean time before 1908, UTC+8:30 to 1912, UTC+9 to 1954-03-21, UTC+8:30 to 1961-08-10, UTC+9
after). The Intl era and monthCode proposal asks for the published tables (PMO for Chinese,
1900 to 2100; KASI for Dangi, 1900 to 2050); this computation agrees with them except where the
tables record a different observation, which the checks below do not cover
(https://github.com/danbri/factoidal-core/issues/1548).

Every search is bounded by a small constant (an estimate moved by a few days or months).
-/

namespace L4Factoidal.Temporal.Lunisolar
open L4Factoidal.Temporal

/-- Days of RD 0 (0000-12-31 ISO) in `Iso.epochDays`. -/
def rdOfIso (y : Int) (m d : Nat) : Int := epochDays y m d + 719163
def isoOfRd (rd : Int) : Int × Nat × Nat := fromEpochDays (rd - 719163)

def deg (x : Float) : Float := x * 3.141592653589793 / 180.0
def sinD (x : Float) : Float := Float.sin (deg x)
def cosD (x : Float) : Float := Float.cos (deg x)
def fmod (x y : Float) : Float := x - y * Float.floor (x / y)

def meanSynodic : Float := 29.530588861
def meanTropical : Float := 365.242189
def j2000 : Float := 730120.5

/-- The ISO year of a moment. -/
def yearOf (t : Float) : Int := (isoOfRd (Float.floor t).toInt64.toInt).1

/-- ΔT, as a fraction of a day (Calendrical Calculations, `ephemeris-correction`). -/
def ephemerisCorrection (t : Float) : Float :=
  let y := yearOf t
  let yf := Float.ofInt y
  if y ≥ 2051 && y ≤ 2150 then
    (-20.0 + 32.0 * ((yf - 1820.0) / 100.0) ^ 2 + 0.5628 * (2150.0 - yf)) / 86400.0
  else if y ≥ 2006 && y ≤ 2050 then
    let x := yf - 2000.0
    (62.92 + 0.32217 * x + 0.005589 * x ^ 2) / 86400.0
  else if y ≥ 1987 && y ≤ 2005 then
    let x := yf - 2000.0
    (63.86 + 0.3345 * x - 0.060374 * x ^ 2 + 0.0017275 * x ^ 3 + 0.000651814 * x ^ 4 + 0.00002373599 * x ^ 5) / 86400.0
  else if y ≥ 1900 && y ≤ 1986 then
    let c := Float.ofInt (rdOfIso y 7 1 - rdOfIso 1900 1 1) / 36525.0
    (-0.00002) + 0.000297 * c + 0.025184 * c ^ 2 - 0.181133 * c ^ 3 + 0.553040 * c ^ 4 - 0.861938 * c ^ 5 + 0.677066 * c ^ 6 - 0.212591 * c ^ 7
  else if y ≥ 1800 && y ≤ 1899 then
    let c := Float.ofInt (rdOfIso y 7 1 - rdOfIso 1900 1 1) / 36525.0
    (-0.000009) + 0.003844 * c + 0.083563 * c ^ 2 + 0.865736 * c ^ 3 + 4.867575 * c ^ 4 + 15.845535 * c ^ 5
      + 31.332267 * c ^ 6 + 38.291999 * c ^ 7 + 28.316289 * c ^ 8 + 11.636204 * c ^ 9 + 2.043794 * c ^ 10
  else if y ≥ 1700 && y ≤ 1799 then
    let x := yf - 1700.0
    (8.118780842 - 0.005092142 * x + 0.003336121 * x ^ 2 - 0.0000266484 * x ^ 3) / 86400.0
  else if y ≥ 1620 && y ≤ 1699 then
    let x := yf - 1600.0
    (196.58333 - 4.0675 * x + 0.0219167 * x ^ 2) / 86400.0
  else
    let x := (yf - 1820.0) / 100.0
    (-20.0 + 32.0 * x ^ 2) / 86400.0

def dynamical (t : Float) : Float := t + ephemerisCorrection t
def universal (t : Float) : Float := t - ephemerisCorrection t
def julianCenturies (t : Float) : Float := (dynamical t - j2000) / 36525.0

def solarX : Array Float := #[403406, 195207, 119433, 112392, 3891, 2819, 1721, 660, 350, 334, 314, 268, 242,
  234, 158, 132, 129, 114, 99, 93, 86, 78, 72, 68, 64, 46, 38, 37, 32, 29, 28, 27, 27, 25, 24, 21, 21, 20, 18,
  17, 14, 13, 13, 13, 12, 10, 10, 10, 10]
def solarY : Array Float := #[270.54861, 340.19128, 63.91854, 331.26220, 317.843, 86.631, 240.052, 310.26,
  247.23, 260.87, 297.82, 343.14, 166.79, 81.53, 3.50, 132.75, 182.95, 162.03, 29.8, 266.4, 249.2, 157.6,
  257.8, 185.1, 69.9, 8.0, 197.1, 250.4, 65.3, 162.7, 341.5, 291.6, 98.5, 146.7, 110.0, 5.2, 342.6, 230.9,
  256.1, 45.3, 242.9, 115.2, 151.8, 285.3, 53.3, 126.6, 205.7, 85.9, 146.1]
def solarZ : Array Float := #[0.9287892, 35999.1376958, 35999.4089666, 35998.7287385, 71998.20261, 71998.4403,
  36000.35726, 71997.4812, 32964.4678, -19.4410, 445267.1117, 45036.8840, 3.1008, 22518.4434, -19.9739,
  65928.9345, 9038.0293, 3034.7684, 33718.148, 3034.448, -2280.773, 29929.992, 31556.493, 149.588, 9037.750,
  107997.405, -4444.176, 151.771, 67555.316, 31556.080, -4561.540, 107996.706, 1221.655, 62894.167, 31437.369,
  14578.298, -31931.757, 34777.243, 1221.999, 62894.511, -4442.039, 107997.909, 119.066, 16859.071, -4.578,
  26895.292, -39.127, 12297.536, 90073.778]

/-- The sun's apparent longitude at universal moment `t`, in degrees. -/
def solarLongitude (t : Float) : Float := Id.run do
  let c := julianCenturies t
  let mut s := 0.0
  for i in [0:solarX.size] do
    s := s + solarX[i]! * sinD (solarY[i]! + solarZ[i]! * c)
  let lambda := 282.7771834 + 36000.76953744 * c + 0.000005729577951308232 * s
  let aberration := 0.0000974 * cosD (177.63 + 35999.01848 * c) - 0.005575
  let a := 124.90 - 1934.134 * c + 0.002063 * c * c
  let b := 201.11 + 72001.5377 * c + 0.00057 * c * c
  let nutation := -0.004778 * sinD a - 0.0003667 * sinD b
  return fmod (lambda + aberration + nutation) 360.0

def moonV : Array Float := #[-0.40720, 0.17241, 0.01608, 0.01039, 0.00739, -0.00514, 0.00208, -0.00111,
  -0.00057, 0.00056, -0.00042, 0.00042, 0.00038, -0.00024, -0.00007, 0.00004, 0.00004, 0.00003, 0.00003,
  -0.00003, 0.00003, -0.00002, -0.00002, 0.00002]
def moonW : Array Float := #[0, 1, 0, 0, 1, 1, 2, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def moonX : Array Float := #[0, 1, 0, 0, -1, 1, 2, 0, 0, 1, 0, 1, 1, -1, 2, 0, 3, 1, 0, 1, -1, -1, 1, 0]
def moonY : Array Float := #[1, 0, 2, 0, 1, 1, 0, 1, 1, 2, 3, 0, 0, 2, 1, 2, 0, 1, 2, 1, 1, 1, 3, 4]
def moonZ : Array Float := #[0, 0, 0, 2, 0, 0, 0, -2, 2, 0, 0, 2, -2, 0, 0, -2, 0, -2, 2, 2, 2, -2, 0, 0]
def addI : Array Float := #[251.88, 251.83, 349.42, 84.66, 141.74, 207.14, 154.84, 34.52, 207.19, 291.34,
  161.72, 239.56, 331.55]
def addJ : Array Float := #[0.016321, 26.641886, 36.412478, 18.206239, 53.303771, 2.453732, 7.306860,
  27.261239, 0.121824, 1.844379, 24.198154, 25.513099, 3.592518]
def addL : Array Float := #[0.000165, 0.000164, 0.000126, 0.000110, 0.000062, 0.000060, 0.000056, 0.000047,
  0.000042, 0.000040, 0.000037, 0.000035, 0.000023]

/-- The moment (universal time) of the `n`-th new moon after the one of 0001-01-11. -/
def nthNewMoon (n : Int) : Float := Id.run do
  let k := Float.ofInt (n - 24724)
  let c := k / 1236.85
  let approx := j2000 + 5.09766 + meanSynodic * 1236.85 * c + 0.00015437 * c ^ 2 - 0.000000150 * c ^ 3 + 0.00000000073 * c ^ 4
  let e := 1.0 - 0.002516 * c - 0.0000074 * c * c
  let solarAnomaly := 2.5534 + 1236.85 * 29.10535670 * c - 0.0000014 * c ^ 2 - 0.00000011 * c ^ 3
  let lunarAnomaly := 201.5643 + 385.81693528 * 1236.85 * c + 0.0107582 * c ^ 2 + 0.00001238 * c ^ 3 - 0.000000058 * c ^ 4
  let moonArgument := 160.7108 + 390.67050284 * 1236.85 * c - 0.0016118 * c ^ 2 - 0.00000227 * c ^ 3 + 0.000000011 * c ^ 4
  let omega := 124.7746 + (-1.56375588) * 1236.85 * c + 0.0020672 * c ^ 2 + 0.00000215 * c ^ 3
  let mut correction := -0.00017 * sinD omega
  for i in [0:moonV.size] do
    correction := correction + moonV[i]! * e ^ moonW[i]! *
      sinD (moonX[i]! * solarAnomaly + moonY[i]! * lunarAnomaly + moonZ[i]! * moonArgument)
  let extra := 0.000325 * sinD (299.77 + 132.8475848 * c - 0.009173 * c * c)
  let mut additional := 0.0
  for i in [0:addI.size] do
    additional := additional + addL[i]! * sinD (addI[i]! + addJ[i]! * k)
  return universal (approx + correction + extra + additional)

/-- The index of the last new moon before moment `t`. -/
def newMoonIndexBefore (t : Float) : Int := Id.run do
  let t0 := nthNewMoon 0
  let mut n : Int := (Float.floor ((t - t0) / meanSynodic)).toInt64.toInt
  for _ in [0:4] do
    if nthNewMoon n ≥ t then n := n - 1
  for _ in [0:4] do
    if nthNewMoon (n + 1) < t then n := n + 1
  return n

def newMoonBefore (t : Float) : Float := nthNewMoon (newMoonIndexBefore t)
def newMoonAtOrAfter (t : Float) : Float := nthNewMoon (newMoonIndexBefore t + 1)

/-- Which calendar: its location's offset from UTC, in days, on day `rd`. -/
inductive Kind where
  | chinese | dangi
  deriving BEq, Inhabited, Repr

def zoneDays (k : Kind) (rd : Int) : Float :=
  match k with
  | .chinese => if rd < rdOfIso 1929 1 1 then (1397.0 / 180.0) / 24.0 else 8.0 / 24.0
  | .dangi =>
    if rd < rdOfIso 1908 4 1 then (126.0 + 58.0 / 60.0) / 360.0
    else if rd < rdOfIso 1912 1 1 then 8.5 / 24.0
    else if rd < rdOfIso 1954 3 21 then 9.0 / 24.0
    else if rd < rdOfIso 1961 8 10 then 8.5 / 24.0
    else 9.0 / 24.0

/-- Universal time of the local midnight that starts day `rd`. -/
def midnight (k : Kind) (rd : Int) : Float := Float.ofInt rd - zoneDays k rd

/-- The local day of universal moment `t`. -/
def localDay (k : Kind) (t : Float) : Int :=
  let d0 := (Float.floor t).toInt64.toInt
  (Float.floor (t + zoneDays k d0)).toInt64.toInt

def currentMajorSolarTerm (k : Kind) (rd : Int) : Int :=
  let s := solarLongitude (midnight k rd)
  let t := 2 + (Float.floor (s / 30.0)).toInt64.toInt
  ((t - 1) % 12) + 1

/-- The winter solstice on or before day `rd` (the first day whose next midnight is past it). -/
def winterSolsticeOnOrBefore (k : Kind) (rd : Int) : Int := Id.run do
  let tee := midnight k (rd + 1)
  let rate := meanTropical / 360.0
  let tau := tee - rate * fmod (solarLongitude tee - 270.0) 360.0
  let delta := fmod (solarLongitude tau - 270.0 + 180.0) 360.0 - 180.0
  let approx := min tee (tau - rate * delta)
  let mut day := (Float.floor approx).toInt64.toInt - 1
  for _ in [0:8] do
    if 270.0 < solarLongitude (midnight k (day + 1)) && solarLongitude (midnight k (day + 1)) < 300.0 then break
    day := day + 1
  return day

def newMoonOnOrAfter (k : Kind) (rd : Int) : Int := localDay k (newMoonAtOrAfter (midnight k rd))
def newMoonBeforeDay (k : Kind) (rd : Int) : Int := localDay k (newMoonBefore (midnight k rd))

def noMajorSolarTerm (k : Kind) (rd : Int) : Bool :=
  currentMajorSolarTerm k rd == currentMajorSolarTerm k (newMoonOnOrAfter k (rd + 1))

/-- A month that starts on day `m` follows a leap month since the month that starts on `m0`. -/
def priorLeapMonth (k : Kind) (m0 m : Int) : Bool := Id.run do
  let mut x := m
  for _ in [0:14] do
    if x < m0 then return false
    if noMajorSolarTerm k x then return true
    x := newMoonBeforeDay k x
  return false

/-- The new year of the sui (solstice year) that holds day `rd`. -/
def newYearInSui (k : Kind) (rd : Int) : Int :=
  let s1 := winterSolsticeOnOrBefore k rd
  let s2 := winterSolsticeOnOrBefore k (s1 + 370)
  let m12 := newMoonOnOrAfter k (s1 + 1)
  let m13 := newMoonOnOrAfter k (m12 + 1)
  let nextM11 := newMoonBeforeDay k (s2 + 1)
  if Float.round (Float.ofInt (nextM11 - m12) / meanSynodic) == 12.0 &&
      (noMajorSolarTerm k m12 || noMajorSolarTerm k m13) then newMoonOnOrAfter k (m13 + 1)
  else m13

/-- The new year on or before day `rd`. -/
def newYearOnOrBefore (k : Kind) (rd : Int) : Int :=
  let ny := newYearInSui k rd
  if rd ≥ ny then ny else newYearInSui k (rd - 180)

/-- The month number (1 to 12) of the month that starts on day `m`, and whether it is a leap month. -/
def monthOf (k : Kind) (m : Int) : Nat × Bool :=
  let s1 := winterSolsticeOnOrBefore k m
  let s2 := winterSolsticeOnOrBefore k (s1 + 370)
  let m12 := newMoonOnOrAfter k (s1 + 1)
  let nextM11 := newMoonBeforeDay k (s2 + 1)
  let leapYear := Float.round (Float.ofInt (nextM11 - m12) / meanSynodic) == 12.0
  let n : Int := (Float.round (Float.ofInt (m - m12) / meanSynodic)).toInt64.toInt
  let n := n - (if leapYear && priorLeapMonth k m12 m then 1 else 0)
  let month := ((n - 1) % 12) + 1
  let leap := leapYear && noMajorSolarTerm k m && !priorLeapMonth k m12 (newMoonBeforeDay k m)
  (month.toNat, leap)

/-- The new year of the year whose arithmetic number is `y` (it falls in ISO year `y`). -/
def yearStart (k : Kind) (y : Int) : Int := newYearOnOrBefore k (rdOfIso y 7 1)

/-- The months of year `y`: the first day of each, and its month code. -/
def months (k : Kind) (y : Int) : Array (Int × Nat × Bool) := Id.run do
  let ny := yearStart k y
  let next := yearStart k (y + 1)
  let mut out : Array (Int × Nat × Bool) := #[]
  let mut m := ny
  for _ in [0:14] do
    if m ≥ next then break
    out := out.push (m, monthOf k m)
    m := newMoonOnOrAfter k (m + 1)
  return out

/-! ## Checks: published new years and leap months -/

#guard (isoOfRd (yearStart .chinese 2023)) == (2023, 1, 22)
#guard (isoOfRd (yearStart .chinese 2024)) == (2024, 2, 10)
#guard (isoOfRd (yearStart .chinese 2025)) == (2025, 1, 29)
#guard (isoOfRd (yearStart .chinese 2020)) == (2020, 1, 25)
#guard (isoOfRd (yearStart .chinese 1985)) == (1985, 2, 20)
#guard (isoOfRd (yearStart .chinese 2033)) == (2033, 1, 31)
#guard ((months .chinese 2023).map (·.2)).toList.filter (·.2) == [(2, true)]
#guard ((months .chinese 2020).map (·.2)).toList.filter (·.2) == [(4, true)]
#guard ((months .chinese 2025).map (·.2)).toList.filter (·.2) == [(6, true)]
#guard ((months .chinese 2033).map (·.2)).toList.filter (·.2) == [(11, true)]
#guard (months .chinese 2024).size == 12

end L4Factoidal.Temporal.Lunisolar
