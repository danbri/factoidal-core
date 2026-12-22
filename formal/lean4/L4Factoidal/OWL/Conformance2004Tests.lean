import L4Factoidal.OWL.Conformance2004

/-! Controls for the 2004 conformance obligations, relative to supplied
interpretation relations. Bool and Unit provide small abstract carriers.
They do not purport to implement the OWL interpretation conditions. -/
namespace L4Factoidal.OWL.Conformance.OWL2004.Tests

private def web : Web Bool where
  imports x u := if x then u = "urn:root" else u = "urn:child"
  retrieve u := if u = "urn:root" then some false
    else if u = "urn:child" then some true else none

private def doc : Syntax Unit Bool Unit where
  web := web
  rdfXml _ := some false
  form K _ := K true
  separated _ := True
  dl _ := True
  liteRestrictions _ := True
  corresponds _ _ := True

private theorem child : web.Closure false true := .step .here (u := "urn:child") rfl rfl

example : web.Closure false false := .step child (u := "urn:root") rfl rfl

private theorem lite : doc.IsLite () := ⟨(),⟨trivial,trivial,false,rfl,child⟩,trivial⟩

example : doc.Correct () .lite := lite
example : ¬ doc.Correct () .dl := fun h => h.2 lite
example : ¬ doc.Correct () .full := fun h => h.2 (doc.lite_dl () lite)
example : ¬ doc.Correct () .other := fun h => h ⟨false,rfl⟩
example : ¬ doc.inLanguage () .rl := id
example : ({ doc with rdfXml := fun _ => none } : Syntax Unit Bool Unit).Correct () .other := by
  rintro ⟨_,h⟩
  cases h

-- The abstract relation has a witness. Satisfying the root alone
-- cannot witness Full consistency as the imported graph also matters.
private def rel : Semantics Bool Unit Unit Unit Unit where
  direct _ _ := True
  full _ _ := True
  satisfies _ _ := True
  satisfiesGraph _ b := b = false
  supports _ := Required .dl

private theorem ok : Consistent doc rel () () .direct := ⟨(),(),trivial,trivial,trivial,trivial⟩

example : ¬ Consistent doc rel () () .rdfCompatible := by
  rw [full_iff]
  rintro ⟨_,g,_,read,sat⟩
  have : false = g := Option.some.inj read
  subst g
  exact (show true ≠ false by decide) (sat _ child)

-- The unextended two-datatype map is permitted for DL, insufficient for Full.
private def partialChecker : Checker Unit where
  accepts _ := True
  advertised := Required .dl
  theory := .direct
  result _ _ := .unknown

private theorem dl : Conforms doc rel () partialChecker .dl :=
  ⟨rfl,fun _ => id,fun _ => Iff.rfl,fun _ _ => trivial,fun _ _ _ => trivial,fun e => nomatch e⟩

example : Conforms doc rel () partialChecker .lite := dl_is_lite _ _ _ _ dl

example (c : Checker Unit) : ¬ Conforms doc rel () c .full := by
  intro h
  have missing := h.support _ (.inr (.inr ⟨rfl,rfl⟩))
  exact absurd missing (by change ¬ Required .dl _; simp +decide [Required])

example : ¬ Conforms doc rel () partialChecker .completeLite := by
  intro h
  obtain ⟨n,k,enough⟩ := h.complete rfl () lite
  exact enough ⟨n,k,False⟩ (Nat.le_refl n) (Nat.le_refl k) id rfl

private def limited : Checker Unit :=
  { partialChecker with result := fun _ r => if r.cpu = 0 then .unknown else .consistent }

-- The recommended avoidance of Unknown remains distinct from completeness.
theorem limited_complete : Conforms doc rel () limited .completeLite where
  declared := rfl
  support := by
    rintro u (h | h | ⟨e,_⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · cases e
  reports _ := Iff.rfl
  accepts _ _ := trivial
  sound _ _ r := by
    change Response.Sound _ (if r.cpu = 0 then .unknown else .consistent)
    split
    · exact trivial
    · exact ok
  complete _ _ _ := by
    refine ⟨1,0,?_⟩
    intro r h _ _
    simp [limited, Nat.ne_of_gt (show 0 < r.cpu from h)]

example (warning : Unit → Run → Prop) : ¬ Recommendations doc limited .completeLite warning :=
  fun h => (h () lite ⟨0,0,False⟩).2 rfl

#print axioms limited_complete
end L4Factoidal.OWL.Conformance.OWL2004.Tests
