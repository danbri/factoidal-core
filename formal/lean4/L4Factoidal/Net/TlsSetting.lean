/-! Browser TLS provider admission. Hosts supply availability as a capability.
The selected provider cannot change at this boundary, including on refusal. -/

namespace L4Factoidal.Net.TlsSetting

inductive Provider where
  | nativeRustls
  | wasmRustls
  | platformTls
  | leanTls
  | leanTlsLibrary
  deriving DecidableEq, Repr

def Provider.id : Provider → String
  | .nativeRustls => "1a"
  | .wasmRustls => "1b"
  | .platformTls => "2"
  | .leanTls => "3a"
  | .leanTlsLibrary => "3b"

private def providers : List Provider :=
  [.nativeRustls, .wasmRustls, .platformTls, .leanTls, .leanTlsLibrary]

def Provider.parse (id : String) : Option Provider :=
  providers.find? (fun candidate => candidate.id == id)

def Provider.experimental : Provider → Bool
  | .leanTls | .leanTlsLibrary => true
  | _ => false

/-- Provider implementations need an explicit capability report. -/
structure Availability where
  nativeRustls : Bool := false
  wasmRustls : Bool := false
  platformTls : Bool := false
  leanTls : Bool := false
  leanTlsLibrary : Bool := false

def Availability.supports (a : Availability) : Provider → Bool
  | .nativeRustls => a.nativeRustls
  | .wasmRustls => a.wasmRustls
  | .platformTls => a.platformTls
  | .leanTls => a.leanTls
  | .leanTlsLibrary => a.leanTlsLibrary

inductive Refusal where
  | unknownProvider
  | unavailable (provider : Provider)
  | confirmationRequired (provider : Provider)
  deriving DecidableEq, Repr

def confirmText : String := "follyfollyfolly"

def accepts (text : String) : Bool :=
  text == confirmText

private def select (a : Availability) (provider : Provider) (text : String) :
    Except Refusal Provider :=
  if !a.supports provider then .error (.unavailable provider)
  else if provider.experimental && !accepts text then .error (.confirmationRequired provider)
  else .ok provider

/-- Admit the requested Settings provider, or return the reason it was refused. -/
def selectId (a : Availability) (id text : String) : Except Refusal Provider :=
  match Provider.parse id with
  | none => .error .unknownProvider
  | some provider => select a provider text

def selectDefault (a : Availability) : Except Refusal Provider :=
  select a .nativeRustls ""

/-- Kind: security theorem. Says: the confirmation accepts exactly the prescribed
text. Does not say: that the confirmation makes a TLS implementation safe. -/
theorem accepts_iff (text : String) : accepts text = true ↔ text = confirmText := by
  simp [accepts]

/-- Kind: invariant. Says: a parsed identifier is the selected provider's exact
identifier. Does not say: that its implementation is available. -/
theorem Provider.parse_exact {id : String} {provider : Provider}
    (h : Provider.parse id = some provider) : id = provider.id := by
  unfold Provider.parse at h
  have matched := List.find?_some h
  exact (beq_iff_eq.mp matched).symm

/-- Kind: invariant. Says: every provider's identifier parses back to that
provider. Does not say: that parsing authorises the provider. -/
theorem Provider.parse_id (provider : Provider) : Provider.parse provider.id = some provider := by
  cases provider <;> decide

/-- Kind: invariant. Says: a successful typed selection returns the requested
provider after testing availability and any exact confirmation. Does not say:
where the capabilities or confirmation came from. -/
private theorem select_ok_iff (a : Availability) (requested selected : Provider) (text : String) :
    select a requested text = .ok selected ↔
      requested = selected ∧ a.supports requested = true ∧
        (requested.experimental = true → text = confirmText) := by
  by_cases hText : text = confirmText
  all_goals
    cases hAvailable : a.supports requested <;> cases hExperimental : requested.experimental <;>
      simp [select, accepts, hText, hAvailable, hExperimental]

/-- Kind: security theorem. Says: admission returns exactly the requested
provider, requires its availability, and requires the exact confirmation for
an experimental provider. Does not say: that the reported capabilities are
accurate or that a caller uses only this result. -/
theorem selectId_ok_iff (a : Availability) (id text : String) (provider : Provider) :
    selectId a id text = .ok provider ↔
      id = provider.id ∧ a.supports provider = true ∧
        (provider.experimental = true → text = confirmText) := by
  constructor
  · intro h
    unfold selectId at h
    split at h
    · simp at h
    · rename_i requested hParsed
      obtain ⟨rfl, hAvailable, hConfirm⟩ := (select_ok_iff a requested provider text).mp h
      exact ⟨Provider.parse_exact hParsed, hAvailable, hConfirm⟩
  · rintro ⟨rfl, hAvailable, hConfirm⟩
    simp only [selectId, Provider.parse_id]
    exact (select_ok_iff a provider provider text).mpr ⟨rfl, hAvailable, hConfirm⟩

/-- Kind: security theorem. Says: 3a succeeds only with an available Lean
TLS provider and the exact opt-in. Does not say: that Lean TLS is enabled. -/
theorem select_leanTls_iff (a : Availability) (text : String) :
    selectId a "3a" text = .ok .leanTls ↔ a.leanTls = true ∧ text = confirmText := by
  simpa [Provider.id, Availability.supports, Provider.experimental] using
    selectId_ok_iff a "3a" text .leanTls

/-- Kind: security theorem. Says: 3b succeeds only with an available LeanTLS
provider and the exact opt-in. Does not say: that LeanTLS is enabled. -/
theorem select_leanTlsLibrary_iff (a : Availability) (text : String) :
    selectId a "3b" text = .ok .leanTlsLibrary ↔
      a.leanTlsLibrary = true ∧ text = confirmText := by
  simpa [Provider.id, Availability.supports, Provider.experimental] using
    selectId_ok_iff a "3b" text .leanTlsLibrary

/-- Kind: security theorem. Says: the default either selects native Rustls or
refuses it as unavailable. Does not say: that a deployment has native Rustls. -/
theorem selectDefault_eq (a : Availability) :
    selectDefault a =
      if a.nativeRustls then .ok .nativeRustls else .error (.unavailable .nativeRustls) := by
  cases h : a.nativeRustls <;> simp [selectDefault, select, Availability.supports,
    Provider.experimental, h]

#print axioms accepts_iff
#print axioms Provider.parse_exact
#print axioms Provider.parse_id
#print axioms selectId_ok_iff
#print axioms select_leanTls_iff
#print axioms select_leanTlsLibrary_iff
#print axioms selectDefault_eq

private def sameAdmission (actual expected : Except Refusal Provider) : Bool :=
  match actual, expected with
  | .ok left, .ok right => decide (left = right)
  | .error left, .error right => decide (left = right)
  | _, _ => false

private def experimentalAvailable : Availability := { leanTls := true, leanTlsLibrary := true }

#guard sameAdmission (selectDefault {}) (.error (.unavailable .nativeRustls))
#guard sameAdmission (selectDefault { nativeRustls := true }) (.ok .nativeRustls)
#guard sameAdmission (selectDefault experimentalAvailable) (.error (.unavailable .nativeRustls))
#guard sameAdmission (selectId {} "1b" "") (.error (.unavailable .wasmRustls))
#guard sameAdmission (selectId { wasmRustls := true } "1b" "") (.ok .wasmRustls)
#guard sameAdmission (selectId { platformTls := true } "2" "") (.ok .platformTls)
#guard sameAdmission (selectId experimentalAvailable "3a" "follyfollyfolly") (.ok .leanTls)
#guard sameAdmission (selectId experimentalAvailable "3b" "follyfollyfolly") (.ok .leanTlsLibrary)
#guard sameAdmission (selectId {} "3a" "follyfollyfolly") (.error (.unavailable .leanTls))
#guard sameAdmission (selectId experimentalAvailable "3a" "FOLLYFOLLYFOLLY") (.error (.confirmationRequired .leanTls))
#guard sameAdmission (selectId experimentalAvailable "3b" "follyfollyfolly ") (.error (.confirmationRequired .leanTlsLibrary))
#guard sameAdmission (selectId experimentalAvailable "3b" " follyfollyfolly") (.error (.confirmationRequired .leanTlsLibrary))
#guard sameAdmission (selectId experimentalAvailable "3a" "follyfolly") (.error (.confirmationRequired .leanTls))
#guard sameAdmission (selectId experimentalAvailable "3a" "") (.error (.confirmationRequired .leanTls))
#guard sameAdmission (selectId experimentalAvailable "3A" "follyfollyfolly") (.error .unknownProvider)

end L4Factoidal.Net.TlsSetting
