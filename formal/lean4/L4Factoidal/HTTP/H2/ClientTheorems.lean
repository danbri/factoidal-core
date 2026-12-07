import L4Factoidal.HTTP.H2.Client

/-!
# HTTP/2 client theorems (RFC 9113)

Theorems about the functions that the client of `Client.lean` calls, in Lean core:
flow control (§5.2, §6.9), the frame size of request DATA (§4.2), the response
field rules (§8.2, §8.3), and the stream identifier of the request (§5.1.1).
Tracking: https://github.com/danbri/factoidal-core/issues/1330.
-/

namespace L4Factoidal.HTTP.H2.Client

open L4Factoidal.HTTP.H2

/-! ## Flow control -/

/-- Kind: invariant. Says: a send window that `Flow.credit` gives back is at most
2^31-1. Does not say: that the window is not negative (§6.9.2 allows a negative
send window after a smaller SETTINGS_INITIAL_WINDOW_SIZE). -/
theorem credit_le_max (w : Int) (inc : Nat) (w' : Int) (h : Flow.credit w inc = some w') :
    w' ≤ maxWindow := by
  unfold Flow.credit at h; split at h <;> simp_all <;> omega

/-- Kind: refusal. Says: a WINDOW_UPDATE that would take a send window past
2^31-1 is refused (the client then sends FLOW_CONTROL_ERROR, §6.9.1), and one
that does not is admitted. Does not say: which error frame the client sends. -/
theorem credit_none_iff (w : Int) (inc : Nat) :
    Flow.credit w inc = none ↔ w + inc > maxWindow := by
  unfold Flow.credit; split <;> simp_all

/-- Kind: invariant. Says: a window resized by SETTINGS is at most 2^31-1, and an
increase past it is refused. Does not say: that the result is not negative. -/
theorem resize_le_max (w : Int) (old new : Nat) (w' : Int) (h : Flow.resize w old new = some w') :
    w' ≤ maxWindow := by
  unfold Flow.resize at h; split at h <;> simp_all <;> omega

theorem resize_none_iff (w : Int) (old new : Nat) :
    Flow.resize w old new = none ↔ w + new - old > maxWindow := by
  unfold Flow.resize; split <;> simp_all

/-- Kind: invariant. Says: the DATA octets that may leave are at most the pending
octets and at most one frame (`maxFrame`, the peer's SETTINGS_MAX_FRAME_SIZE).
Does not say: that the peer's setting is valid; `Frame.decodePayload` checks that. -/
theorem sendable_le (p f : Nat) (c s : Int) :
    Flow.sendable p f c s ≤ p ∧ Flow.sendable p f c s ≤ f := by
  unfold Flow.sendable; dsimp only; split <;> omega

/-- Kind: invariant. Says: DATA is never sent beyond a send window: the octets
that may leave are at most each window, so both windows stay at 0 or more after
they are charged. Does not say: that a window is not negative before the step. -/
theorem sendable_within_windows (p f : Nat) (c s : Int) :
    (Flow.sendable p f c s : Int) ≤ max c 0 ∧ (Flow.sendable p f c s : Int) ≤ max s 0 := by
  unfold Flow.sendable; dsimp only; split <;> omega

theorem sendable_charge_nonneg (p f : Nat) (c s : Int) (hn : Flow.sendable p f c s ≠ 0) :
    0 ≤ c - Flow.sendable p f c s ∧ 0 ≤ s - Flow.sendable p f c s := by
  unfold Flow.sendable at hn ⊢; dsimp only at hn ⊢
  by_cases hr : min c s ≤ 0 <;> simp only [hr, if_true, if_false] at hn ⊢ <;> omega

/-- Kind: invariant. Says: a receive window charged by DATA stays between 0 and its
old value, and DATA longer than the window is refused (FLOW_CONTROL_ERROR).
Does not say: when the client gives the window back. -/
theorem charge_some (w len w' : Nat) (h : Flow.charge w len = some w') :
    w' ≤ w ∧ w' + len = w := by
  unfold Flow.charge at h; split at h <;> simp_all <;> omega

theorem charge_none_iff (w len : Nat) : Flow.charge w len = none ↔ len > w := by
  unfold Flow.charge; split <;> simp_all

/-! ## Response fields (§8.2, §8.3) -/

/-- What `checkFields` accepts: every name lowercase; every regular field not
connection-specific; once a regular field is seen, no pseudo-header field. -/
def FieldsOk : Bool → List HPACK.Field → Prop
  | _, [] => True
  | regular, (name, _) :: rest =>
    isLowercaseName name = true ∧
    (isPseudo name = true → regular = false ∧ FieldsOk false rest) ∧
    (isPseudo name = false → connectionSpecific (textOf name) = false ∧ FieldsOk true rest)

theorem checkFields_ok : ∀ (fields : List HPACK.Field) (status : Option Nat) (regular : Bool)
    (out : Array (String × String)) (r : Nat × Array (String × String)),
    checkFields status regular fields out = .ok r → FieldsOk regular fields
  | [], _, _, _, _, _ => trivial
  | (name, value) :: rest, status, regular, out, r, h => by
    unfold checkFields at h
    split at h
    · simp at h
    rename_i hl
    refine ⟨by simpa using hl, fun hp => ?_, fun hp => ?_⟩
    · simp only [hp, if_true] at h
      split at h
      · simp at h
      rename_i hreg
      split at h; · simp at h
      split at h; · simp at h
      split at h; · simp at h
      exact ⟨by simpa using hreg, checkFields_ok rest _ false out r h⟩
    · simp only [hp, Bool.false_eq_true, if_false] at h
      split at h
      · simp at h
      rename_i hc
      exact ⟨by simpa using hc, checkFields_ok rest _ true _ r h⟩

/-- Kind: refusal. Says: a response header block that the client accepts has only
lowercase field names, no connection-specific field (Connection, Keep-Alive,
Proxy-Connection, Transfer-Encoding, Upgrade), and no pseudo-header field after a
regular field (RFC 9113 §8.2.1, §8.2.2, §8.3). Does not say: that the values are
valid for their fields, or anything about trailers. -/
theorem responseFields_ok (fields : Array HPACK.Field) (r : Nat × Array (String × String))
    (h : responseFields fields = .ok r) : FieldsOk false fields.toList :=
  checkFields_ok _ _ _ _ _ h

/-- Kind: refusal. Says: a block whose first field has an uppercase letter in its
name is refused. Does not say: the error text. -/
theorem responseFields_uppercase (name value : ByteArray) (rest : List HPACK.Field)
    (h : isLowercaseName name = false) :
    ∃ e, responseFields (#[(name, value)] ++ rest.toArray) = .error e := by
  unfold responseFields checkFields
  simp [h]

/-! ## Stream identifiers (§5.1.1) -/

/-- Kind: invariant. Says: the request uses a client-initiated stream: an odd
identifier, greater than 0. Does not say: anything about more than one stream; the
stage 1 client sends one request per connection. -/
theorem requestStream_odd : requestStream % 2 = 1 ∧ requestStream > 0 := by decide

#print axioms credit_le_max
#print axioms credit_none_iff
#print axioms resize_le_max
#print axioms resize_none_iff
#print axioms sendable_le
#print axioms sendable_within_windows
#print axioms sendable_charge_nonneg
#print axioms charge_some
#print axioms charge_none_iff
#print axioms responseFields_ok
#print axioms responseFields_uppercase
#print axioms requestStream_odd

end L4Factoidal.HTTP.H2.Client
