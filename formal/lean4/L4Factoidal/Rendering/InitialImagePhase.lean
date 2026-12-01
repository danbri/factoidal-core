/-! Initial image phase for a normal Foafnaut window.

The document inspection supplies the ordered image requests. The existing
script plan supplies whether startup creates a script or form-input session.
Styles and their imports are resolved before this decision.
-/

namespace L4Factoidal.Rendering.InitialImagePhase

inductive Output
  | normalWindow
  | completeScene
  deriving DecidableEq, Repr

/-- The engine session and the navigation generation that own a document. -/
structure Owner where
  session : Nat
  navigation : Nat
  deriving DecidableEq, Repr

/-- A nonempty effect to release after this document's first scene. -/
structure Deferred (Request : Type) where
  owner : Owner
  first : Request
  rest : List Request
  deriving DecidableEq, Repr

def Deferred.requests (phase : Deferred Request) : List Request :=
  phase.first :: phase.rest

/-- Return a deferred-image effect only for a normal window without declared
scripts or a startup session. An absent effect keeps the existing initial
resource path. In particular, form-only startup retains its full layout. -/
def plan (output : Output) (scripts : Nat) (startsSession : Bool)
    (owner : Owner) (images : List Request) : Option (Deferred Request) :=
  match output, scripts, startsSession, images with
  | .normalWindow, 0, false, first :: rest => some ⟨owner, first, rest⟩
  | _, _, _, _ => none

/-- Release and adoption use the same owner check. A different session or
navigation generation cannot use the effect. -/
def Deferred.belongsTo (phase : Deferred Request) (current : Owner) : Bool :=
  decide (phase.owner = current)

@[simp] theorem plan_empty (output : Output) (scripts : Nat) (startsSession : Bool)
    (owner : Owner) : plan output scripts startsSession owner ([] : List Request) = none := by
  cases output <;> cases scripts <;> cases startsSession <;> rfl

@[simp] theorem plan_complete (scripts : Nat) (startsSession : Bool)
    (owner : Owner) (images : List Request) :
    plan .completeScene scripts startsSession owner images = none := rfl

@[simp] theorem plan_scripted (output : Output) (scripts : Nat) (startsSession : Bool)
    (owner : Owner) (images : List Request) :
    plan output (scripts + 1) startsSession owner images = none := by
  cases output <;> rfl

@[simp] theorem plan_session (output : Output) (scripts : Nat)
    (owner : Owner) (images : List Request) :
    plan output scripts true owner images = none := by
  cases output <;> cases scripts <;> rfl

theorem plan_some (effect : Deferred Request)
    (h : plan output scripts startsSession owner images = some effect) :
    output = .normalWindow ∧ scripts = 0 ∧ startsSession = false ∧
      effect.owner = owner ∧ effect.requests = images := by
  cases output <;> cases scripts <;> cases startsSession <;> cases images <;>
    simp_all [plan, Deferred.requests]
  subst effect
  simp

theorem belongsTo_iff (effect : Deferred Request) (current : Owner) :
    effect.belongsTo current = true ↔ effect.owner = current := by
  simp [Deferred.belongsTo]

#guard (plan .normalWindow 0 false ⟨7, 3⟩ ["first", "second"]).map Deferred.requests ==
  some ["first", "second"]
#guard (plan .normalWindow 0 true ⟨7, 3⟩ ["first"]).isNone
#guard !(Deferred.belongsTo (⟨⟨7, 3⟩, "first", []⟩ : Deferred String) ⟨7, 4⟩)
#guard !(Deferred.belongsTo (⟨⟨7, 3⟩, "first", []⟩ : Deferred String) ⟨8, 3⟩)

end L4Factoidal.Rendering.InitialImagePhase
