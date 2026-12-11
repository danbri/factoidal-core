import EVMCleanroom.MPTPathStore
import EVMCleanroom.SparseReplace

/-! Ordered existing-leaf replacement. The next write always selects from
the current commitment, never from a caller's old root. Local witness errors
are not consensus-invalid verdicts. No block-transition claim. -/
namespace EVMCleanroom.SparseSequence

structure Write where
  key : Array UInt8
  old : Array UInt8
  value : Array UInt8

structure State (a : Keccak.Acceptance) where
  root : Array UInt8
  store : MPTPathStore.Store a

structure StepResult (a : Keccak.Acceptance) (s : State a) (w : Write) where
  next : State a
  oldProof : Array (Array UInt8)
  newProof : Array (Array UInt8)
  oldChecked : MPT.lookup a s.root w.key oldProof = .ok (some w.old)
  newChecked : MPT.lookup a next.root w.key newProof = .ok (some w.value)

def step (a : Keccak.Acceptance) (s : State a) (w : Write) :
    Except SparseReplace.Error (StepResult a s w) := do
  let selected ← SparseReplace.fromMPT (MPTPathStore.select a s.store s.root w.key)
  let projected ← SparseReplace.replace a s.root w.key w.old w.value selected.proof
  let store ← SparseReplace.fromMPT (MPTPathStore.extend a s.store projected.projection.nodes)
  return {
    next := { root := projected.projection.root, store }
    oldProof := selected.proof
    newProof := projected.projection.nodes
    oldChecked := projected.oldChecked
    newChecked := projected.newChecked }

structure Result (a : Keccak.Acceptance) where
  current : State a
  roots : Array (Array UInt8)

def maxWrites : Nat := 256

def loop (a : Keccak.Acceptance) :
    List Write → Result a → Except SparseReplace.Error (Result a)
  | [], state => .ok state
  | w :: rest, state =>
    match step a state.current w with
    | .error why => .error why
    | .ok out => loop a rest { current := out.next, roots := state.roots.push out.next.root }

def run (a : Keccak.Acceptance) (root : Array UInt8) (bag : Array (Array UInt8))
    (writes : List Write) : Except SparseReplace.Error (Result a) := do
  if writes.length > maxWrites then throw .resourceLimit
  SparseReplace.fromMPT (MPT.preflight root (Array.replicate 32 0) #[])
  let store ← SparseReplace.fromMPT (MPTPathStore.admit a bag)
  loop a writes { current := { root, store }, roots := #[] }

/-- Kind: executable linkage.
Says: each successful step checks old and new values under the respective roots.
Does not say: global canonicality, cryptographic soundness or block semantics. -/
theorem step_checked (a : Keccak.Acceptance) (s : State a) (w : Write)
    (out : StepResult a s w) (_h : step a s w = .ok out) :
    MPT.lookup a s.root w.key out.oldProof = .ok (some w.old) ∧
    MPT.lookup a out.next.root w.key out.newProof = .ok (some w.value) :=
  ⟨out.oldChecked, out.newChecked⟩

/-- Kind: sequence identity.
Says: no remaining writes returns the input state and trace unchanged.
Does not say: the supplied root is canonical. -/
theorem loop_nil (a : Keccak.Acceptance) (s : Result a) :
    loop a [] s = .ok s := rfl

#print axioms step_checked
#print axioms loop_nil

end EVMCleanroom.SparseSequence
