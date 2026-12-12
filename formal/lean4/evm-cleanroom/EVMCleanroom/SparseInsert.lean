import EVMCleanroom.SparseSequence

/-! Fixed-width secure-key insertion into an authenticated absent position.
Only the selected path is opened. The untouched child of a split extension
is retained as its exact encoded reference. Global normalisation is a
precondition on the old trie, not established by path lookup. -/
namespace EVMCleanroom.SparseInsert

open SparseReplace

def common (left right : Array Nat) : Nat → Nat → Nat
  | 0, i => i
  | fuel+1, i =>
    if left[i]? = right[i]? then common left right fuel (i+1) else i

def pack (leaf : Bool) (path : Array Nat) : Array UInt8 := Id.run do
  let flag : Nat := if leaf then 2 else 0
  let odd := path.size % 2
  let start := odd
  let first := if odd = 1 then (flag+1)*16 + path[0]?.getD 0 else flag*16
  let mut out := #[UInt8.ofNat first]
  for i in [:(path.size-start)/2] do
    let j := start + 2*i
    out := out.push (UInt8.ofNat ((path[j]?.getD 0)*16 + path[j+1]?.getD 0))
  return out

def leafBytes (path : Array Nat) (value : Array UInt8) : Except Error (Array UInt8) :=
  encodeFields #[encodeBytes (pack true path), encodeBytes value]

def extensionBytes (path : Array Nat) (child : Array UInt8) : Except Error (Array UInt8) :=
  encodeFields #[encodeBytes (pack false path), child]

/-- Split an existing leaf or extension at a genuine divergence. The second
field is the original encoded value or reference. No old child is resolved. -/
def splitAtDivergence (a : Keccak.Acceptance) (isLeaf : Bool)
    (oldPath key : Array Nat) (oldField value : Array UInt8) :
    Except Error Rebuilt := do
  let n := common oldPath key (min oldPath.size key.size) 0
  if n ≥ oldPath.size || n ≥ key.size then throw (.internal "split-prefix")
  let oldIndex := oldPath[n]?.getD 16
  let newIndex := key[n]?.getD 16
  if oldIndex ≥ 16 || newIndex ≥ 16 || oldIndex = newIndex then
    throw (.internal "split-index")
  let oldTail := oldPath.extract (n+1) oldPath.size
  let newTail := key.extract (n+1) key.size
  let (oldItem, oldNodes) ←
    if !isLeaf && oldTail.isEmpty then pure (oldField, #[])
    else do
      let oldNode ← encodeFields #[encodeBytes (pack isLeaf oldTail), oldField]
      pure (childItem a oldNode, #[oldNode])
  let newNode ← leafBytes newTail value
  let fields : Array (Array UInt8) := Array.replicate 17 #[0x80]
  let fields := splice (splice fields oldIndex oldItem) newIndex (childItem a newNode)
  let branch ← encodeFields fields
  let nodes := (oldNodes.push newNode).push branch
  if n = 0 then return { encoded := branch, nodes }
  let outer ← extensionBytes (key.extract 0 n) (childItem a branch)
  return { encoded := outer, nodes := nodes.push outer }

def finish (a : Keccak.Acceptance) (state : Rebuilt) (parents : List Parent) :
    Except Error Projection := do
  let rebuilt ← parents.foldlM (liftParent a) state
  return { root := MPT.hashBytes a rebuilt.encoded, nodes := rebuilt.nodes }

/-- At most 65 visits for a 64-nibble key. Rebuild only after authenticated
absence. All recursive calls are tail calls with the decremented fuel. -/
def walk (a : Keccak.Acceptance) (db : MPT.Database a) (value : Array UInt8) :
    Nat → MPT.Reference → Array Nat → List Parent → Except Error Projection
  | 0, _, _, _ => .error .resourceLimit
  | fuel+1, ref, key, parents =>
    match ref with
    | .empty => do
      let leaf ← leafBytes key value
      finish a { encoded := leaf, nodes := #[leaf] } parents
    | _ =>
      match fromMPT (MPT.readHop a db ref key) with
      | .error e => .error e
      | .ok hop =>
        match originalFields hop.checked.bytes with
        | .error e => .error e
        | .ok fields =>
          match hop.action, hop.node with
          | .done none, .leaf path _ => do
            let rebuilt ← splitAtDivergence a true path key (fields[1]?.getD #[]) value
            finish a rebuilt parents
          | .done none, .extension path _ => do
            let rebuilt ← splitAtDivergence a false path key (fields[1]?.getD #[]) value
            finish a rebuilt parents
          | .next child remaining, .extension _ _ =>
            walk a db value fuel child remaining ({ fields, index := 1 } :: parents)
          | .next child remaining, .branch _ _ =>
            walk a db value fuel child remaining ({ fields, index := key[0]?.getD 0 } :: parents)
          | .done (some _), _ => .error (.witness "insertion-key-present")
          | _, _ => .error (.unsupported "non-leaf-secure-terminal")

structure Checked (a : Keccak.Acceptance) (s : SparseSequence.State a) (key value : Array UInt8) where
  next : SparseSequence.State a
  oldProof : Array (Array UInt8)
  newProof : Array (Array UInt8)
  oldChecked : MPT.lookup a s.root key oldProof = .ok none
  newChecked : MPT.lookup a next.root key newProof = .ok (some value)

def insert (a : Keccak.Acceptance) (s : SparseSequence.State a) (key value : Array UInt8) :
    Except Error (Checked a s key value) := do
  if value.isEmpty then throw (.internal "empty-insertion-value")
  if value.size > MPT.maxNodeBytes then throw .resourceLimit
  let old ← fromMPT (MPTPathStore.select a s.store s.root key)
  match ho : MPT.lookup a s.root key old.proof with
  | .ok none =>
    let ref : MPT.Reference := if s.root = MPT.emptyRoot a then .empty else .hash s.root true
    let projected ← walk a s.store.db value MPT.maxSteps ref (MPT.nibbles key) []
    let store ← fromMPT (MPTPathStore.extend a s.store projected.nodes)
    let next : SparseSequence.State a := { root := projected.root, store }
    let new ← fromMPT (MPTPathStore.select a store projected.root key)
    match hn : MPT.lookup a next.root key new.proof with
    | .ok (some observed) =>
      if eq : observed = value then
        have newChecked : MPT.lookup a next.root key new.proof = .ok (some value) := by
          simpa only [eq] using hn
        return { next, oldProof := old.proof, newProof := new.proof, oldChecked := ho, newChecked }
      else throw (.internal "new-insertion-path-mismatch")
    | _ => throw (.internal "new-insertion-path-mismatch")
  | _ => throw (.witness "insertion-key-present")

/-- Kind: executable linkage.
Says: successful insertion checks actual old absence and actual new membership.
Does not say: global trie canonicality, collision resistance or block validity. -/
theorem insert_checked (a : Keccak.Acceptance) (s : SparseSequence.State a)
    (key value : Array UInt8) (out : Checked a s key value)
    (_h : insert a s key value = .ok out) :
    MPT.lookup a s.root key out.oldProof = .ok none ∧
    MPT.lookup a out.next.root key out.newProof = .ok (some value) :=
  ⟨out.oldChecked, out.newChecked⟩

/-- Kind: resource refusal.
Says: traversal with zero fuel refuses explicitly.
Does not say: a resource refusal implies protocol invalidity. -/
theorem walk_zero (a : Keccak.Acceptance) (db : MPT.Database a) (value : Array UInt8)
    (ref : MPT.Reference) (key : Array Nat) (parents : List Parent) :
    walk a db value 0 ref key parents = .error .resourceLimit := rfl

#print axioms insert_checked
#print axioms walk_zero
end EVMCleanroom.SparseInsert
