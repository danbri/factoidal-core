import EVMCleanroom.SparseInsert

/-! Fixed-width authenticated deletion. Assume the old trie is globally
canonical. Open the sole surviving neighbour of a compressed branch only
through MPT.resolve; missing neighbour data refuses as a witness error.
Never substitute a guessed leaf or a protocol-invalid verdict. -/
namespace EVMCleanroom.SparseDelete

open SparseReplace

structure RebuiltDelete where
  encoded : Option (Array UInt8)
  nodes : Array (Array UInt8)

def pushNode (s : RebuiltDelete) (encoded : Array UInt8) : RebuiltDelete :=
  { encoded := some encoded, nodes := s.nodes.push encoded }

/-- Prefix a known child, merging compact paths instead of leaving an
extension above an extension or leaf. The branch reference is retained. -/
def prefixChild (a : Keccak.Acceptance) (path bytes : Array UInt8)
    (nibbles : Array Nat) : Except Error (Array UInt8) := do
  let node ← fromMPT (MPT.decodeNode bytes)
  match node with
  | .leaf tail value => SparseInsert.leafBytes (nibbles ++ tail) value
  | .extension tail _ =>
    let fields ← originalFields bytes
    SparseInsert.extensionBytes (nibbles ++ tail) (fields[1]?.getD #[])
  | .branch _ value =>
    if !value.isEmpty then throw (.witness "secure-branch-value")
    SparseInsert.extensionBytes nibbles path

/-- Fold one original authenticated ancestor. The only extra database
lookup is for the surviving child of a branch that becomes unary. -/
def lift (a : Keccak.Acceptance) (db : MPT.Database a) (s : RebuiltDelete)
    (parent : Parent) : Except Error RebuiltDelete := do
  if parent.fields.size = 2 then
    if parent.index != 1 then throw (.internal "delete-extension-index")
    let packed ← fromRLP (CanonicalRLP.decode (parent.fields[0]?.getD #[]))
    if packed.isList then throw (.witness "delete-extension-path")
    let (leaf, path) ← fromMPT (MPT.compactPath packed.payload)
    if leaf || path.isEmpty then throw (.witness "delete-extension-path")
    match s.encoded with
    | none => return s
    | some child =>
      let encoded ← prefixChild a (childItem a child) child path
      return pushNode s encoded
  else if parent.fields.size = 17 then
    if parent.index ≥ 16 then throw (.internal "delete-branch-index")
    if parent.fields[16]?.getD #[] != #[0x80] then
      throw (.witness "secure-branch-value")
    let item := match s.encoded with
      | none => #[0x80]
      | some child => childItem a child
    let fields := splice parent.fields parent.index item
    let live := (List.range 16).filter (fun i => fields[i]?.getD #[] != #[0x80])
    match live with
    | [] => throw (.witness "noncanonical-empty-branch")
    | [i] =>
      -- A canonical original branch has at least two children. The sole
      -- survivor must be an original sibling, not a replacement child.
      if i = parent.index then throw (.witness "noncanonical-unary-branch")
      let raw := fields[i]?.getD #[]
      let ref ← fromMPT (MPT.referenceOf (← fromRLP (CanonicalRLP.decode raw)))
      let neighbour ← fromMPT (MPT.resolve a db ref)
      let encoded ← prefixChild a raw neighbour.bytes #[i]
      return pushNode s encoded
    | _ =>
      let encoded ← encodeFields fields
      return pushNode s encoded
  else throw (.internal "delete-parent-arity")

def finish (a : Keccak.Acceptance) (db : MPT.Database a)
    (parents : List Parent) : Except Error Projection := do
  let rebuilt ← parents.foldlM (lift a db) { encoded := none, nodes := #[] }
  return { root := match rebuilt.encoded with
                   | none => MPT.emptyRoot a
                   | some bytes => MPT.hashBytes a bytes,
           nodes := rebuilt.nodes }

structure Checked (a : Keccak.Acceptance) (s : SparseSequence.State a)
    (key old : Array UInt8) where
  next : SparseSequence.State a
  oldProof : Array (Array UInt8)
  newProof : Array (Array UInt8)
  oldChecked : MPT.lookup a s.root key oldProof = .ok (some old)
  newChecked : MPT.lookup a next.root key newProof = .ok none

def delete (a : Keccak.Acceptance) (s : SparseSequence.State a)
    (key old : Array UInt8) : Except Error (Checked a s key old) := do
  if old.isEmpty then throw (.internal "empty-deletion-value")
  if old.size > MPT.maxNodeBytes then throw .resourceLimit
  let selected ← fromMPT (MPTPathStore.select a s.store s.root key)
  match ho : MPT.lookup a s.root key selected.proof with
  | .ok (some observed) =>
    if eq : observed = old then
      let oldChecked : MPT.lookup a s.root key selected.proof = .ok (some old) := by
        simpa only [eq] using ho
      let path ← collect a s.store.db MPT.maxSteps (.hash s.root true) (MPT.nibbles key) []
      let projected ← finish a s.store.db path.parents
      let store ← fromMPT (MPTPathStore.extend a s.store projected.nodes)
      let next : SparseSequence.State a := { root := projected.root, store }
      let new ← fromMPT (MPTPathStore.select a store next.root key)
      match hn : MPT.lookup a next.root key new.proof with
      | .ok none =>
        return { next, oldProof := selected.proof, newProof := new.proof,
                 oldChecked, newChecked := hn }
      | .error .resourceLimit => throw .resourceLimit
      | _ => throw (.internal "new-deletion-path-mismatch")
    else throw (.witness "old-value-mismatch")
  | .error .resourceLimit => throw .resourceLimit
  | _ => throw (.witness "deletion-key-absent")

/-- Kind: executable linkage. Actual old membership and new absence.
Does not say: global canonicality, hash security or block validity. -/
theorem delete_checked (a : Keccak.Acceptance) (s : SparseSequence.State a)
    (key old : Array UInt8) (out : Checked a s key old)
    (_h : delete a s key old = .ok out) :
    MPT.lookup a s.root key out.oldProof = .ok (some old) ∧
    MPT.lookup a out.next.root key out.newProof = .ok none :=
  ⟨out.oldChecked, out.newChecked⟩

/-- Kind: empty-trie commitment. Deleting the sole leaf has no ancestors
to rebuild; the empty commitment and empty generated bag are returned.
Does not say: an arbitrary input root contains a sole leaf. -/
theorem finish_nil (a : Keccak.Acceptance) (db : MPT.Database a) :
    finish a db [] = .ok { root := MPT.emptyRoot a, nodes := #[] } := rfl

#print axioms delete_checked
#print axioms finish_nil

end EVMCleanroom.SparseDelete
