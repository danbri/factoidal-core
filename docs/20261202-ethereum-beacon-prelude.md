# Restricted authenticated EIP-4788 prelude (2 December 2026)

Issue #1348, base #1347 at 178de051e624e3b67d24af1e58564876de61f54d. Original signed and joint entry points
are retained unchanged. New test mode executes the two specified storage
writes before the signed loop, then settles withdrawals and projects the
final state against the original parent root. No code at an authenticated
target is a no-op. Missing witnesses and different code refuse as
unavailable. Only the exact 97-byte EIP-4788 runtime is optimised; no
generic system call implementation is claimed. The header root still
needs consensus authentication. See https://eips.ethereum.org/EIPS/eip-4788.

The four theorem statements cover slot and account equations, missing
account refusal and actual entry linkage. They do not establish normative
EVM refinement or canonical-chain membership. Retained experimental
Keccak/secp256k1 opt-ins, compiler, runtime and witness bounds apply.

Test-only generator builds separate parent/state roots for replacement,
insertion, authenticated absence and different-code cases. The retained
signed transaction is unchanged and does not read the beacon-root contract.
The fixture oracle therefore tests joint state projection, not an EVM read
of the new value; a transaction reading the new root is an explicit next
obligation. The old fixture and its pin stay unchanged.

Fresh native compilation, actual axiom checks, native runtime symbol gate,
retained comparisons and all new checks are mandatory. No fresh native pass
or kernel result claimed at source submission. Local Lean and Git network
unavailable; hosted checks required. No new dependency or queue change.
