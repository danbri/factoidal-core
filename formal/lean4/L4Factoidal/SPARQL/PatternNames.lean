/-
SPARQL 1.1 §18.3.1 separates the solution mapping on variables from
the instance mapping on pattern blank nodes. The evaluator stores the
two in a single string-keyed binding. Encode the latter with a tag
outside VARNAME (§19.8 [166]). A user variable may start with
`_bnode_`, but it cannot contain a colon.

The parser checks the scope of labels separately. Callers constructing
patterns directly must also use SPARQL variable names.
-/
namespace L4Factoidal.SPARQL

def syntheticBnodeTag : String := "_:"
def syntheticBnodeVar (b : String) : String := syntheticBnodeTag ++ b
def isSyntheticBnodeVar (v : String) : Bool := v.startsWith syntheticBnodeTag

theorem syntheticBnodeVar_injective {b c : String} :
    syntheticBnodeVar b = syntheticBnodeVar c ↔ b = c := by
  simp [syntheticBnodeVar]

theorem isSyntheticBnodeVar_iff (v : String) :
    isSyntheticBnodeVar v = true ↔ ∃ b, v = syntheticBnodeVar b := by
  rw [isSyntheticBnodeVar, String.startsWith_string_iff]
  constructor
  · rintro ⟨cs,h⟩
    exact ⟨String.ofList cs, by simpa [syntheticBnodeVar, ← String.toList_inj] using h.symm⟩
  · rintro ⟨b,rfl⟩
    exact ⟨b.toList, by simp [syntheticBnodeVar]⟩

theorem isSyntheticBnodeVar_false {v : String} (h : ':' ∉ v.toList) :
    isSyntheticBnodeVar v = false := by
  rw [← Bool.not_eq_true, isSyntheticBnodeVar_iff]
  rintro ⟨b,rfl⟩
  apply h
  rw [syntheticBnodeVar, String.toList_append]
  exact List.mem_append_left _ (by decide)

#print axioms syntheticBnodeVar_injective
#print axioms isSyntheticBnodeVar_iff
#print axioms isSyntheticBnodeVar_false
end L4Factoidal.SPARQL
