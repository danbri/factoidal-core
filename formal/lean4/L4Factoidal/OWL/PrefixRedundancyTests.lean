import L4Factoidal.OWL.PrefixRedundancy

/-!
The OWL 2 test catalogue uses the same two declarations in
`functionality-clash`, `Plus and Minus Zero are Distinct` and
`string-integer-clash`. The original headers stay invalid under §3.7.
The shorter header is a separate input for comparison.
-/
namespace L4Factoidal.OWL.FS.Prefix.RedundancyTests

def base : Declaration := ("", "http://example.org/")
def schema : Declaration := ("xsd", "http://www.w3.org/2001/XMLSchema#")

/-- Vocabulary control.
Says: The spelling of the schema prefix matches Table 2.
Does not say: The explicit declaration is permitted. -/
private theorem builtin : schema ∈ standard := by decide +kernel

/-- Syntax control.
Says: The repeated schema binding fails strict validation and passes the
tolerant policy, given the two IRI judgements.
Does not say: This checks the ontology body. -/
theorem header (iri : String → Prop) (acceptBase : iri base.2)
    (acceptSchema : iri schema.2) :
    ¬ Valid iri [base, schema] ∧ Accepts iri .tolerant [base, schema] ∧
    Valid iri [base] := by
  refine ⟨invalid_reserved (d := schema) (by simp)
    (List.mem_map.mpr ⟨schema, builtin, rfl⟩), ⟨?_, ?_⟩, ?_⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨by decide +kernel, acceptBase⟩
    · exact ⟨by decide +kernel, acceptSchema⟩
  · unfold Coherent
    decide +kernel
  · refine ⟨?_, by decide +kernel, ?_⟩
    · intro d hd
      obtain rfl := List.mem_singleton.mp hd
      exact ⟨by decide +kernel, acceptBase⟩
    · intro d hd
      obtain rfl := List.mem_singleton.mp hd
      unfold Reserved
      decide +kernel

/-- Reader control.
Says: Bindings, expansions and lookups agree on the two fixture headers.
Does not say: Equality of lookup functions validates the full reader. -/
theorem comparison (iri : String → Prop) :
    Binds [base, schema] = Binds [base] ∧
    Expands iri [base, schema] = Expands iri [base] ∧
    lookupPfx ([base, schema] ++ defaultPrefixes) = lookupPfx ([base] ++ defaultPrefixes) := by
  have tolerant := (header (fun s => RDF.isAbsoluteIri s = true)
    (by decide +kernel) (by decide +kernel)).2.1
  exact ⟨binds_drop_standard [base] [] builtin, expands_drop_standard [base] [] builtin,
    lookup_drop_reserved [base] [] (d := schema) tolerant (List.mem_map.mpr ⟨schema, builtin, rfl⟩)⟩

-- Exercise the reader through the opening parenthesis with the actual
-- prefix declarations. Only the header determines the comparison.
private def original :=
  "Prefix(:=<http://example.org/>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\nOntology()"
#guard extract original == some [base, schema]
#guard diagnose original == some false
#guard diagnose original .tolerant == some true
#guard diagnose "Prefix(:=<http://example.org/>)\nOntology()" == some true

-- Merely reusing the name is insufficient. A conflicting namespace
-- changes the reader's first match and fails even in tolerant mode.
private def conflict : Declaration := ("xsd", "http://example.org/")
#guard !check .tolerant [base, conflict]
#guard lookupPfx ([base, conflict] ++ defaultPrefixes) "xsd" !=
       lookupPfx ([base] ++ defaultPrefixes) "xsd"

#print axioms header
#print axioms comparison
end L4Factoidal.OWL.FS.Prefix.RedundancyTests
