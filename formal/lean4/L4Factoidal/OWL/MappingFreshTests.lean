import L4Factoidal.OWL.MappingFreshCheck

/-! Synthetic controls for the blank node scope of included documents. -/
namespace L4Factoidal.OWL.Mapping.Include.FreshTests
open L4Factoidal.RDF

private def i : WfIri := ⟨"urn:i", rfl⟩
private def ground : Triple := ⟨.iri i, rdfsLabel, .literal (Literal.string "_:x")⟩
private def loop (b : BNodeId) : Triple := ⟨.bnode b, i, .bnode b⟩
private def nested (b c : BNodeId) : Triple :=
  ⟨.iri i, i, .tripleTerm (.bnode b) i (.tripleTerm (.iri i) i (.bnode c))⟩

#guard freshCopy [] [] = []
#guard freshCopy [loop "x"] [ground] = [ground]
#guard freshCopy [loop "x"] [loop "x"] = [loop "xxx"]

-- In both positions a nested label constrains the prefix. The empty
-- label is legal on the abstract carrier and must be renamed too.
#guard freshCopy [nested "xxx" ""] [loop ""] = [loop "xxxx"]
#guard freshCopy [nested "" "xxx"] [loop ""] = [loop "xxxx"]
#guard freshCopy [loop "λ"] [loop "λ", loop "xλ"] = [loop "xxλ", loop "xxxλ"]

private def base := [ground, nested "x" "xx"]
private def source := [loop "x", nested "xx" "x", loop "xx", ground]
private def copied := [loop "xxxx", nested "xxxxx" "xxxx", loop "xxxxx", ground]

#guard freshCopy base source = copied
#guard freshCopy (base.reverse ++ base) source = copied
#guard freshCopy (base ++ copied) [loop "x"] = [loop "xxxxxxx"]

theorem exact_copy : FreshCopy (.ofList base) (.ofList source) (.ofList copied) := by
  rw [← show freshCopy base source = copied by decide +kernel]
  exact freshCopy_sound _ _

theorem reorder_both (xs ys : List Triple) :
    GraphDen.ofList (freshCopy (xs.reverse ++ xs) (ys ++ ys.reverse)) =
      .ofList (freshCopy xs ys) := by
  apply freshCopy_congr <;> exact GraphDen.ext fun _ => by simp

-- A later include of the same source gets a separate scope.
theorem independent (xs ys : List Triple) (b : BNodeId)
    (old : Occurs (.ofList (freshCopy xs ys)) b) :
    ¬ Occurs (.ofList (freshCopy (xs ++ freshCopy xs ys) ys)) b := by
  apply (freshCopy_sound _ _).apart b
  obtain ⟨t, ht, seen⟩ := old
  exact ⟨t, List.mem_append_right _ ht, seen⟩

#print axioms exact_copy
#print axioms reorder_both
#print axioms independent

end L4Factoidal.OWL.Mapping.Include.FreshTests
