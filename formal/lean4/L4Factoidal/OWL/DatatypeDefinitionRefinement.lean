/-
OWL 2 Structural Specification §11.2, Restrictions on Datatypes.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

Relate the missing-definition diagnostic to structural declarations.
The mapping obligations are explicit. In particular a reader restricted
to one local document may miss definitions in the imports closure.
-/
import L4Factoidal.OWL.SyntaxDL
import L4Factoidal.OWL.GlobalRestrictions

namespace L4Factoidal.OWL.DatatypeDefinitionRefinement
open L4Factoidal.RDF Struct Structural DL

variable {ax : AxiomId → Prop} {d : WfIri} {anns : Annotations} {defined : List String}

/-- A missing name is conclusive only if all definitions for this
name in the closure would have been reflected in the input list. -/
theorem missing_not_global (decl : ax (.declaration anns .datatype d))
    (complete : ∀ a, Datatype.defines ax d a → d.val ∈ defined)
    (missing : SyntaxDL.missingDefinition defined d = true) : ¬ Global ax := by
  obtain ⟨ordinary, absent⟩ := (SyntaxDL.missingDefinition_iff _ _).mp missing
  intro ok
  have used : Datatype.occurs ax d := ⟨_, decl, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨a, defn⟩ := ok.datatypes.required used (fun eq => ordinary (.inl eq))
    (fun std => ordinary (.inr std))
  exact absent (complete a defn)

/-- The result of this diagnostic only depends on set membership
of the candidate name. Sorting and duplicate rows cannot alter it. -/
theorem missing_congr {xs ys : List String} (name : WfIri)
    (same : name.val ∈ xs ↔ name.val ∈ ys) :
    SyntaxDL.missingDefinition xs name = SyntaxDL.missingDefinition ys name := by
  apply Bool.eq_iff_iff.mpr
  simp only [SyntaxDL.missingDefinition_iff, same]

#print axioms missing_not_global
#print axioms missing_congr
end L4Factoidal.OWL.DatatypeDefinitionRefinement
