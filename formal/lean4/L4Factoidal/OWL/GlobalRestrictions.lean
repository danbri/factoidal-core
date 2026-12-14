/-
OWL 2 Structural Specification, 11 December 2012, §§3, 5.8 and 11.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

Ax is the set of structural axiom identities of the whole axiom
closure. This module is independent of parsers, RDF classification,
rule execution and reasoner capabilities.
-/
import L4Factoidal.OWL.GlobalAnonymous
import L4Factoidal.OWL.GlobalHierarchy
import L4Factoidal.OWL.EntityTyping

namespace L4Factoidal.OWL.Struct.DL
open Structural

/-- The five restrictions of §11.2 on the same Ax. -/
structure Global (ax : AxiomId → Prop) : Prop where
  topData : TopData ax
  datatypes : Datatypes StandardDatatype ax
  roles : SimplePositions (Simple ax) ax
  hierarchy : Regular ax
  anonymous : Anonymous ax

/-- Entity naming and typing conditions on the axiom closure.
The optional §5.8.2 consistency convention is separate. -/
structure ClosureConditions (ax : AxiomId → Prop) : Prop where
  entities : ∀ k i, Occurs ax k i → Permitted k i
  typing : Typing ax
  global : Global ax

variable {ax bx : AxiomId → Prop}

/-- The role conditions are inherited by subsets. Removing axioms can
lose a declaration, a datatype definition or the only vertex of a tree
with few enough named attachments. We do not assume that the entire
set of conditions is inherited. -/
theorem Global.roles_subset (h : Global ax) (sub : ∀ a, bx a → ax a) :
    TopData bx ∧ SimplePositions (Simple bx) bx ∧ Regular bx :=
  ⟨h.topData.subset sub, h.roles.weaken sub (fun _ hp => hp.antitone sub),
    h.hierarchy.subset sub⟩

/-- A datatype introduced by a definition is outside the reserved
vocabulary. The definition alone already counts as an occurrence. -/
theorem ClosureConditions.fresh_datatype (h : ClosureConditions ax)
    {d : RDF.WfIri} {a : AxiomId} (defn : Datatype.defines ax d a) : ¬ Reserved d := by
  have custom := h.global.datatypes.custom defn
  intro reserved
  have built := h.entities .datatype d defn.occurs reserved
  exact Or.elim built custom.1 custom.2

/-- Structural reordering and repetition at any nesting depth preserve
these questions. The legality of written syntax, e.g. whether an explicit
chain had at least two operands, is checked before taking this image. -/
theorem closure_congr {P Q : Axiom → Prop} (h : SameElements axiomId P Q) :
    ClosureConditions (image axiomId P) ↔ ClosureConditions (image axiomId Q) := by
  rw [(image_eq_iff axiomId P Q).mpr h]

#print axioms Global.roles_subset
#print axioms ClosureConditions.fresh_datatype
#print axioms closure_congr
end L4Factoidal.OWL.Struct.DL
