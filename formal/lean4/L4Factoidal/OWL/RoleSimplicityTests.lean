/-
OWL 2 Structural Specification (2012), §§11.1–11.2.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Property_Hierarchy_and_Simple_Object_Property_Expressions

Controls for the simplicity condition alone. A positive check does
not establish regularity, declaration coverage or other DL conditions.
-/
import L4Factoidal.OWL.RoleSimplicity
import L4Factoidal.OWL.DLImports

namespace L4Factoidal.OWL.RoleSimplicity.Tests
open Struct Struct.Structural Struct.DL L4Factoidal.RDF

local instance : DecidableEq ObjPropExpr := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

private def father : ObjPropExpr := .prop ⟨"urn:hasFather",rfl⟩
private def biological : ObjPropExpr := .prop ⟨"urn:hasBiologicalFather",rfl⟩
private def brother : ObjPropExpr := .prop ⟨"urn:hasBrother",rfl⟩
private def uncle : ObjPropExpr := .prop ⟨"urn:hasUncle",rfl⟩
private def relative : ObjPropExpr := .prop ⟨"urn:hasRelative",rfl⟩
private def inclusion (p q : ObjPropExpr) := Axiom.subObjectPropertyOf [] (.single p) q
private def feature (c : ObjPropChar) (p : ObjPropExpr) := Axiom.objectPropertyCharacteristic [] c p
private def restrictTo (c : ClassExpr) := Axiom.subClassOf [] (.cls DS.thing) c

/-- The three functional-style axioms in the §11.1 example. -/
private def relatives : Ontology := { axioms := [
  .subObjectPropertyOf [] (.chain [father,brother]) uncle,
  inclusion uncle relative, inclusion biological father] }

private def accepts (p : ObjPropExpr) : Bool :=
  check { axioms := restrictTo (.hasSelf p) :: relatives.axioms }

#guard accepts father && accepts biological
#guard !accepts uncle && !accepts relative
#guard !accepts (inv relative) && accepts (inv brother)
#guard (reachable relatives biological).contains father
#guard !(reachable relatives father).contains uncle
#guard !(reachable relatives brother).contains uncle
#guard !(reachable relatives relative).contains uncle
#guard (reachable relatives (inv uncle)).contains (inv relative)
#guard !(reachable relatives uncle).contains (inv relative)

-- AllOPE contains the inverse of a declared property. Without
-- an occurrence, the reflexive vertex of the generic walk is extraneous.
theorem declared (i : WfIri) :
    let o : Ontology := { axioms := [.declaration [] .objectProperty i] }
    .inverse i ∈ reachable o (.inverse i) := by
  intro o
  have named : AllOPE (ontologyId o.written).axioms (.prop i) :=
    ⟨_,⟨.declaration [] .objectProperty i,List.mem_cons_self,rfl⟩,.inl ⟨rfl,rfl⟩⟩
  exact (mem_reachable o named.inv_mem _).mpr (.refl named.inv_mem)

theorem absent (p : ObjPropExpr) :
    p ∈ reachable {} p ∧ ¬ Reach (ontologyId ({} : Ontology).written).axioms p p := by
  constructor
  · rw [reachable,Mapping.Reach.mem_vertices]
    exact .self
  · intro h
    obtain ⟨_,⟨_,mem,_⟩,_⟩ := h.ends.1
    exact List.not_mem_nil mem

-- §11.1 names the top and bottom properties in the first composite
-- clause. The inverse clauses concern chains and transitivity. A
-- symmetry axiom can still connect a built-in to its inverse.
private def self (p : ObjPropExpr) := restrictTo (.hasSelf p)
#guard !check { axioms := [self (.prop DS.topObject)] }
#guard !check { axioms := [self (.prop DS.bottomObject)] }
#guard check { axioms := [self (.inverse DS.topObject),self (.inverse DS.bottomObject)] }
#guard !check { axioms := [feature .symmetric (.prop DS.topObject),self (.inverse DS.topObject)] }
#guard !check { axioms := [feature .symmetric (.inverse DS.bottomObject),self (.inverse DS.bottomObject)] }

private def mixed : Ontology := { axioms := [
  .equivalentObjectProperties [] [uncle,brother,father,uncle],
  .inverseObjectProperties [] relative uncle, feature .symmetric relative] }

-- Distinct operands of an n-ary equivalence supply both arrows.
-- The inverse and symmetric axioms connect the two orientations.
#guard (RoleEdges.edges mixed).contains (father,uncle)
#guard (RoleEdges.edges mixed).contains (uncle,father)
#guard !(RoleEdges.edges mixed).contains (uncle,uncle)
#guard (RoleEdges.edges mixed).contains (inv uncle,relative)
#guard (RoleEdges.edges mixed).contains (inv relative,uncle)
#guard (reachable mixed father).contains (inv brother)
#guard (reachable mixed (inv brother)).contains father
#guard check { axioms := self father :: mixed.axioms }
#guard !check { axioms := self father :: feature .transitive (inv brother) :: mixed.axioms }

-- Repetition in an ordered chain counts toward its length.
private def twice := Axiom.subObjectPropertyOf [] (.chain [father,father]) (inv uncle)
#guard (RoleEdges.generated { axioms := [twice] }).contains (inv uncle)
#guard !(RoleEdges.generated { axioms := [twice] }).contains uncle
#guard !check { axioms := [twice,self uncle] }
#guard check { axioms := [twice,self father] }

-- §11.2. Every restricted class position counts, including a zero
-- bound and a qualified restriction nested inside a key's class.
private def withTransitive (a : Axiom) : Bool :=
  check { axioms := [feature .transitive relative,a] }

#guard !withTransitive (restrictTo (.minCard 0 relative none))
#guard !withTransitive (restrictTo (.maxCard 1 (inv relative) none))
#guard !withTransitive (restrictTo (.exactCard 2 relative (some (.cls DS.thing))))
#guard !withTransitive (.hasKey [] (.someValuesFrom father
    (.complement (.minCard 1 relative none))) [father] [])
#guard !withTransitive (restrictTo (.exactCard 1 father (some (.hasSelf (inv relative)))))
#guard withTransitive (.hasKey [] (.cls DS.thing) [relative] [])
#guard withTransitive (restrictTo (.exactCard 1 father (some (.someValuesFrom relative
    (.allValuesFrom relative (.hasValue relative (.named ⟨"urn:a",rfl⟩)))))))
#guard !withTransitive (.disjointObjectProperties [] [father,inv relative])
#guard [ObjPropChar.functional,.inverseFunctional,.asymmetric,.irreflexive].all
    (fun c => !withTransitive (feature c relative))
#guard [ObjPropChar.reflexive,.symmetric,.transitive].all
    (fun c => withTransitive (feature c relative))

-- Each source passes in isolation. The importer's functional role
-- has a transitive subproperty in the imported document.
private def importer : Ontology where
  imports := [⟨"urn:roles",rfl⟩]
  axioms := [feature .functional relative]
private def child : Ontology where
  iri := some ⟨"urn:roles",rfl⟩
  axioms := [inclusion uncle relative,feature .transitive uncle]
#guard check importer && check child
#guard !check { axioms := importer.axioms ++ child.axioms }

/-- The failure persists in any larger axiom closure with these
three axioms, including transitive imports and import cycles. -/
theorem imported {Id : Type} {F : Family Id} {root doc : Id} {o : Ontology}
    {p q : ObjPropExpr} (path : Imports.Closure F.edge root doc)
    (functional : (F.doc root).axioms (.objectPropertyCharacteristic [] .functional q))
    (sub : (F.doc doc).axioms (.subObjectPropertyOf [] (.single p) q))
    (transitive : (F.doc doc).axioms (.objectPropertyCharacteristic [] .transitive p))
    (ids : (ontologyId o.written).axioms = F.identities root) : check o = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have ok := (check_iff o).mp hit
  rw [ids] at ok
  have need : Simple (F.identities root) q := (ok _ ⟨_,⟨root,.self,functional⟩,rfl⟩).1
  have edge : Step (F.identities root) p q := .sub ⟨_,⟨doc,path,sub⟩,rfl⟩
  have gen : Generated (F.identities root) p := ⟨_,.inl ⟨_,⟨doc,path,transitive⟩,rfl⟩⟩
  exact need p edge.reach (.inr (.inr (.inl gen)))

#print axioms declared
#print axioms absent
#print axioms imported
end L4Factoidal.OWL.RoleSimplicity.Tests
