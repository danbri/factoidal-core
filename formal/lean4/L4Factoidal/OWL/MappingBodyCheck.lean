/-
Conservative guards for the partial OWL 2 RDF document reader.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

Check selected preconditions of Tables 9, 13 and 16–18 on proposed
bodies. These checks cannot witness a complete mapping derivation.
In particular they do not account for every expression side triple.
-/
import L4Factoidal.OWL.MappingDeclarationCheck
import L4Factoidal.OWL.MappingCompoundAxioms
import L4Factoidal.OWL.MappingClassExpressions
import L4Factoidal.OWL.StructureFromRdf

namespace L4Factoidal.OWL.Mapping.BodyCheck
open L4Factoidal.RDF Struct

/-- Table 17 requires a Table 16 main triple. The four legacy
predicates on named subjects are processed only in Table 18. -/
def eligible (t : Triple) : Bool :=
  match t.s with
  | .iri _ => ![owlComplementOf, owlUnionOf, owlIntersectionOf, owlOneOf].contains t.p
  | .bnode _ => true

theorem legacy_ineligible {a r g} (h : Axioms.Legacy a r g) : eligible r.main = false := by
  cases h <;> rfl

/-- On the deduplicated residual graph, check the entire outgoing
neighborhood of each direct annotation carrier. Additional outgoing
arcs could otherwise be lost by the reader's grouping by subject.
The Table 10 annotations have already been collected. -/
def carrierShape (c : FromRdf.Ctx) (t : Triple) : Bool :=
  if (Axioms.carrier t).isNone then true else
    let arcs := c.bySubj.getD t.s #[]
    let has := fun p => arcs.any (fun a => a.1 == p)
    if t.o == .iri owlNegativePropertyAssertion then
      arcs.size == 4 && has owlSourceIndividual && has owlAssertionProperty &&
        (has owlTargetIndividual || has owlTargetValue)
    else
      arcs.size == 2 && (has owlMembers || (t.o == .iri owlAllDifferent && has owlDistinctMembers))

/-- A restriction must have a blank main node, a property slot, and
a constraint. This local shape check avoids evaluating arbitrary
recursive class expressions just to detect an orphan marker. -/
def restrictionShape (c : FromRdf.Ctx) (t : Triple) : Bool :=
  if t != typeTriple t.s owlRestriction then true else
    match t.s with
    | .iri _ => false
    | .bnode _ =>
      let ps := (c.bySubj.getD t.s #[]).toList.map Prod.fst
      let count := fun (keys : List WfIri) => ps.countP (keys.contains ·)
      let unqualified := [owlMinCardinality, owlMaxCardinality, owlCardinality]
      let qualified := [owlMinQualifiedCardinality, owlMaxQualifiedCardinality, owlQualifiedCardinality]
      let quantifiers := [owlSomeValuesFrom, owlAllValuesFrom]
      if ps.contains owlOnProperties then
        count [owlOnProperties, owlOnProperty] == 1 && count quantifiers == 1 &&
          count (unqualified ++ qualified ++ [owlHasSelf, owlHasValue, owlOnClass, owlOnDataRange]) == 0
      else
        count [owlOnProperty] == 1 &&
          count (unqualified ++ qualified ++ quantifiers ++ [owlHasSelf, owlHasValue]) == 1 &&
          count [owlOnClass, owlOnDataRange] == count qualified

private def objectName : ObjPropExpr → WfIri
  | .prop i | .inverse i => i

/-- Require Table 9 evidence at named operands where the partial
reader can infer a kind from the surrounding syntax alone. Also check
the lower bounds of the list-based Table 16 rows. -/
def supported (d : EntityKind → WfIri → Bool) (body : Axiom) : Bool :=
  let op := fun p => d .objectProperty (objectName p)
  let dp := d .dataProperty
  match body with
  | .classAssertion _ (.cls i) _ => d .cls i
  | .disjointUnion _ i cs => d .cls i && cs.length >= 2
  | .disjointClasses _ cs => cs.length >= 2
  | .differentIndividuals _ xs => xs.length >= 2
  | .subObjectPropertyOf _ (.single p) q => op p && op q
  | .subObjectPropertyOf _ (.chain ps) q => ps.length >= 2 && ps.all op && op q
  | .equivalentObjectProperties _ ps | .disjointObjectProperties _ ps => ps.length >= 2 && ps.all op
  | .inverseObjectProperties _ p q => op p && op q
  | .objectPropertyCharacteristic _ _ p | .objectPropertyAssertion _ p ..
  | .negativeObjectPropertyAssertion _ p .. => op p
  | .subDataPropertyOf _ p q => dp p && dp q
  | .equivalentDataProperties _ ps | .disjointDataProperties _ ps => ps.length >= 2 && ps.all dp
  | .functionalDataProperty _ p => dp p
  | .dataPropertyAssertion _ p _ l | .negativeDataPropertyAssertion _ p _ l =>
      dp p && l.val.direction.isNone
  | .datatypeDefinition _ i _ => d .datatype i
  | .hasKey _ _ ps ds => (!ps.isEmpty || !ds.isEmpty) && ps.all op && ds.all dp
  | _ => true

variable (xs : List Triple) (imp : List (EntityKind × WfIri))

theorem subData_iff (anns : List Annotation) (p q : WfIri) :
    supported (allDecl xs imp) (.subDataPropertyOf anns p q) = true ↔
      AllDecl (.ofList xs) (ofDeclarations imp) .dataProperty p ∧
      AllDecl (.ofList xs) (ofDeclarations imp) .dataProperty q := by
  simp [supported, allDecl_iff]

theorem classAssertion_iff (anns : List Annotation) (i : WfIri) (x : Individual) :
    supported (allDecl xs imp) (.classAssertion anns (.cls i) x) = true ↔
      AllDecl (.ofList xs) (ofDeclarations imp) .cls i := allDecl_iff ..

#print axioms legacy_ineligible
#print axioms subData_iff
#print axioms classAssertion_iff

end L4Factoidal.OWL.Mapping.BodyCheck
