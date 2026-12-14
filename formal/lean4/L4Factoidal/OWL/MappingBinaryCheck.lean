import L4Factoidal.OWL.MappingBinaryAxioms
import L4Factoidal.OWL.MappingPropertyCheck

/-!
A sound selection of single-triple bodies from OWL 2 Mapping Table 16.
Only named subjects are considered. The caller handles the remaining
graph, including the precedence of Table 17 over Table 16. Where the
same triple admits several readings, this client selects one witness.
-/
namespace L4Factoidal.OWL.Mapping.Axioms
open L4Factoidal.RDF Struct

private abbrev Candidate (a : Assignments) (t : Triple) :=
  { b : Axiom // Binary a ⟨t, b⟩ }

/-- Package an assignment lookup with its row's derivation. -/
private def unary {α : Type} {a : Assignments} {t : Triple} (input : Option α)
    (body : α → Axiom)
    (rule : ∀ {x}, input = some x → Binary a ⟨t, body x⟩) : Option (Candidate a t) :=
  match input with
  | some x => some ⟨body x, rule rfl⟩
  | none => none

private def pair {α β : Type} {a : Assignments} {t : Triple} (l : Option α) (r : Option β)
    (body : α → β → Axiom)
    (rule : ∀ {x y}, l = some x → r = some y → Binary a ⟨t, body x y⟩) :
    Option (Candidate a t) :=
  match l, r with
  | some x, some y => some ⟨body x y, rule rfl rfl⟩
  | _, _ => none

private def findType {α : Type} (target : Subject) (iri : α → WfIri) :
    List α → Option { k : α // target = .iri (iri k) }
  | [] => none
  | k :: ks =>
    if h : target = .iri (iri k) then some ⟨k, h⟩ else findType target iri ks

private def typed (a : Assignments) (x : WfIri) (y : Subject) :
    Option (Candidate a ⟨.iri x, rdfType, y.toTerm⟩) :=
  match findType y declarationType [.cls, .datatype, .objectProperty,
      .dataProperty, .annotationProperty, .namedIndividual] with
  | some ⟨k, h⟩ => some ⟨.declaration [] k x, by subst y; exact .declaration k x⟩
  | none =>
    let objectChar := match findType y characteristicType [.functional, .inverseFunctional,
        .reflexive, .irreflexive, .symmetric, .asymmetric, .transitive] with
      | some ⟨ch, h⟩ =>
        unary (a.OPE (.iri x)) (.objectPropertyCharacteristic [] ch ·)
          (fun hp => by subst y; exact .characteristic ch hp)
      | none => none
    let dataChar :=
      if h : y = .iri owlFunctionalProperty then
        unary (a.DPE (.iri x)) (.functionalDataProperty [] ·)
          (fun hp => by subst y; exact .functionalDataProperty hp)
      else none
    objectChar <|> dataChar <|>
      unary (a.CE y) (.classAssertion [] · (.named x)) (fun hy => .classAssertion (.iri x) hy)

private def annotation (a : Assignments) (t : Triple) : Option (Candidate a t) :=
  match h : annotationPropertyAxiom (fun i => decide (a.AP (.iri i) = some i)) t with
  | none => none
  | some b => some ⟨b, by
      apply Binary.annotationProperty
      simpa only [decide_eq_true_eq] using (annotationPropertyAxiom_iff ..).mp h⟩

private def datatypeDef (a : Assignments) (x : WfIri) (y : Subject) :
    Option (Candidate a ⟨.iri x, owlEquivalentClass, y.toTerm⟩) :=
  match h : a.DR (.iri x) with
  | some (.datatype dt) =>
    unary (a.DR y) (.datatypeDefinition [] dt ·) (fun hy => .datatypeDefinition h hy)
  | _ => none

private def structured (a : Assignments) (x p : WfIri) (y : Subject) :
    Option (Candidate a ⟨.iri x, p, y.toTerm⟩) :=
  if hp : p = rdfType then hp.symm ▸ typed a x y
  else if hp : p = owlSameAs then
    some ⟨.sameIndividual [] [.named x, ANN.individual y],
      by subst p; exact .sameIndividual (.iri x) y⟩
  else if hp : p = owlDifferentFrom then
    some ⟨.differentIndividuals [] [.named x, ANN.individual y],
      by subst p; exact .differentIndividuals (.iri x) y⟩
  else if hp : p = rdfsSubClassOf then
    pair (a.CE (.iri x)) (a.CE y) (.subClassOf [] · ·)
      (fun hx hy => by subst p; exact .subClassOf hx hy)
  else if hp : p = owlEquivalentClass then
    pair (a.CE (.iri x)) (a.CE y) (fun c d => .equivalentClasses [] [c, d])
      (fun hx hy => by subst p; exact .equivalentClasses hx hy) <|>
      (hp.symm ▸ datatypeDef a x y)
  else if hp : p = owlDisjointWith then
    pair (a.CE (.iri x)) (a.CE y) (fun c d => .disjointClasses [] [c, d])
      (fun hx hy => by subst p; exact .disjointClasses hx hy)
  else if hp : p = owlInverseOf then
    pair (a.OPE (.iri x)) (a.OPE y) (.inverseObjectProperties [] · ·)
      (fun hx hy => by subst p; exact .inverseObjectProperties hx hy)
  else if hp : p = rdfsSubPropertyOf then
    pair (a.OPE (.iri x)) (a.OPE y) (fun s q => .subObjectPropertyOf [] (.single s) q)
      (fun hx hy => by subst p; exact .subObjectPropertyOf hx hy) <|>
    pair (a.DPE (.iri x)) (a.DPE y) (.subDataPropertyOf [] · ·)
      (fun hx hy => by subst p; exact .subDataPropertyOf hx hy)
  else if hp : p = owlEquivalentProperty then
    pair (a.OPE (.iri x)) (a.OPE y) (fun s q => .equivalentObjectProperties [] [s, q])
      (fun hx hy => by subst p; exact .equivalentObjectProperties hx hy) <|>
    pair (a.DPE (.iri x)) (a.DPE y) (fun s q => .equivalentDataProperties [] [s, q])
      (fun hx hy => by subst p; exact .equivalentDataProperties hx hy)
  else if hp : p = owlPropertyDisjointWith then
    pair (a.OPE (.iri x)) (a.OPE y) (fun s q => .disjointObjectProperties [] [s, q])
      (fun hx hy => by subst p; exact .disjointObjectProperties hx hy) <|>
    pair (a.DPE (.iri x)) (a.DPE y) (fun s q => .disjointDataProperties [] [s, q])
      (fun hx hy => by subst p; exact .disjointDataProperties hx hy)
  else if hp : p = rdfsDomain then
    pair (a.OPE (.iri x)) (a.CE y) (.objectPropertyDomain [] · ·)
      (fun hx hy => by subst p; exact .objectPropertyDomain hx hy) <|>
    pair (a.DPE (.iri x)) (a.CE y) (.dataPropertyDomain [] · ·)
      (fun hx hy => by subst p; exact .dataPropertyDomain hx hy)
  else if hp : p = rdfsRange then
    pair (a.OPE (.iri x)) (a.CE y) (.objectPropertyRange [] · ·)
      (fun hx hy => by subst p; exact .objectPropertyRange hx hy) <|>
    pair (a.DPE (.iri x)) (a.DR y) (.dataPropertyRange [] · ·)
      (fun hx hy => by subst p; exact .dataPropertyRange hx hy)
  else none

/-- Prefer annotation-property rows, then structural predicates, then
object assertions. The final alternative also requires its own OPE lookup. -/
private def node (a : Assignments) (x p : WfIri) (y : Subject) :
    Option (Candidate a ⟨.iri x, p, y.toTerm⟩) :=
  annotation a _ <|> structured a x p y <|>
    unary (a.OPE (.iri p)) (.objectPropertyAssertion [] · (.named x) (ANN.individual y))
      (fun h => .objectPropertyAssertion (.iri x) y h)

private def candidate (a : Assignments) (t : Triple) : Option (Candidate a t) :=
  match t with
  | ⟨.iri x, p, .iri y⟩ => node a x p (.iri y)
  | ⟨.iri x, p, .bnode y⟩ => node a x p (.bnode y)
  | ⟨.iri x, p, .literal l⟩ =>
    if hl : l.val.direction = none then
      unary (a.DPE (.iri p)) (.dataPropertyAssertion [] · (.named x) l)
        (fun h => .dataPropertyAssertion (.iri x) l h hl)
    else none
  | _ => none

def binary (a : Assignments) (t : Triple) : Option Axiom := (candidate a t).map Subtype.val

theorem binary_sound {a : Assignments} {t : Triple} {b : Axiom} (ok : binary a t = some b) :
    Binary a ⟨t, b⟩ := by
  obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp ok
  exact w.property

#print axioms binary_sound

end L4Factoidal.OWL.Mapping.Axioms
