/-
Models and separating examples for the dated RDF 1.1 specification.
This concrete map recognises the mandatory pair and xsd:boolean.
The boolean map here is the four-row table of XSD 1.1 §3.3.2.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#boolean
-/
import L4Factoidal.RDF.Spec11Finite

namespace L4Factoidal.RDF.Spec11
open L4Factoidal.RDFS

def boolean : String → Option Bool
  | "true" | "1" => some true
  | "false" | "0" => some false
  | _ => none

inductive Value where
  | text (s : String)
  | lang (s tag : String)
  | bool (b : Bool)
  | datatype (d : WfIri)

/-- XML 1.0 §2.2, production [2] Char. RDF 1.1 Semantics §7.1 applies
this restriction to xsd:string, including in non-XML serialisations. -/
def xmlChar (c : Char) : Bool :=
  let n := c.toNat
  n == 9 || n == 10 || n == 13 || (0x20 ≤ n && n ≤ 0xD7FF) ||
    (0xE000 ≤ n && n ≤ 0xFFFD) || (0x10000 ≤ n && n ≤ 0x10FFFF)

def sampleLexical (l : WfLiteral) : Option Value :=
  if l.val.datatype == xsdString then
    if l.val.lexicalForm.toList.all xmlChar then some (.text l.val.lexicalForm) else none
  else if l.val.datatype == rdfLangString then l.val.langTag.map (.lang l.val.lexicalForm)
  else if l.val.datatype == xsdBoolean then (boolean l.val.lexicalForm).map .bool
  else none

def stringsBool : DatatypeMap where
  Value := Value
  recognises d := d = xsdString ∨ d = rdfLangString ∨ d = xsdBoolean
  designation := Value.datatype
  lexical := sampleLexical
  space d v := ∃ l : WfLiteral, l.val.datatype = d ∧ l.val.direction = none ∧ sampleLexical l = some v
  mapsTo l _ dir h := ⟨l, rfl, dir, h⟩

#guard (sampleLexical (Literal.string "\x00")).isNone
#guard (sampleLexical (Literal.string "\n")).isSome

/-- RDF 1.1 Semantics §7.1. This test uses the abstract graph, so it
is independent of which concrete syntaxes admit the control character. -/
theorem nul_string_unsat (s p : WfIri) (i : DModel stringsBool) :
    ¬ TrueIn i (Graph11.ofList [⟨.iri s, p, .literal (Literal.string "\x00")⟩] rfl) := by
  rintro ⟨a, h⟩
  obtain ⟨_, hv⟩ := (h _ List.mem_cons_self).1 (.inl rfl)
  contradiction

#print axioms nul_string_unsat

namespace Witness
/-- A deliberately generous model. Every resource is a property and a
class. Only the three recognised datatypes have restricted extensions.
Domain and range point only at universal classes. The subproperty order
has a greatest element with the universal binary extension. -/
inductive Resource where
  | top | type | sub | subProp | constraint
  | val (v : Value)

def name (d : WfIri) : Resource :=
  if d == xsdString || d == rdfLangString || d == xsdBoolean then .val (.datatype d)
  else if d == rdfType then .type
  else if d == rdfsSubClassOf then .sub
  else if d == rdfsSubPropertyOf then .subProp
  else if d == rdfsDomain || d == rdfsRange then .constraint
  else .top

def broad : Resource → Bool
  | .val (.datatype _) => false
  | _ => true

def ext (x : Resource) : Resource → Prop
  | .val (.datatype d) => ∃ v, InSpace stringsBool d v ∧ Resource.val v = x
  | _ => True

def rel : Resource → Resource → Resource → Prop
  | .type, x, y => ext x y
  | .constraint, _, y => broad y = true
  | .sub, x, y => x = y ∨ broad y = true
  | .subProp, x, y => x = y ∨ y = .top
  | _, _, _ => True

def model : DModel stringsBool where
  idom := Resource
  idomWit := .top
  iIri := name
  iLit l := ((stringsBool.lexical l).map Resource.val).getD .top
  iTt _ _ _ := .top
  iext := rel
  embed := Resource.val
  injective := fun _ _ h => Resource.val.inj h
  identifies := by
    intro d hd h
    rcases hd with rfl | rfl | rfl <;> rfl
  denotes := by intro l v _ h; rw [h]; rfl

theorem rdf : Rdf model where
  string := .inl rfl
  lang := .inr (.inl rfl)
  property := fun _ _ _ _ => True.intro
  typing := by
    intro d hd x
    rcases hd with rfl | rfl | rfl <;> rfl
  properties := fun _ _ => True.intro
  nilList := True.intro
  container := fun _ _ => True.intro

private theorem universal {c : Resource} (h : broad c = true) (x : Resource) : ext x c := by
  cases c with
  | val v => cases v <;> first | exact True.intro | contradiction
  | _ => exact True.intro

-- Check the finite table by its three possible predicate shapes. This
-- auxiliary Boolean is used only to construct this particular witness.
private def row (t : Triple) : Bool :=
  match t.o with
  | .iri y =>
    match name t.p with
    | .constraint | .sub => broad (name y)
    | .subProp => y == rdfsSeeAlso
    | _ => false
  | _ => false

set_option maxHeartbeats 1000000 in
private theorem rows : schemaRows.all row = true := by decide

private theorem finite (a : BnodeAssignment model.idom) :
    GraphDen.HoldsAll model.toInterp a schemaAxioms := by
  intro t ht
  have h := List.all_eq_true.mp rows t ht
  rcases t with ⟨s,p,o⟩
  cases o with
  | iri y =>
    change rel (name p) _ (name y)
    change (match name p with
      | .constraint | .sub => broad (name y)
      | .subProp => y == rdfsSeeAlso
      | _ => false) = true at h
    cases he : name p <;> rw [he] at h <;> try contradiction
    · exact Or.inr h
    · have hy : y = rdfsSeeAlso := eq_of_beq h
      subst y
      exact Or.inr rfl
    · exact h
  | _ => contradiction

theorem rdfs : Rdfs model where
  toRdf := rdf
  resource := fun _ => True.intro
  datatype := fun _ _ => True.intro
  domain := fun _ _ x _ hd _ => universal hd x
  range := fun _ _ _ y hr _ => universal hr y
  subPropRefl := fun _ _ => Or.inl rfl
  subPropTrans := by
    intro p q r hp hq
    change p = q ∨ q = Resource.top at hp
    change q = r ∨ r = Resource.top at hq
    rcases hq with rfl | h
    · exact hp
    · exact Or.inr h
  subProp := by
    intro p q hp
    refine ⟨True.intro, True.intro, ?_⟩
    change p = q ∨ q = Resource.top at hp
    rcases hp with rfl | rfl
    · exact fun _ _ h => h
    · exact fun _ _ _ => True.intro
  classResource := fun _ _ => Or.inr rfl
  subClassRefl := fun _ _ => Or.inl rfl
  subClassTrans := by
    intro c d e hc hd
    change d = e ∨ broad e = true at hd
    rcases hd with rfl | h
    · exact hc
    · exact Or.inr h
  subClass := by
    intro c d hc
    refine ⟨True.intro, True.intro, ?_⟩
    change c = d ∨ broad d = true at hc
    rcases hc with rfl | h
    · exact fun _ h => h
    · exact fun x _ => universal h x
  member := fun _ _ => Or.inr rfl
  literal := fun _ _ => Or.inr rfl
  finite := finite
  members := fun _ _ => ⟨True.intro, rfl, rfl⟩

/-- Not every resource has boolean type. -/
def badType : Graph11 := Graph11.ofList [⟨.iri rdfType, rdfType, .iri xsdBoolean⟩] rfl

theorem separates : ¬ Entails stringsBool Rdfs (Graph11.ofList [] rfl) badType := by
  intro h
  obtain ⟨a, ha⟩ := h model rdfs ⟨fun _ => .top, fun _ ht => nomatch ht⟩
  have hh := (ha _ (List.mem_singleton.mpr rfl)).2
  change ∃ v, InSpace stringsBool xsdBoolean v ∧ Resource.val v = Resource.type at hh
  obtain ⟨_, _, hbad⟩ := hh
  contradiction

#print axioms rdfs
#print axioms separates
end Witness
end L4Factoidal.RDF.Spec11
