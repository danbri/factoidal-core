/-
An inhabited RDF 1.2 RDFS class of interpretations. The datatype map
uses the mandatory strings. Triple values form a free algebra, so IT is
injective on the whole domain. Two IRIs may denote the same resource.
-/
import L4Factoidal.RDF.Spec12Regimes

namespace L4Factoidal.RDF.Spec12
open L4Factoidal.RDFS

/-- XML 1.1 §2.2 production [2], Char. This is a predicate on the
abstract literal, independent of the syntax used to write it. -/
def StringChar (c : Char) : Prop :=
  let n := c.toNat
  (1 ≤ n ∧ n ≤ 0xD7FF) ∨ (0xE000 ≤ n ∧ n ≤ 0xFFFD) ∨ (0x10000 ≤ n ∧ n ≤ 0x10FFFF)

def StringLexical (s : String) : Prop := ∀ c ∈ s.toList, StringChar c

namespace Witness

inductive Value where
  | datatype (d : WfIri)
  | string (s : String)
  | pair (s tag : String)
  | directed (s tag : String) (dir : TextDirection)

/-- Language tags are already in canonical case in WfLiteral. -/
noncomputable def lexical (l : WfLiteral) : Option Value := by
  classical
  exact if l.val.datatype = xsdString then
    if StringLexical l.val.lexicalForm then some (.string l.val.lexicalForm) else none
  else if l.val.datatype = rdfLangString then
    l.val.langTag.map (.pair l.val.lexicalForm)
  else if l.val.datatype = rdfDirLangString then do
    return .directed l.val.lexicalForm (← l.val.langTag) (← l.val.direction)
  else none

noncomputable def strings : DatatypeMap where
  Value := Value
  recognises d := d = xsdString ∨ d = rdfLangString ∨ d = rdfDirLangString
  designation := Value.datatype
  lexical := lexical
  space d v := ∃ l : WfLiteral, l.val.datatype = d ∧ lexical l = some v
  mapsTo l _ h := ⟨l, rfl, h⟩

inductive Resource where
  | top | type | sub | subProp | domain | range | reifies | prop
  | val (v : Value)
  | triple (x p y : Resource)

def name (d : WfIri) : Resource :=
  if d == xsdString || d == rdfLangString || d == rdfDirLangString then .val (.datatype d)
  else if d == rdfType then .type
  else if d == rdfsSubClassOf then .sub
  else if d == rdfsSubPropertyOf then .subProp
  else if d == rdfsDomain then .domain
  else if d == rdfsRange then .range
  else if d == rdfReifies then .reifies
  else if d == rdfsProposition then .prop
  else .top

def broad : Resource → Bool
  | .val (.datatype _) | .prop => false
  | _ => true

def isTriple (x : Resource) := ∃ s p o, Resource.triple s p o = x

def ext (x : Resource) : Resource → Prop
  | .val (.datatype d) => ∃ v, strings.space d v ∧ Resource.val v = x
  | .prop => isTriple x
  | _ => True

def rel : Resource → Resource → Resource → Prop
  | .type, x, y => ext x y
  | .domain, _, y => broad y = true
  | .range, x, y => broad y = true ∨ (x = .reifies ∧ y = .prop)
  | .reifies, _, y => isTriple y
  | .sub, x, y => x = y ∨ broad y = true
  | .subProp, x, y => x = y ∨ y = .top
  | _, _, _ => True

noncomputable def model : DModel strings := by
  classical
  exact {
    Carrier := Resource
    IR := fun _ => True
    IP := fun _ => True
    witness := .top
    inhabited := trivial
    IS := name
    name := fun _ => .inl trivial
    IL := fun l => if strings.recognises l.val.datatype then
      (lexical l).map Resource.val else some .top
    literal := fun _ => trivial
    IEXT := rel
    extension := fun _ => ⟨trivial, trivial, trivial⟩
    IT := fun s p o => some (.triple s p o)
    domain := by intros; simp
    proposition := fun _ => trivial
    injective := fun h h' => Resource.triple.inj (Option.some.inj (h.trans h'.symm))
    embed := Resource.val
    inject := fun _ _ h => Resource.val.inj h
    resourceValue := fun _ => trivial
    identifies := by intro d hd _ _; rcases hd with rfl | rfl | rfl <;> rfl
    denotes := by intro l h; rw [if_pos h]; rfl }

private theorem universal {c : Resource} (h : broad c = true) (x : Resource) : ext x c := by
  cases c with
  | val v => cases v <;> first | exact True.intro | contradiction
  | _ => first | exact True.intro | contradiction

-- Check the finite tables against this particular model.
private def row (t : Triple) : Bool :=
  match t.s, t.o with
  | .iri x, .iri y =>
    match name t.p with
    | .type | .domain | .sub => broad (name y)
    | .range => broad (name y) || (x == rdfReifies && y == rdfsProposition)
    | .subProp => y == rdfsSeeAlso
    | _ => false
  | _, _ => false

set_option maxHeartbeats 2000000 in
private theorem rows : rdfAxiomaticTriples.all row = true ∧ rdfsAxiomaticTriples.all row = true :=
  by decide

private theorem checked {t : Triple} (h : row t = true) (a : Assignment model.toModel) :
    Holds model.toModel a t := by
  rcases t with ⟨s,p,o⟩
  cases s with
  | bnode => contradiction
  | iri x =>
    cases o with
    | iri y =>
      refine ⟨name y, rfl, ?_⟩
      change rel (name p) (name x) (name y)
      simp only [row] at h
      cases he : name p <;> rw [he] at h <;> try contradiction
      · exact universal h _
      · exact Or.inr h
      · have eq : y = rdfsSeeAlso := eq_of_beq h
        subst y
        exact Or.inr rfl
      · exact h
      · rcases Bool.or_eq_true_iff.mp h with hy | hp
        · exact Or.inl hy
        · obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp hp
          rw [eq_of_beq hx, eq_of_beq hy]
          exact Or.inr ⟨rfl, rfl⟩
    | _ => contradiction

theorem rdf : Rdf model where
  string := .inl rfl
  lang := .inr (.inl rfl)
  dirLang := .inr (.inr rfl)
  property := fun _ => Iff.rfl
  typing := by
    intro d hd x
    rcases hd with rfl | rfl | rfl <;> rfl
  axioms := fun a t h => checked (List.all_eq_true.mp rows.1 t h) a
  container := fun _ _ => True.intro

theorem rdfs : Rdfs model where
  toRdf := rdf
  resource := fun _ => Iff.rfl
  datatype := fun _ _ => True.intro
  domain := fun _ _ x _ h _ => universal h x
  range := by
    intro p c x y h hp
    change broad c = true ∨ (p = Resource.reifies ∧ c = Resource.prop) at h
    rcases h with h | ⟨rfl, rfl⟩
    · exact universal h y
    · exact hp
  subPropRefl := fun _ _ => Or.inl rfl
  subPropTrans := by
    intro p q r hp hq
    change q = r ∨ r = Resource.top at hq
    rcases hq with rfl | rfl
    · exact hp
    · exact Or.inr rfl
  subProp := by
    intro p q hp
    refine ⟨trivial, trivial, ?_⟩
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
  propositionType := by
    intro x
    change isTriple x ↔ ∃ s p o, some (Resource.triple s p o) = some x
    constructor
    · rintro ⟨s,p,o,h⟩
      exact ⟨s,p,o, congrArg some h⟩
    · rintro ⟨s,p,o,h⟩
      exact ⟨s,p,o, Option.some.inj h⟩
  schema := fun a t h => checked (List.all_eq_true.mp rows.2 t h) a
  members := fun _ _ => ⟨True.intro, rfl, Or.inl rfl⟩

/-- This RDFS model satisfies a graph with a reified proposition. -/
theorem reifies : Satisfies model.toModel
    {⟨.iri rdfNil, rdfReifies, .tripleTerm (.iri rdfNil) rdfType (.iri rdfList)⟩} := by
  refine ⟨fun _ => ⟨model.witness, model.inhabited⟩, fun t ht => ?_⟩
  rw [GraphDen.mem_singleton] at ht
  subst t
  exact ⟨Resource.triple .top .type .top, rfl, Resource.top, Resource.type, Resource.top, rfl⟩

/-- An arbitrary resource need not denote a proposition. -/
theorem separates : ¬ EntailsUnder strings Rdfs ∅
    {⟨.iri rdfNil, rdfType, .iri rdfsProposition⟩} := by
  intro h
  obtain ⟨a, ha⟩ := h model rdfs ⟨fun _ => ⟨model.witness, model.inhabited⟩, fun _ ht => False.elim ht⟩
  obtain ⟨o, ho, ext⟩ := ha _ rfl
  change some Resource.prop = some o at ho
  cases Option.some.inj ho
  obtain ⟨_, _, _, eq⟩ := (show isTriple Resource.top from ext)
  contradiction

#print axioms rdfs
#print axioms reifies
#print axioms separates

end Witness
end L4Factoidal.RDF.Spec12
