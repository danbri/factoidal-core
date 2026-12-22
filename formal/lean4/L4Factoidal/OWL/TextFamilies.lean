/-
OWL 2 Structural Specification §4.3. Use the same string values in
all seven XSD string types and rdf:PlainLiteral. Character counting
and regular-expression matching apply to the string component.
The choice of language filtering is explicit.
-/
import L4Factoidal.OWL.DerivedStrings
import L4Factoidal.OWL.PlainFacets
import L4Factoidal.OWL.BoundFacetSpaces

namespace L4Factoidal.OWL.DS.TextFamilies
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary BoundFacetSpaces

def Textual (t : WfIri) : Prop := t = rdfPlainLiteral ∨ XsdString t.val

instance (t : WfIri) : Decidable (Textual t) := by unfold Textual; infer_instance
instance (t : WfIri) : Decidable (Ordinary t) := by unfold Ordinary; infer_instance

private theorem classify {t : WfIri} (ht : Textual t) :
    ¬ Ordinary t ∧ ¬ Struct.DL.DatatypeVocabulary.Binary t.val ∧ t.val ≠ xsd "anyURI" := by
  simp only [Ordinary,Subtype.ext_iff,ne_eq]
  rcases ht with rfl | (eq | eq | eq | eq | eq | eq | eq)
  · decide
  all_goals rw [eq]; decide

theorem apart {t : WfIri} (ht : Textual t) : ¬ Ordinary t := (classify ht).1

theorem base {t : WfIri} (h : t = xsdString ∨ t = rdfPlainLiteral) :
    Textual t ∧ ¬ DerivedStrings.Named t := by
  rcases h with rfl | rfl <;> decide

variable (T : Strings.Tags) (p : AnyUri.Patterns) (mode : PlainFacets.Filtering)

def space (u : WfIri) (x : Strings.Value) : Prop :=
  if DerivedStrings.Named u then ∃ s, DerivedStrings.Valid u s ∧ x = .text s
  else Strings.Space T u x

noncomputable def lexical (u : WfIri) (s : String) : Option Strings.Value :=
  if DerivedStrings.Named u then
    if DerivedStrings.Valid u s then some (.text s) else none
  else (Strings.witness T).lexical u s

theorem space_name {u : WfIri} {x : Strings.Value} (h : space T u x) : Textual u := by
  unfold space at h
  split at h
  · rename_i hn
    exact .inr hn.1
  · exact (base ((Strings.witness T).space_name h)).1

theorem lexical_mem {u : WfIri} {s : String} {x : Strings.Value}
    (h : lexical T u s = some x) : space T u x := by
  unfold lexical at h
  unfold space
  split
  · rename_i hn
    rw [if_pos hn] at h
    split at h
    · cases h
      exact ⟨s,by assumption,rfl⟩
    · contradiction
  · rename_i hn
    rw [if_neg hn] at h
    exact (Strings.witness T).lexical_mem h

variable {A : Type} (n : Nat → A) (encode : Strings.Value → A)

def arg (u f : WfIri) (b : A) : Prop :=
  Textual u ∧
    ((Length f.val ∧ ∃ k, n k = b) ∨
     (f = Pattern.iri ∧ ∃ r, p.legal r ∧ encode (.text r) = b) ∨
     (u = rdfPlainLiteral ∧ f = PlainFacets.langRange ∧
       ∃ r, PlainFacets.Basic r ∧ encode (.text r) = b))

theorem arg_iff {u : WfIri} (ht : Textual u) (f : WfIri) :
    Struct.DL.NormativeFacet u f ↔ ∃ b, arg p n encode u f b := by
  obtain ⟨ho,hb,hu⟩ := classify ht
  constructor
  · rintro (⟨h,_⟩ | ⟨_,h | h⟩ | ⟨eq,g⟩ | ⟨h,_⟩)
    · exact (ho (h.imp_right (fun m => m.imp_right Or.inl))).elim
    · exact ⟨_,ht,.inl ⟨h,0,rfl⟩⟩
    · obtain ⟨r,hr⟩ := p.inhabited
      exact ⟨_,ht,.inr (.inl ⟨Subtype.ext h,r,hr,rfl⟩)⟩
    · exact ⟨_,ht,.inr (.inr ⟨Subtype.ext eq,Subtype.ext g,"*",PlainFacets.star,rfl⟩)⟩
    · exact (hb h).elim
  · have ok : u.val = rdfPlainLiteral.val ∨ XsdString u.val ∨ u.val = xsd "anyURI" :=
      ht.imp (congrArg Subtype.val) Or.inl
    rintro ⟨_,_,⟨len,_⟩ | ⟨rfl,_⟩ | ⟨rfl,rfl,_⟩⟩
    · exact .inr (.inl ⟨ok,.inl len⟩)
    · exact .inr (.inl ⟨ok,.inr rfl⟩)
    · exact .inr (.inr (.inl ⟨rfl,rfl⟩))

theorem arguments {u f : WfIri} {b : A} (h : arg p n encode u f b) :
    (∃ k, n k = b) ∨ ∃ s, Strings.Text s ∧ encode (.text s) = b := by
  rcases h.2 with ⟨_,v⟩ | ⟨_,s,hs,rfl⟩ | ⟨_,_,s,hs,rfl⟩
  · exact .inl v
  · exact .inr ⟨s,p.text hs,rfl⟩
  · exact .inr ⟨s,PlainFacets.text hs,rfl⟩

/-- Replace the text projection of a map while preserving all numeric,
Boolean and time entries. Only the bound properties occur in those
other entries. The text test is used at every other property. -/
noncomputable def enrich (D : DatatypeMap A) : DatatypeMap A where
  names t := Ordinary t ∨ Textual t
  space t x := if Ordinary t then D.space t x else ∃ v, space T t v ∧ encode v = x
  lexical t s := if Ordinary t then D.lexical t s else (lexical T t s).map encode
  facetSpace t f b := if Ordinary t then D.facetSpace t f b else arg p n encode t f b
  facet f := if Bound f.val then D.facet f else fun b y =>
    ∃ v, encode v = y ∧ PlainFacets.test p mode n (fun s => encode (.text s)) f b v
  excludesLiteral := by decide
  space_name := by
    intro t x h
    split at h
    · exact .inl (by assumption)
    · obtain ⟨_,hv,_⟩ := h
      exact .inr (space_name _ hv)
  lexical_mem := by
    intro t s x h
    split at h
    · rename_i ho
      rw [if_pos ho]
      exact D.lexical_mem h
    · rename_i ho
      rw [if_neg ho]
      obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨v,lexical_mem _ hv,rfl⟩
  facet_name := by
    intro t f b h
    split at h
    · exact .inl (by assumption)
    · exact .inr h.1

variable (D : DatatypeMap A) (inj : ∀ a b, encode a = encode b → a = b)

noncomputable def strings (inj : ∀ a b, encode a = encode b → a = b) :
    Strings.Laws (enrich T p mode n encode D) where
  tags := T
  encode := encode
  injective _ _ := inj _ _
  lexical := by
    intro u s x hu
    obtain ⟨ht,hn⟩ := base hu
    simp only [enrich,if_neg (apart ht),lexical,if_neg hn,Option.map_eq_some_iff,
      (Strings.witnessLaws T).lexical hu]
    simp [Strings.witnessLaws]
  space := by
    intro u x hu
    obtain ⟨ht,hn⟩ := base hu
    simp only [enrich,if_neg (apart ht),space,if_neg hn]

theorem derived {u : WfIri} (hu : DerivedStrings.Named u) (s : String) (x : A) :
    (enrich T p mode n encode D).lexical u s = some x ↔
      DerivedStrings.Valid u s ∧ encode (.text s) = x := by
  simp only [enrich,if_neg (apart (t := u) (.inr hu.1)),lexical,if_pos hu]
  split <;> simp_all

include inj in
theorem test {f : WfIri} (hf : ¬ Bound f.val) (b : A) (v : Strings.Value) :
    (enrich T p mode n encode D).facet f b (encode v) ↔
      PlainFacets.test p mode n (fun s => encode (.text s)) f b v := by
  simp only [enrich,if_neg hf]
  exact ⟨fun ⟨w,eq,h⟩ => inj w v eq ▸ h,fun h => ⟨_,rfl,h⟩⟩

#print axioms lexical_mem
#print axioms arg_iff
#print axioms arguments
#print axioms strings
#print axioms derived
#print axioms test
end L4Factoidal.OWL.DS.TextFamilies
