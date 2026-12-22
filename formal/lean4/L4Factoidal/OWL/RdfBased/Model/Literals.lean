/-
RDF 2004 literal conditions in the example. The vocabulary contains
plain strings, XML, ill-typed forms and uses of a name outside the
datatype map. The corrected reading adds the xsd:string literals.
-/
import L4Factoidal.OWL.RdfBased.Model.Names
import L4Factoidal.OWL.RdfBased.Model.Values
import L4Factoidal.OWL.RdfBased.Model.Schema

namespace L4Factoidal.OWL.RdfBased.Model.Toy
open L4Factoidal.RDF Spec2004 RL VocabularyTables
open L4Factoidal.RDFS (rdfsLiteral)

def effective (r : Reading) : Vocabulary where
  iri := vocab.iri
  plain a := ∃ n, a = ⟨spell n,none⟩
  typed t := (t.datatype ∈ datatypeNames ∧ (r = .corrected ∨ t.datatype ≠ xsdString)) ∨
    t.datatype = owlThing

theorem thing_name : vocab.iri owlThing :=
  required.1 _ (by unfold Names.owl; decide +kernel)

theorem effective_valid (r : Reading) :
    (effective r).Valid (spec absolute r).syntaxRules := by
  refine ⟨reference _,?_,?_⟩
  · rintro _ ⟨_,rfl⟩
    simp [Plain.Valid]
  · intro t h
    apply reference
    rcases h with ⟨mem,_⟩ | eq
    · exact datatypeNames_in _ mem
    · rw [eq]
      exact thing_name

def assignment : Assignment model where
  plain a := .string a.text.length
  typed t := ((lexical (key t.datatype) t.text).map realise).getD nil

theorem nil_out : ¬ TypeOf model nil rdfsLiteral :=
  fun h => (by decide +kernel : ¬ (ext 2).testBit (point nil).val = true)
    ((classOf 2 nil).mp h)

theorem outside {r : Reading} {d : Atom} :
    ¬ data.Denotes (effective r) model owlThing d := by
  rintro ⟨_,u,hu,eq⟩
  change name u = name owlThing at eq
  rw [name_std u (entry.mp hu).1,show name owlThing = cls 4 by decide +kernel] at eq
  have bad := cls_inj eq
  cases k : key u <;> rw [k] at bad <;> contradiction

theorem denotes_key {r : Reading} {t : Typed} {d : Atom}
    (ht : (effective r).typed t) (den : data.Denotes (effective r) model t.datatype d) :
    d = .code (key t.datatype) := by
  rcases ht with ⟨mem,_⟩ | eq
  · obtain ⟨_,u,h,eq⟩ := den
    obtain ⟨hu,rfl⟩ := entry.mp h
    rw [same_key hu mem eq]
  · rw [eq] at den
    exact (outside den).elim

theorem typed_read {t : Typed} {x : Atom} (read : lexical (key t.datatype) t.text = some x) :
    assignment.typed t = realise x := by simp [assignment,read]

theorem typed_invalid {t : Typed} (bad : lexical (key t.datatype) t.text = none) :
    ¬ TypeOf model (assignment.typed t) rdfsLiteral := by
  rw [show assignment.typed t = nil by simp [assignment,bad]]
  exact nil_out

theorem xml_at (s : String) :
    data.xml (i := model) realise s =
    if s = spell s.length then some (Node.xml s.length) else none := by
  unfold Data.xml
  rw [xml_entry]
  change (lexical .xml s).map realise = _
  by_cases h : s = spell s.length
  · rw [if_pos h, (lexical_iff _ _ _).mpr ⟨by decide,h,rfl⟩]
    rfl
  · rw [if_neg h]
    simp [lexical,h]

theorem plain_literal {r : Reading} {p : Parameters model} (ht : SemanticTables model p)
    (a : Plain) (ha : (effective r).plain a) :
    TypeOf model (assignment.plain a) rdfsLiteral := by
  obtain ⟨n,rfl⟩ := ha
  have mem : xsdString ∈ datatypeNames := by decide +kernel
  apply (ht.vocabulary.datatype _ mem).2
  apply (extension _ mem _).mpr
  exact ⟨_,⟨n,rfl⟩,rfl⟩

theorem rdf (r : Reading) {p : Parameters model} (ht : SemanticTables model p) :
    Rdf (effective r) assignment (fun x => TypeOf model x rdfsLiteral) (data.xml realise) where
  names := rdfNames
  properties p _ _ h := by
    obtain ⟨q,eq,_⟩ := h
    exact (ip p).mpr ⟨q,eq⟩
  plain := plain_literal (r := r) ht
  distinct := by
    rintro _ _ ⟨m,rfl⟩ ⟨n,rfl⟩ eq
    change Node.string (spell m).length = Node.string (spell n).length at eq
    simp at eq
    rw [eq]
  xmlInjective := by
    intro s t y _ _ hs ht'
    rw [xml_at] at hs ht'
    split at hs <;> try contradiction
    split at ht' <;> try contradiction
    rename_i a b
    have eq := Node.xml.inj (Option.some.inj (hs.trans ht'.symm))
    exact a.trans ((congrArg spell eq).trans b.symm)
  xmlNotString := by
    intro s t y _ _ hs
    rw [xml_at] at hs
    split at hs <;> cases hs
    exact fun h => by cases h
  wellTyped := by
    intro t _ y hy
    rw [xml_at] at hy
    split at hy <;> cases hy
    rename_i h
    have mem : rdfXMLLiteral ∈ datatypeNames := by decide +kernel
    have hit : TypeOf model (.xml t.length) rdfXMLLiteral :=
      (extension _ mem _).mpr ⟨_,⟨t.length,rfl⟩,rfl⟩
    refine ⟨?_,(ht.vocabulary.datatype _ mem).2 _ hit,hit⟩
    exact typed_read (x := Atom.xml t.length)
      ((lexical_iff .xml _ _).mpr ⟨by decide,h,rfl⟩)
  illTyped := by
    intro t _ absent
    rw [xml_at] at absent
    split at absent <;> try contradiction
    rename_i h
    have bad : lexical .xml t = none := by simp [lexical,h]
    have out := typed_invalid (t := ⟨t,rdfXMLLiteral⟩) bad
    exact ⟨out,fun hit => out ((ht.vocabulary.datatype rdfXMLLiteral
      (by decide +kernel)).2 _ hit)⟩
  axioms := rdf_rows

#print axioms effective_valid
#print axioms outside
#print axioms rdf
end L4Factoidal.OWL.RdfBased.Model.Toy
