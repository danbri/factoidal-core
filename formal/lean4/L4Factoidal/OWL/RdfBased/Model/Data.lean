/-
An example parameter for the interpretation conditions, independent of
the table model. The names are those of Table 3.3. The external
meanings are deliberately small substitutes. In particular, most
names share a value space and have no lexical forms or facets. This
is a consistency test of the *interface*, not an XSD or XML model.
-/
import L4Factoidal.OWL.RdfBased.Rdf2004

namespace L4Factoidal.OWL.RdfBased.Model.Toy
open L4Factoidal.RDF Spec2004 RL VocabularyTables
open DatatypeMaps (Datatype Reference)

inductive Space
  | natural | xml | string | other
  deriving DecidableEq

def key (u : WfIri) : Space :=
  if u = xsdNonNegativeInteger then .natural
  else if u = rdfXMLLiteral then .xml
  else if u = xsdString then .string
  else .other

inductive Atom
  | code (k : Space)
  | number (n : Nat)
  | xml (n : Nat)
  | plain (l : Plain)

def spell (n : Nat) := String.ofList (List.replicate n 'a')

@[simp] theorem length_spell (n) : (spell n).length = n := by simp [spell]

def val : Space → Nat → Atom
  | .natural | .other => Atom.number
  | .xml => Atom.xml
  | .string => fun n => Atom.plain ⟨spell n,none⟩

def lexical (k : Space) (s : String) : Option Atom :=
  if k ≠ .other ∧ s = spell s.length then some (val k s.length) else none

theorem lexical_iff (k : Space) (s : String) (x : Atom) :
    lexical k s = some x ↔ k ≠ .other ∧ s = spell s.length ∧ val k s.length = x := by
  unfold lexical
  split
  · rename_i h
    exact ⟨fun e => ⟨h.1,h.2,Option.some.inj e⟩,fun a => congrArg some a.2.2⟩
  · rename_i h
    exact ⟨by intro e; contradiction,fun a => (h ⟨a.1,a.2.1⟩).elim⟩

def dt (k : Space) : Datatype Atom where
  value x := ∃ n, val k n = x
  lexical := lexical k
  inSpace s x h := ⟨s.length,((lexical_iff k s x).mp h).2.2⟩
  facet _ _ := False
  restricts _ _ _ := False
  subset _ _ _ h := h.elim

def ref : Reference Atom where
  meaning u := dt (key u)
  facets _ _ _ _ h := h.elim
  values _ _ _ _ h := h.elim
  nat := Atom.number
  injective _ _ := Atom.number.inj
  nonnegative _ := Iff.rfl

def mapping (u : WfIri) : Option (Datatype Atom) :=
  if u ∈ datatypeNames then some (dt (key u)) else none

theorem mapped {u d} : mapping u = some d ↔ u ∈ datatypeNames ∧ dt (key u) = d := by
  unfold mapping
  split <;> simp_all

def data : Data Atom where
  entry u := if u ∈ datatypeNames then some (.code (key u)) else none
  plain := Atom.plain
  value
    | .code k => (dt k).value
    | _ => fun _ => False
  lexical
    | .code k => lexical k
    | _ => fun _ => none
  plain_injective _ _ := Atom.plain.inj
  inSpace := by
    intro u d h
    split at h
    · cases h
      exact (dt _).inSpace
    · contradiction

theorem entry {u d} : data.entry u = some d ↔ u ∈ datatypeNames ∧ Atom.code (key u) = d := by
  change (if _ then some _ else none) = _ ↔ _
  split <;> simp_all

def scope : XmlScope Atom where
  schema x := ∀ n, x ≠ .xml n
  other _ := False
  related _ := False

theorem xml_entry : data.entry rdfXMLLiteral = some (.code .xml) :=
  entry.mpr ⟨by decide,rfl⟩

theorem xml (reading : Reading) :
    data.Xml (fun s => s = spell s.length) (scope.excluded data reading) where
  present := ⟨_,xml_entry⟩
  domain d hd s := by
    have eq := Option.some.inj (xml_entry.symm.trans hd)
    subst d
    change _ ↔ ∃ x, lexical .xml s = some x
    simp [lexical_iff]
  injective d hd s t x hs ht := by
    have eq := Option.some.inj (xml_entry.symm.trans hd)
    subst d
    obtain ⟨_,a,b⟩ := (lexical_iff .xml s x).mp hs
    obtain ⟨_,c,e⟩ := (lexical_iff .xml t x).mp ht
    exact a.trans ((congrArg spell (Atom.xml.inj (b.trans e.symm))).trans c.symm)
  onto := by
    intro d hd x hx
    have eq := Option.some.inj (xml_entry.symm.trans hd)
    subst d
    obtain ⟨n,rfl⟩ := hx
    exact ⟨spell n,(lexical_iff .xml _ _).mpr (by simp)⟩
  strings := by
    intro d hd t hx
    have eq := Option.some.inj (xml_entry.symm.trans hd)
    subst d
    obtain ⟨n,h⟩ := hx
    cases h
  disjoint := by
    intro d hd x excluded hx
    have eq := Option.some.inj (xml_entry.symm.trans hd)
    subst d
    obtain ⟨n,rfl⟩ := hx
    rcases excluded with h | ⟨_,h | ⟨u,a,ha,diff,_,v⟩⟩
    · exact h n rfl
    · exact h.elim
    obtain ⟨_,rfl⟩ := entry.mp ha
    obtain ⟨m,hm⟩ := v
    cases hk : key u <;> rw [hk] at hm <;> try cases hm
    exact diff (by rw [hk]; exact xml_entry)

def spec (absolute : WfIri → Prop) (reading : Reading) : Rdf2004.Specification Atom where
  absoluteIRI := absolute
  languageTag _ := False
  canonical s := s = spell s.length
  reading := reading
  scope := scope
  data := data
  xml := xml reading
  ref := ref
  map := mapping
  standard u hu := ⟨_,mapped.mpr ⟨hu,rfl⟩,fun _ => Iff.rfl,fun _ => rfl,
    fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
  entries u := by simp [data,mapping]
  meaning := by
    intro u d h
    obtain ⟨hu,rfl⟩ := mapped.mp h
    exact ⟨_,entry.mpr ⟨hu,rfl⟩,fun _ => Iff.rfl,fun _ => rfl⟩
  schemaIncludes := by
    intro u _ pre x hx n equal
    obtain ⟨m,rfl⟩ := hx
    have ne : u ≠ rdfXMLLiteral := by
      rintro rfl
      exact (by decide +kernel : ¬ rdfXMLLiteral.val.startsWith "http://www.w3.org/2001/XMLSchema#") pre
    unfold key at equal
    simp only [if_neg ne] at equal
    split at equal <;> try split at equal
    all_goals cases equal
  strings s x h := by
    obtain ⟨_,a,b⟩ := (lexical_iff .string s x).mp h
    exact b.symm.trans (congrArg (fun t => Atom.plain ⟨t,none⟩) a.symm)
  real s := by
    change lexical (key Rdf2004.realName) s = none
    rw [show key Rdf2004.realName = .other by decide +kernel]
    simp [lexical]

#print axioms xml
#print axioms spec
end L4Factoidal.OWL.RdfBased.Model.Toy
