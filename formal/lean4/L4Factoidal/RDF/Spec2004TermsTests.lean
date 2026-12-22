/-
Controls for the 2004 RDF abstract syntax and vocabulary, and for
comparison with the shared RDF term representation.
-/
import L4Factoidal.RDF.Spec2004Terms

namespace L4Factoidal.RDF.Spec2004.TermTests

private def s : WfIri := ⟨"urn:s",rfl⟩
private def p : WfIri := ⟨"urn:p",rfl⟩
private def plain : Statement := ⟨.iri s,p,.plain ⟨"one",none⟩⟩
private def typed : Statement := ⟨.iri s,p,.typed ⟨"one",xsdString⟩⟩
private def integer : Statement := ⟨.bnode "s",p,.typed ⟨"01",xsdInteger⟩⟩
private def tagged : Statement := ⟨.iri s,p,.plain ⟨"un",some "fr"⟩⟩

-- Concepts §6.5.1. Different lexical forms can denote the same integer.
#guard plain != typed
#guard Object.typed ⟨"1",xsdInteger⟩ != Object.typed ⟨"01",xsdInteger⟩
#guard Object.plain ⟨"one",none⟩ != Object.plain ⟨"one",some "en"⟩
#guard Object.plain ⟨"one",some "en"⟩ != Object.plain ⟨"one",some "fr"⟩
#guard Object.bnode "urn:s" != Object.iri s
#guard Object.plain ⟨"urn:s",none⟩ != Object.iri s

-- Isolate the abstract-syntax conditions from the two external
-- standards by discharging their premises explicitly.
example (σ : Syntax) : ¬ (Plain.mk "text" (some "FR")).Valid σ := by
  intro h
  have lower := (h "FR" rfl).2
  contradiction

example (σ : Syntax) (tag : σ.languageTag "fr") :
    (Plain.mk "text" (some "fr")).Valid σ := by
  intro t ht
  have eq : "fr" = t := by simpa using ht
  exact eq ▸ ⟨tag,rfl⟩

example (σ : Syntax) (uri : σ.Reference xsdInteger) :
    (Typed.mk "no integer value" xsdInteger).Valid σ := uri

example (σ : Syntax) : ¬ σ.Reference ⟨"urn:\x7f",rfl⟩ := by
  intro h
  have control := (h.1 '\x7f' (by decide)).2
  exact (by decide : ¬ ('\x7f'.toNat < 0x7f ∨ 0x9f < '\x7f'.toNat)) control

-- Semantics §0.3. The datatype URI occurs internally only. The blank
-- node has no entry in the vocabulary.
private def ints : Graph2004 := Graph2004.singleton integer
private def names : Vocabulary :=
  ⟨fun i => i = p,fun _ => False,fun l => l = ⟨"01",xsdInteger⟩⟩

example : names.Covers ints :=
  (Vocabulary.covers_singleton integer).mpr ⟨True.intro,rfl,rfl⟩

example : ¬ ints.vocabulary.iri xsdInteger := by
  rintro ⟨t,ht,used⟩
  have eq : t = integer := ht
  subst t
  exact (by decide : ¬ (integer.s = .iri xsdInteger ∨ integer.p = xsdInteger ∨
    integer.o = .iri xsdInteger)) used

example : ints.vocabulary.typed ⟨"01",xsdInteger⟩ := ⟨integer,rfl,rfl⟩
example : ¬ names.Covers (ints.union (Graph2004.singleton plain)) := by
  intro h
  exact ((Vocabulary.covers_singleton plain).mp (Vocabulary.covers_union.mp h).2).2.2

example : (ints.union ints).union ints = ints := by rw [Graph2004.union_self,Graph2004.union_self]
example (g h : Graph2004) : (g.union h).vocabulary.Covers h :=
  (Vocabulary.covers_own _).mono fun _ mem => .inr mem

-- A language-tagged plain literal can be recovered. A datatype with
-- the spelling of a later reserved name has no untagged representation
-- of this form in the shared carrier.
example : Object.recover (tagged.o.project rfl) = some tagged.o :=
  (Object.recover_project _).mpr True.intro

example : ¬ (Object.typed ⟨"text",rdfLangString⟩).Projectable := fun h => h.1 rfl
example : ¬ (Object.typed ⟨"text",rdfDirLangString⟩).Projectable := fun h => h.2 rfl

private def bareGraph := Graph2004.singleton plain
private def typedGraph := Graph2004.singleton typed

private theorem bareOk : bareGraph.Projectable := by
  intro t ht
  have eq : t = plain := ht
  subst t
  exact True.intro

private theorem typedOk : typedGraph.Projectable := by
  intro t ht
  have eq : t = typed := ht
  subst t
  exact ⟨by decide,by decide⟩

/-- Even projecting a singleton graph can lose term identity. This
concerns graph equality, independently of any literal value mapping. -/
theorem graph_collision :
    bareGraph ≠ typedGraph ∧ bareGraph.project bareOk = typedGraph.project typedOk := by
  constructor
  · intro eq
    have mem : bareGraph plain := rfl
    rw [eq] at mem
    exact (by decide : plain ≠ typed) mem
  · apply GraphDen.ext
    intro t
    rw [Graph2004.mem_project_iff,Graph2004.mem_project_iff]
    constructor
    · rintro ⟨u,hu,eq⟩
      have same : u = plain := hu
      subst u
      exact ⟨typed,rfl,eq⟩
    · rintro ⟨u,hu,eq⟩
      have same : u = typed := hu
      subst u
      exact ⟨plain,rfl,eq⟩

#print axioms graph_collision

end L4Factoidal.RDF.Spec2004.TermTests
