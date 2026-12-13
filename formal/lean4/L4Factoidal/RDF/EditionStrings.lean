/-
RDF 1.1 and RDF 1.2 Semantics §7.1, xsd:string.
https://www.w3.org/TR/2014/REC-rdf11-mt-20140225/#D_interpretations
https://www.w3.org/TR/2026/CRD-rdf12-semantics-20261210/#D_interpretations

Connect the edition-specific checks to the two independent lexical
spaces. Include the inner object of a triple term at any finite depth.
-/
import L4Factoidal.RDF.Edition
import L4Factoidal.RDF.Spec11RangeExamples
import L4Factoidal.RDF.Spec12Examples

namespace L4Factoidal.RDF

namespace Spec11

theorem stringClash11_unsat {xs : Graph} {ok : xs.isRdf11 = true}
    {r : Regime} {D : List WfIri} (h : Edition.stringClash11 .v11 r D xs = true)
    (i : DModel stringsBool) : ¬ TrueIn i (Graph11.ofList xs ok) := by
  obtain ⟨t, ht, hit⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).2
  obtain ⟨l, hl, bad⟩ := List.any_eq_true.mp hit
  rintro ⟨_, sat⟩
  have hd := (sat t ht).1
  cases ho : t.o <;> rw [ho] at hl hd
  case iri | bnode => contradiction
  case tripleTerm => exact hd
  case literal lit =>
    obtain rfl := List.mem_singleton.mp hl
    obtain ⟨dt, invalid⟩ := Bool.and_eq_true_iff.mp bad
    apply string_undefined (eq_of_beq dt) _ hd
    intro hvalid
    change lit.val.lexicalForm.toList.all XML.isXmlChar = true at hvalid
    rw [hvalid] at invalid
    contradiction

#print axioms stringClash11_unsat

end Spec11

namespace Spec12
open Witness

theorem string_bad_iff {l : WfLiteral} (dt : l.val.datatype = xsdString) :
    literalIllFormed [xsdString] l.val = true ↔ ¬ StringLexical l.val.lexicalForm := by
  rw [literalIllFormed, dt]
  change (!l.val.lexicalForm.toList.all (XML.XmlVersion.isChar .v11)) = true ↔ _
  simp [StringLexical, StringChar, XML.XmlVersion.isChar, XML.XmlVersion.isCharCode,
    XML.isXml11CharCode, and_assoc]

/-- An undefined inner object prevents the whole term from denoting. -/
theorem value_missing {i : Model} (a : Assignment i) {l : WfLiteral} (missing : i.IL l = none) :
    ∀ t : Term, l.val ∈ t.mentionedLiterals → value i a t = none
  | .iri _, h | .bnode _, h => by contradiction
  | .literal l', h => by
    have eq : l = l' := Subtype.ext (List.mem_singleton.mp h)
    subst l'
    exact missing
  | .tripleTerm s p o, h => by rw [value, value_missing a missing o h]; rfl

/-- For a singleton D only the xsd:string part of the map constrains IL. -/
noncomputable def stringOnly : DatatypeMap :=
  { strings with recognises := fun d => d = xsdString }

/-- A D-interpretation satisfying every triple whose terms denote.
This construction is for D-entailment alone. RDF and RDFS add constraints
on property extensions. -/
noncomputable def universal : DModel stringOnly := by
  classical
  exact {
    model.toModel with
    IEXT := fun _ _ _ => True
    extension := fun _ => ⟨trivial, trivial, trivial⟩
    IL := fun l => if l.val.datatype = xsdString then
      (lexical l).map Resource.val else some .top
    literal := fun _ => trivial
    embed := Resource.val
    inject := fun _ _ h => Resource.val.inj h
    resourceValue := fun _ => trivial
    identifies := by intro d h _ _; change d = xsdString at h; subst d; rfl
    denotes := by intro l h; change l.val.datatype = xsdString at h; rw [if_pos h]; rfl }

private theorem defined (a : Assignment universal.toModel) :
    ∀ t : Term, termIllTypedMention [xsdString] t = false →
      ∃ v, value universal.toModel a t = some v
  | .iri k, _ => ⟨_, rfl⟩
  | .bnode b, _ => ⟨_, rfl⟩
  | .literal l, h => by
    classical
    by_cases dt : l.val.datatype = xsdString
    · have good : StringLexical l.val.lexicalForm := by
        apply Classical.byContradiction
        intro bad
        have ill := (string_bad_iff dt).mpr bad
        simp [termIllTypedMention, Term.mentionedLiterals, ill] at h
      refine ⟨Resource.val (.string l.val.lexicalForm), ?_⟩
      rw [value, universal.denotes l dt]
      simp [stringOnly, strings, lexical, dt, good, universal]
      rfl
    · refine ⟨Resource.top, ?_⟩
      simp [value, universal, dt]
  | .tripleTerm s p o, h => by
    obtain ⟨v, hv⟩ := defined a o h
    rw [value, hv]
    exact ⟨_, rfl⟩

theorem ill_missing {D : List WfIri} {i : Model} (a : Assignment i)
    (rejects : ∀ l : WfLiteral, literalIllFormed D l.val = true → i.IL l = none)
    (t : Term) (h : termIllTypedMention D t = true) : value i a t = none := by
  obtain ⟨l, hl, ill⟩ := List.any_eq_true.mp h
  have wf : ∀ x : Term, l ∈ x.mentionedLiterals → literalWf l = true := by
    intro x
    induction x with
    | iri | bnode => intro hx; contradiction
    | tripleTerm _ _ _ ih => exact ih
    | literal k => intro hx; rw [List.mem_singleton.mp hx]; exact k.property
  exact value_missing a (rejects ⟨l, wf t hl⟩ ill) t hl

private theorem rejects_string (i : DModel stringOnly) (l : WfLiteral)
    (bad : literalIllFormed [xsdString] l.val = true) : i.IL l = none := by
  have dt : l.val.datatype = xsdString :=
    List.mem_singleton.mp (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp bad).1)
  rw [i.denotes l dt]
  simp [stringOnly, strings, lexical, dt, (string_bad_iff dt).mp bad]

/-- Exact consistency decision for D = {xsd:string}, including nested terms. -/
theorem stringOnly_iff (xs : Graph) :
    Edition.inconsistent? .v12 .d [xsdString] xs = some false ↔
      ∃ i : DModel stringOnly, Satisfies i.toModel (GraphDen.ofList xs) := by
  rw [Edition.inconsistent12, Option.some.injEq]
  change hasIllFormedLiteral [xsdString] xs = false ↔ _
  constructor
  · intro h
    let a : Assignment universal.toModel := fun _ => ⟨.top, trivial⟩
    refine ⟨universal, a, fun t ht => ?_⟩
    obtain ⟨v, hv⟩ := defined a t.o ((Bool.not_eq_true _).mp (List.any_eq_false.mp h t ht))
    exact ⟨v, hv, trivial⟩
  · rintro ⟨i, a, sat⟩
    apply List.any_eq_false.mpr
    intro t ht
    obtain ⟨v, hv, _⟩ := sat t ht
    intro h
    rw [ill_missing a (rejects_string i) t.o h] at hv
    contradiction

#print axioms string_bad_iff
#print axioms value_missing
#print axioms stringOnly_iff

end Spec12

namespace Edition.Tests
open L4Factoidal.RDFS

private def graph (l : WfLiteral) : Graph := [⟨.iri rdfNil, rdfValue, .literal l⟩]
private def nul := graph (Literal.string "\x00")
private def ctrl := graph (Literal.string "\x01")
private def interior : Graph := [⟨.iri rdfNil, rdfValue,
  .tripleTerm (.iri rdfNil) rdfValue (.tripleTerm (.iri rdfNil) rdfValue
    (.literal (Literal.string "\x00")))⟩]

#guard inconsistent? .v11 .rdf [] nul == some true
#guard inconsistent? .v12 .rdf [] nul == some true
#guard inconsistent? .v11 .d [xsdString] ctrl == some true
#guard inconsistent? .v12 .d [xsdString] ctrl == some false
#guard inconsistent? .v11 .rdf [] ctrl == some true
#guard inconsistent? .v12 .rdf [] ctrl == some false
#guard inconsistent? .v11 .simple [xsdString] nul == some false
#guard inconsistent? .v12 .d [] nul == some false
#guard inconsistent? .v11 .d [xsdString] interior == none
#guard inconsistent? .v12 .d [xsdString] interior == some true
#guard inconsistent? .v12 .rdf [] (graph (Literal.langString "\x00" "fr")) == some false
#guard entails? .v11 .rdf [] ctrl nul == some true
#guard entails? .v12 .rdf [] ctrl nul == some false

end Edition.Tests
end L4Factoidal.RDF
