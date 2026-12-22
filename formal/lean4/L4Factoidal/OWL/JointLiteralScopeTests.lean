/-
Lexical obligations of Direct DL test inputs in the W3C OWL 2 catalogue.
https://www.w3.org/TR/2012/REC-owl2-test-20121211/

The XML strings below are the lexical forms returned by the readers.
The proofs concern those forms. XML parsing, canonicalisation and the
language grammar are independent obligations.
-/
import L4Factoidal.OWL.JointLiteralScope
import L4Factoidal.OWL.XmlLiteralCheck

namespace L4Factoidal.OWL.JointLiteralScope.Tests
open L4Factoidal.RDF DS Struct RdfBased.JointDatatypes

private def xml (text : String) : WfLiteral := ⟨⟨text,rdfXMLLiteral,none,none⟩,rfl⟩
private def noneRequired : Support := ⟨[],[]⟩
private def english : Support := ⟨[],["en"]⟩

/-! ## WebOnt-miscellaneous-001 and FS2RDF-literals-ar -/

-- The first two terms are labels in the RDF/XML wine ontology.
-- The same labels also occur via imports in 002 and 011.
-- Annotations have separate §5.7 syntax checks, even when they
-- contribute no Direct Semantics truth conditions.
def wine : WfLiteral := ⟨⟨"wine",rdfLangString,some "en",none⟩,rfl⟩
def vin : WfLiteral := ⟨⟨"vin",rdfLangString,some "fr",none⟩,rfl⟩
def plainFS := Strings.typed "No use of rdf:PlainLiteral in old rdf serializations@en"

#guard supportOf wine == english
#guard supportOf vin == ⟨[],["fr"]⟩
#guard supportOf plainFS == english
#guard check english plainFS
#guard !check noneRequired plainFS
#guard !check english vin
#guard check english (Strings.typed "name@example.org@en")
#guard check noneRequired (Strings.typed "name@example.org@")
#guard !check english (Strings.typed "en")
#guard !check english (Strings.typed "a@EN")
#guard check ⟨[],["EN"]⟩ (Strings.typed "a@EN")
#guard !check english ⟨⟨"wine",rdfDirLangString,some "en",some .ltr⟩,rfl⟩

variable (o : Options)
private noncomputable abbrev vocab := DL.allNames (direct o)

theorem labels (en : o.tags.langtag "en") (fr : o.tags.langtag "fr") :
    (vocab o).literals wine ∧ (vocab o).literals vin := by
  have valid : Support.Valid ⟨[],["en","fr"]⟩ o := by
    simp [Support.Valid,en,fr]
  exact ⟨sound o valid (by decide +kernel),sound o valid (by decide +kernel)⟩

theorem plainFS_scope (en : o.tags.langtag "en") : (vocab o).literals plainFS := by
  let L := (strings o).lift (inclusion o)
  exact ⟨_,L.value_tagged (s := "No use of rdf:PlainLiteral in old rdf serializations")
    (t := "en") (by decide +kernel) en⟩

/-- The Functional Syntax reader preserves unused declarations, the
empty element syntax and the final whitespace in this typed literal.
No replacement by a canonicalised spelling is licensed at this stage. -/
def xmlFS : String :=
  "<rdf:RDF\n" ++
  "    xmlns:ex=\"http://example.org/\"\n" ++
  "    xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n" ++
  "    xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"\n" ++
  "    xmlns:xsd=\"http://www.w3.org/2001/XMLSchema#\"\n" ++
  "    >\n" ++
  "  <owl:Ontology></owl:Ontology>\n" ++
  "  <rdf:Description rdf:about=\"http://example.org/a\">\n" ++
  "    <owl:differentFrom rdf:resource=\"http://example.org/b\"/>\n" ++
  "  </rdf:Description>\n" ++
  " </rdf:RDF>\n" ++
  " "

#guard supportOf (xml xmlFS) == ⟨[xmlFS],[]⟩
#guard !check noneRequired (xml xmlFS)

theorem xmlFS_scope : (vocab o).literals (xml xmlFS) ↔ o.xml.lexical xmlFS :=
  xml_iff o xmlFS

theorem xmlFS_rejected (bad : ¬ o.xml.exclusiveWithComments xmlFS) :
    ¬ (vocab o).literals (xml xmlFS) :=
  fun valid => bad (((xmlFS_scope o).mp valid).2.1)

/-! ## WebOnt-miscellaneous-202, 203 and 204 -/

/-- Both parseType="Literal" objects of 202 have this form. -/
def diagram : String :=
  "<br xmlns=\"http://www.w3.org/1999/xhtml\"></br>\n" ++
  "<img xmlns=\"http://www.w3.org/1999/xhtml\" alt=\"Venn diagram\" " ++
  "longdesc=\"vn.html\" src=\"vn.png\" title=\"Venn\"></img>"

def first203 := "\n" ++ diagram ++ "\n\n"
def second203 := diagram ++ "\n"

-- xml:lang is part of the XML content and creates no PlainLiteral obligation.
def first204 := "<span xmlns=\"http://www.w3.org/1999/xhtml\" xml:lang=\"en\">\n        <b>Good!</b></span>"
def second204 := "<span xmlns=\"http://www.w3.org/1999/xhtml\" xml:lang=\"en\">\n        <b>Bad!</b></span>"

#guard supportOf (xml first204) == ⟨[first204],[]⟩
#guard !check ⟨[diagram],[]⟩ (xml second203)
#guard !check ⟨[first204],["en"]⟩ (xml second204)
#guard check ⟨[first203,second203],[]⟩ (xml second203)

theorem scope202 (ok : o.xml.lexical diagram) : (vocab o).literals (xml diagram) := by
  have valid : Support.Valid ⟨[diagram],[]⟩ o := by simp [Support.Valid,ok]
  exact sound o valid (by decide +kernel)

/-- The three logical premises for a functional data property clash.
The anonymous subject is shared by both assertions. -/
def pair (p : WfIri) (s t : String) : List Axiom :=
  [.functionalDataProperty [] p,
   .dataPropertyAssertion [] p (.anon "individual") (xml s),
   .dataPropertyAssertion [] p (.anon "individual") (xml t)]

private theorem mismatch {p : WfIri} {s t : String}
    (left : o.xml.lexical s) (right : o.xml.lexical t)
    (found : XmlLiteralCheck.check (pair p s t) = true) :
    ¬ Satisfiable (vocab o) (fun a => a ∈ pair p s t) := by
  have laws : XmlLiteral.Laws o.xml (fun x => ∃ a, x = Sum.inl a) (direct o) := by
    unfold direct RdfBased.Assembly.Input.joint
    apply XmlLiteral.laws
  apply XmlLiteralCheck.sound _ _ laws.injective found
  simp only [pair,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨True.intro,⟨True.intro,True.intro,(xml_iff o s).mpr left⟩,
    True.intro,True.intro,(xml_iff o t).mpr right⟩

def fp203 : WfIri :=
  ⟨"http://www.w3.org/2002/03owlt/miscellaneous/inconsistent203#fp",rfl⟩
def fp204 : WfIri :=
  ⟨"http://www.w3.org/2002/03owlt/miscellaneous/inconsistent204#fp",rfl⟩

theorem inconsistent203 (left : o.xml.lexical first203) (right : o.xml.lexical second203) :
    ¬ Satisfiable (vocab o) (fun a => a ∈ pair fp203 first203 second203) :=
  mismatch o left right (by decide +kernel)

theorem inconsistent204 (left : o.xml.lexical first204) (right : o.xml.lexical second204) :
    ¬ Satisfiable (vocab o) (fun a => a ∈ pair fp204 first204 second204) :=
  mismatch o left right (by decide +kernel)

#print axioms labels
#print axioms plainFS_scope
#print axioms xmlFS_scope
#print axioms xmlFS_rejected
#print axioms scope202
#print axioms inconsistent203
#print axioms inconsistent204
end L4Factoidal.OWL.JointLiteralScope.Tests
