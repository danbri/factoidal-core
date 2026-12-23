/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.3–4.5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Equality propagation for a restricted pair of original RDF/XML
documents. The exact string forms come from the checked syntax
fragment. The projection alone would not justify the entailment.
-/
import L4Factoidal.OWL.RdfBased.PlainXmlInput
import L4Factoidal.OWL.RdfBased.PlainVocabulary
import L4Factoidal.OWL.RdfBased.BlankKeyModel

namespace L4Factoidal.OWL.RdfBased.PlainXmlCheck
open L4Factoidal.RDF Spec2004 PlainXmlInput
open EqualityPropagationCheck (graph)

/-- The base is the retrieval IRI for both input documents. The two
XML trees have independent scopes. Check the graph certificates before
reparsing so an inapplicable rule costs no extra XML reads. -/
def check (base premise goal : String) (xs ys : List Triple) : Bool :=
  ys.any (fun t => t.o.toSubject?.isNone) &&
  EqualityPropagationCheck.check (decode xs) (decode ys) &&
  (AliasJointData.check xs || BlankKeyModel.check xs) &&
  accepts base premise xs && accepts base goal ys

variable {base premise goal : String} {xs ys xs' ys' : List Triple}

theorem check_congr (source : ∀ t, t ∈ xs ↔ t ∈ xs') (target : ∀ t, t ∈ ys ↔ t ∈ ys') :
    check base premise goal xs ys = check base premise goal xs' ys' := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,Bool.and_eq_true,List.any_eq_true,target,
    EqualityPropagationCheck.check_congr (decode_congr source) (decode_congr target),
    AliasJointData.check_congr source,BlankKeyModel.check_congr source,
    accepts_congr source,accepts_congr target]

private theorem models {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (r : Reading) (multiple : Bool)
    (ok : (AliasJointData.check xs || BlankKeyModel.check xs) = true)
    (g : Graph2004) (pg : g.Projectable) (eq : g.project pg = .ofList xs) :
    Rdf2004.Consistent
      (JointDatatypes.rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r)
      multiple (· = g) := by
  rcases Bool.or_eq_true_iff.mp ok with alias | key
  · exact ((AliasJointData.sound xml r multiple alias).2 g pg eq).2
  · exact ((BlankKeyModel.sound xml r multiple key).2 g pg eq).2

/-- The entailment does not depend on a chosen datatype map. The
syntax guard restricts the actual RDF 2004 terms it concerns. -/
theorem entails {A : Type} (D : Rdf2004.Specification A) (multiple : Bool)
    (ok : check base premise goal xs ys = true) :
    Faithful base premise xs ∧ Faithful base goal ys ∧
    Rdf2004.Entails D multiple (· = graph (decode xs)) (· = graph (decode ys)) := by
  simp only [check,Bool.and_eq_true] at ok
  exact ⟨PlainXmlInput.sound ok.1.2,PlainXmlInput.sound ok.2,
    (EqualityPropagationCheck.sound ok.1.1.1.2).entails D multiple⟩

/-- Supply consistency at the same joint map as the entailment.
Quantify over every projectable preimage without typed xsd:string.
A counterexample in EqualityPropagationTests rules out erasing the
two Unambiguous hypotheses. -/
theorem sound {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (r : Reading) (multiple : Bool) (ok : check base premise goal xs ys = true) :
    Faithful base premise xs ∧ Faithful base goal ys ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.Unambiguous → g.project pg = .ofList xs →
    ∀ (h : Graph2004) (ph : h.Projectable), h.Unambiguous → h.project ph = .ofList ys →
      Rdf2004.ValidReading
        (JointDatatypes.rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r)
        multiple .positive (· = g) (· = h) := by
  obtain ⟨left,right,ent⟩ := entails
    (JointDatatypes.rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r)
    multiple ok
  refine ⟨left,right,?_⟩
  intro g pg ug eq h ph uh proj
  have proof := ok
  simp only [check,Bool.and_eq_true] at proof
  refine Rdf2004.valid_positive_iff.mpr ⟨?_,models xml r multiple proof.1.1.2 g pg eq⟩
  rwa [left.unique pg ug eq,right.unique ph uh proj]

/-- Forgetting the syntax evidence would be unsound for *every*
successful check. The same projected premise has a consistent
reading that omits a bare literal required by the goal. -/
theorem projection_limit {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (r : Reading) (multiple : Bool) (ok : check base premise goal xs ys = true) :
    ∃ (u : Graph2004) (pu : u.Projectable), u.project pu = .ofList xs ∧
      ¬ u.Unambiguous ∧
      let D := JointDatatypes.rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      Rdf2004.Consistent D multiple (· = u) ∧
        ¬ Rdf2004.Entails D multiple (· = u) (· = graph (decode ys)) := by
  let D := JointDatatypes.rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
  obtain ⟨src,_,ent⟩ := entails D multiple ok
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨s,mem⟩ := contains_plain ok.2 ok.1.1.1.1
  obtain ⟨u,pu,eq,sat,fails⟩ := PlainVocabulary.projection_limit (D := D)
    (multiple := multiple) src.projectable mem
    (fun u pu e => models xml r multiple ok.1.1.2 u pu (e.trans src.projection))
  have proj := eq.trans src.projection
  refine ⟨u,pu,proj,?_,sat,fails⟩
  intro un
  apply fails
  rwa [src.unique pu un proj]

#print axioms projection_limit
#print axioms check_congr
#print axioms entails
#print axioms sound
end L4Factoidal.OWL.RdfBased.PlainXmlCheck
