/-
A model certificate for string-valued assertions, and counterexamples
to entailments with changed string values. OWL 2 RDF-Based Semantics,
Definitions 4.2–4.5, Tables 5.9 and 5.13.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Choose identity as the interpretation of each fresh predicate. Map
other fresh names to a common string value. The checker considers all
triples in the input and uses one interpretation throughout. It does
not require the input to use any special IRI or literal spelling.
-/
import L4Factoidal.OWL.RdfBased.ProjectedLiterals
import L4Factoidal.OWL.RdfBased.SharedValueCheck

namespace L4Factoidal.OWL.RdfBased.LiteralAliasCheck
open L4Factoidal.RDF Spec2004 RL VocabularyTables

def predicate (xs : List Triple) (u : WfIri) : Bool := xs.any fun t => t.p == u

def property (role : WfIri → Bool) : Subject → Bool
  | .iri u => decide (Rename.keep u = false ∧ role u = true)
  | .bnode _ => false

def individual (role : WfIri → Bool) : Subject → Bool
  | .iri u => decide (Rename.keep u = false ∧ role u = false)
  | .bnode _ => false

def accepts (role : WfIri → Bool) (s : String) (t : Triple) : Bool :=
  match t.o with
  | .iri c => decide (t.p = rdfType ∧
      (c = owlThing ∨ c = owlOntology ∨ property role t.s = true ∧
        (c = owlInverseFunctionalProperty ∨ c = owlObjectProperty ∨
          c = owlAnnotationProperty ∨ c = owlFunctionalProperty)))
  | .literal w => decide (individual role t.s = true ∧ property role (.iri t.p) = true ∧
      w.val.datatype = xsdString ∧ JointReadable.check ⟨w.val.lexicalForm,xsdString⟩ = true ∧
      w.val.lexicalForm = s)
  | _ => false

def fails (role : WfIri → Bool) (s : String) (t : Triple) : Bool :=
  match t.o with
  | .literal w => decide (individual role t.s = true ∧ property role (.iri t.p) = true ∧
      w.val.datatype = xsdString ∧ JointReadable.check ⟨w.val.lexicalForm,xsdString⟩ = true ∧
      w.val.lexicalForm ≠ s)
  | _ => false

def proposal (xs : List Triple) (s : String) : Bool :=
  AliasProjection.compatible xs && ProjectedLiterals.check xs && xs.all (accepts (predicate xs) s)

def someText (xs : List Triple) (test : String → Bool) : Bool :=
  xs.any fun t => match t.o with
    | .literal w => test w.val.lexicalForm
    | _ => false

def check (xs : List Triple) : Bool := someText xs (proposal xs)

def paired (xs ys : List Triple) : Bool := check xs && SharedValueCheck.consequence xs ys

def counter (xs ys : List Triple) : Bool :=
  check ys && someText xs (fun s => proposal xs s && ys.any (fails (predicate xs) s))

variable {xs ys xs' ys' : List Triple}

private theorem predicate_congr (same : ∀ t, t ∈ xs ↔ t ∈ xs') :
    predicate xs = predicate xs' := by
  funext u
  apply Bool.eq_iff_iff.mpr
  simp only [predicate,List.any_eq_true,same]

private theorem proposal_congr (same : ∀ t, t ∈ xs ↔ t ∈ xs') :
    proposal xs = proposal xs' := by
  funext s
  apply Bool.eq_iff_iff.mpr
  simp only [proposal,AliasProjection.compatible_congr same,ProjectedLiterals.check_congr same,
    Bool.and_eq_true,List.all_eq_true,predicate_congr same,same]

private theorem someText_congr (same : ∀ t, t ∈ xs ↔ t ∈ xs') :
    someText xs = someText xs' := by
  funext test
  apply Bool.eq_iff_iff.mpr
  simp only [someText,List.any_eq_true,same]

/-- Extensionality.
Says: model search depends only on the graph.
Does not say: every consistent graph is recognised. -/
theorem check_congr (same : ∀ t, t ∈ xs ↔ t ∈ xs') : check xs = check xs' := by
  rw [check,check,someText_congr same,proposal_congr same]

/-- Extensionality.
Says: the paired result is invariant under reordering and repetition.
Does not say: the RDF 2004 preimage is unique. -/
theorem paired_congr (src : ∀ t, t ∈ xs ↔ t ∈ xs') (dst : ∀ t, t ∈ ys ↔ t ∈ ys') :
    paired xs ys = paired xs' ys' := by
  rw [paired,paired,check_congr src,SharedValueCheck.consequence_congr src dst]

/-- Extensionality.
Says: countermodel search depends only on the two graphs.
Does not say: the search is complete. -/
theorem counter_congr (src : ∀ t, t ∈ xs ↔ t ∈ xs') (dst : ∀ t, t ∈ ys ↔ t ∈ ys') :
    counter xs ys = counter xs' ys' := by
  have any : (fun p => ys.any p) = (fun p => ys'.any p) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,dst]
  simp only [counter,check_congr dst,someText_congr src,proposal_congr src,
    predicate_congr src,show List.any ys = List.any ys' from any]

#print axioms check_congr
#print axioms paired_congr
#print axioms counter_congr
end L4Factoidal.OWL.RdfBased.LiteralAliasCheck
