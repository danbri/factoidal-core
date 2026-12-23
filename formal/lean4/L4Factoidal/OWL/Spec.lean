/-
Independent OWL 2 definitions, second edition (11 December 2012).

* StructuralSpec describes syntax trees, ontology sets and imports.
* OntologyDocuments models the shared 2009 and 2012 publication and
  versioning conventions and the document identity rule for redirects.
* GlobalOrderPaths characterises the strict comparisons imposed by
  §11.2, including paths through inverse expressions.
* FamilyAnonymous and FamilyGlobal derive the 2012 global conditions
  for each standardised-apart import closure. Anonymous2009 separately
  specifies the first edition's existential forest.
* RootedExtension and AnonymousEditions compare the forest clauses.
  GlobalEditions combines the global restrictions by OWL 2 reference.
* ProfileReadings defines test membership with independently resolved
  input families, including the possibility of alternative mappings.
* ProfileInputFailure lifts an impossible canonical parsing to a test
  containing that document, across every admissible family.
* MappingClassFailure and MappingInverseFailure track type triples
  that no class assignment or anonymous property expression can consume.
* MappingEquivalenceEdge and MappingRepeatedIntersection prove necessary
  readings of particular graph patterns. ArityObstruction and
  MappingArityFailure exclude every CP 6 candidate for those patterns
  under their declaration and import conditions.
* StructuralEquivalence gives recursive UML identities.
* StructuralArity checks multiplicities at every structural node.
* DLImports combines source, typing and global restrictions for each
  resolved imports closure. See Struct.DL.Family.Conditions.
* TypingExtension characterises exactly when adding declarations
  suffices for §5.8.1, independently of the remaining DL conditions.
* FamilySyntax separates requirements inherited from the importer's
  closure from the conditions to verify at each imported source.
* DirectSemantics interprets structural objects over arbitrary domains.
* CorrespondenceObjects and CorrespondenceRanges compare class and
  data range membership between two given interpretations. The
  correspondence laws for axioms separate typing, Direct truth and
  the conditions on resources outside the embedded domains.
  CorrespondenceReduct constructs a Direct interpretation from an
  RDF-Based interpretation at a shared standard datatype map.
  CorrespondenceValues derives the literal and facet agreements.
* DirectTestInputs relates normative test documents to reasoning tasks.
* DirectTestForms distinguishes semantic agreement across normative
  forms from obtaining a reading for each document of the right role.
* StandaloneIdentity determines the axiom identities in the closure
  of a standalone document. DirectDocument requires the syntax,
  populated family and scoped theory to agree for a selected input.
  DirectRdfDocument proves equivalence with the RDF/XML relation on
  either reading of Table 5, including each required task role.
* DirectConsistencyReduction relates consistency tests to entailment
  of an inconsistent target and gives the required answer polarity.
* DirectVocabularyExtension proves vocabulary independence for scoped
  readings over one datatype map, including the key conditions.
* DirectEquivalenceChains relates n-ary equivalences to adjacent pairs.
* DirectProjection proves when declaration and annotation erasure
  preserves consistency and entailment.
* DirectBooleanClasses gives pointwise laws for class membership.
* NumericRangeBounds relates integer ranges to data cardinality.
* DirectRangeBounds proves sharp bounds for exact cardinalities over
  integer range intersections under both Direct Semantics editions.
* DirectExactBounds splits an exact count into its minimum and
  maximum in subclass and equivalence axioms.
* NumericEnumeration counts the distinct values of an integer injection.
* DirectDistinctSuccessors gives lower bounds from pairwise inequality.
* DirectDataExistence connects the zero and one bounds to existence.
* DirectDisjointBounds adds counts of disjoint successor sets.
* DirectFunctionalEquivalence characterises properties forced to
  take a single fixed value on their common domain.
* DirectNominalRelations derives symmetry and transitivity under
  constraints on the range and its loops.
* DirectSharedSuccessor gives conditions for sharing a witness
  between existential restrictions at the same subject.
* DirectEnumerationPair characterises consistency when two data
  values are required and an enumeration permits at most two.
* DirectNominalClauses relates binary enumerations and inequalities.
* DirectChainAssertion derives property assertions over arbitrary
  chains, including paths through anonymous individuals.
  DirectChainConclusion distinguishes the logical consequence
  from mandatory and optional declaration coverage.
  ChainTransitivity compares a two-step chain with transitivity
  under Direct and RDF-Based Semantics.
  DirectChainLaw decides the corresponding semantic consequence
  with arbitrary positive assertions on the second property in both
  editions of Direct Semantics.
  GlobalChainTarget gives a separate regularity criterion on
  the axiom closure for chains with one named target.
* DirectMembership gives sufficient conditions for a class assertion
  under one assignment of named and anonymous individuals.
* DirectEnumerationOverlap relates a required data assertion to
  satisfiability after adding its negation.
* DirectInverseTransfer and DirectWitnessTransfer give the consequences
  of a chosen edge, including combined requirements at a single witness.
* DirectComplementCover, DirectDisjointFillers and DirectDomainBound
  relate class complements, distinct successors and bounds on the domain.
* DirectGroupLaws gives complement and DifferentIndividuals entailments
  from disjoint groups under both editions of Direct Semantics.
  DirectDisjointData derives DifferentIndividuals from a group of
  disjoint data properties whose assertions share a data value.
* DirectFiniteInclusion proves inclusion by finite cardinality.
* DirectProductCardinality and DirectProductModel count disjoint fibres
  over a finite set and exhibit interpretations realising the product.
* DirectXmlLiteral states the RDF 2004 XML value conditions relative to
  the XML syntax predicates and proves the scoped equality criterion.
* DirectXmlCanonical states a necessary condition on the initial
  markup of an exclusively canonicalised XML fragment.
* DirectXmlContent derives the three RDF 2004 lexical conditions
  for ordered forests in a fragment of exclusive canonical XML.
* DirectXmlFunctional characterises consistency for one functional
  data property and a set of denoting XML lexical forms.
* DirectXsdPattern derives unique languages for a fragment of the XSD
  expression grammar and embeds the OWL client's finite expressions.
* DirectPatternClash excludes models when a disjoint data property
  already supplies all values admitted by a required facet.
* DirectCardinalBounds relates exact, lower and upper bounds on
  qualifying object successors.
* DirectCountermodels states how to rule out all anonymous assignments
  of a conclusion while keeping one interpretation of named individuals.
* DirectKeyEditions compares consistency and entailment under the
  2009 and 2012 key clauses on shared structural inputs.
  DirectSingletonKey specifies the exact name restrictions on each
  end of a property in one-entry keys for both editions.
* DirectExistential relates existential class assertions and edges to
  fresh anonymous individuals under one shared assignment.
* DirectSelf rules out loops for members of a disjoint class.
* DirectDifference proves inequalities without a unique name assumption.
* DirectRange relates property domains and ranges to class restrictions.
* DirectImplications proves membership implications and cardinality laws.
* DirectConsequences relates subsumption and instance checking to
  entailment, including the role of anonymous assignments.
* InverseBound proves consequences of a range defined by an inverse
  maximum cardinality, including singleton nominal ranges.
* NumericLexical gives the integer, decimal and rational grammars.
* NumericSemantics interprets them inside the real numbers.
* NumericSupport states separate minimum and full support obligations.
* NumericCardinality proves consequences of bounded integer ranges.
* PrimitiveMap combines real numbers, Booleans and strings.
* FloatingValues and FloatingLexical give XSD 1.1 float and double.
* FloatingMapping separates the reference rule and alternative rules.
* FloatingMap combines the families with the DatatypeSum embeddings.
* TimeLexical and TimeOrder give time values, identity and partial order.
* TimeMap combines both time datatypes with the earlier families.
* DatatypeFamily, FacetCoverage, BoundFacetSpaces and BoundTransfer
  relate facet arguments to the other value spaces of a shared map.
  HexSemantics, Base64Semantics and BinarySemantics give disjoint
  copies of the octet sequences. DerivedStrings, PlainFacets and
  TextFamilies share code points across overlapping text types.
  UriSemantics and XmlLiteralSum keep URI and XML values separate.
* TimeSupport states separate minimum and full support obligations.
* PatternLanguage gives XSD regular language operations. PatternForm
  describes a finite fragment of the grammar. PatternMap establishes
  that the facet laws hold with the earlier datatype assumptions.
* DirectSpec is the smaller named object fragment.
* DirectImports gives a single model condition over an imports closure.
* RdfBased.Names compares the OWL 2 vocabulary of the two editions.
* RdfBased.Generalized covers the optional graph syntax of §2.1 and
  proves that entailment agrees on ordinary graphs.
* RdfBased.Comprehension and ComprehensionRestrictions state the
  separate informative conditions of §§8.1–8.6. Interpretations can
  be studied with or without each extra hypothesis. ComprehensionScope
  proves that the Boolean and single-property restriction tables
  together exclude every interpretation. IdentityBounds reduces
  counts on owl:sameAs to the presence of a single qualifying
  successor. RestrictionComprehension
  derives a contradiction within Table 8.4 from just the self and
  qualified maximum existence conditions.
* MappingForwardData states Table 1 for a fragment of unannotated
  data axioms using RDF 2004 terms. RdfBased.ForwardConsequences and
  ForwardConflict derive necessary conditions on every translated graph.
  MappingTypedSequence and MappingForwardLists cover ordered sequences
  of typed literals, enumerated ranges, datatype complements and
  negative data assertions. RdfBased.ForwardListConsequences gives
  constraints on one common property value in every model.
  MappingFacetSequence and ForwardFacetExtension give the reading of
  the written facets. ForwardFacetConsequences derives an additional
  constraint using the full IP guard in printed Table 5.7.
  JointValueClash relates typed literals to the shared datatype map.
* RdfBased.TestInputs gives the additional consistency obligations
  on semantic tests at one datatype map and one tuple setting.
* RdfBased.ConsistencyReduction proves the corresponding reduction
  for collections of RDF graphs. ConsistencyResponses gives both
  semantics the same obligations on answers and failures.
* RdfBased.ExistentialWitness proves assignment extension for fresh
  unnamed successors. JointRange uses a single value embedding for
  intersecting datatype ranges. NominalLaws treats enumerated ranges
  and disjoint unions. EnumerationProperties characterises the edges
  of inverse-functional and symmetric properties on enumerated ranges
  with self-loops. NominalWitnesses studies extra §8 hypotheses.
* RdfBased.NegativeInfinity derives an infinite domain from the
  negative assertion and identity conditions alone.
* RdfBased.InverseMaximum rules out a finite enumeration of a range
  equivalent to a maximum restriction on the inverse property.
* RdfBased.Rdf2004 combines the 2012 semantic tables with explicit
  2004 RDF, RDFS and datatype conditions, including vocabulary scope.
* RdfBased.DatatypeMaps states Definition 4.1 relative to the standard
  lexical, value and facet spaces. RdfBased.FacetConsequences checks
  how the top object property interacts with datatype restrictions.
* RdfBased.DirectMap and DirectReference relate the Direct and RDF
  datatype conditions, including the names, lexical spaces and facets.
  NumericFacetConsequences and FloatingFacetConsequences specialise
  the printed Table 5.7 condition to supplied datatype meanings.
* RdfBased.Assembly, AssembledReference and JointDatatypes construct
  one map for all 33 standard names, relative to external grammars
  and an explicit filtering option. JointPatterns checks agreement
  with the existing pattern fragment. JointProfiles selects the
  predefined names for EL, QL and RL in Direct maps. JointRestrictions
  derives a consequence for this construction under Table 5.7.
* DirectLanguageTag interprets rdf:PlainLiteral with the langtag
  production of BCP 47. PlainLiteralPolicy separates the §2 option to
  reject a tag with unregistered subtags from the lexical mapping.
  JointXsdPattern and JointGrammarMap construct
  a common map on the specified XML and pattern fragments, with a
  choice of language-tag edition and filtering policy.
* RdfBased.Interpretations gives Definitions 4.2–4.5 for sets of graphs
  relative to a datatype map, vocabulary and underlying D-interpretations.
* RdfBased.SequenceReadings proves the indexed and recursive definitions
  of a sequence equivalent. It derives the empty reading at rdf:nil
  and gives separate hypotheses for uniqueness of other readings.
* RdfBased.SemanticTables states the extra conditions in §5 of the
  RDF-Based Semantics, including the optional tuple conditions. The
  D-interpretation with facets is a separate parameter. Earlier
  consequences in RdfBased.Conditions follow from these tables.
* RdfBased.BooleanLaws and OneOfLaws give consequences of the
  intersection, union and enumeration clauses for arbitrary readings.
  NominalPair derives distinctness from two readings of a class.
  ModalWitness derives successor and counterexample conditions,
  including common targets under a functional superproperty.
  PropertyConsequences and DataClash relate functionality, chains,
  disjointness and negative assertions to equality of resources.
  TernaryDisjoint and PropertyGroupWitness distinguish exclusions
  and inequalities from the existence of resources for complements
  or a sequence of distinct targets. GroupGraph, DisjointConclusion
  and DifferentConclusion relate the complete premise and conclusion
  graphs with independent blank-node assignments.
  GroupEntailment gives the corresponding RDF 2004 entailment criteria
  and isolates the additional assumptions of the informative appendix.
  DataGroupEntailment covers disjoint properties with a common value
  and the sequence required for a group of different subjects.
  OntologyHeader separates the existence of an ontology instance
  from the membership consequences of equivalent classes.
  RdfBased.EnumerationMinimum gives a common set of required
  successors across all readings of an enumerated range.
  RdfBased.OpposedLaws derives an empty class and complements
  from incompatible bounds and relates the union assertion to
  the existence of a list of the two original classes.
  RdfBased.IntersectionRestrictions proves when existential and
  universal restrictions force a common target and when disjoint
  fillers separate their property extensions.
  RdfBased.OpposedUnion derives the exact list condition for a
  conclusion graph from a description of its premises.
  RdfBased.ChainConclusion relates an ordered property path to
  a ground goal and the existence of an ontology header witness.
  UniversalSuccessor isolates the existence assumption for deriving
  a successor from a universal restriction on a subclass.
  MaximumLaws characterises maximum one by uniqueness of fillers
  and relates a restriction on owl:Thing to functionality.
  QualifiedComplement separates exclusion of a qualified successor
  from existence of a complement class. GraphCollections proves
  preservation of consistency and entailment under fresh merges and
  transfers subclass membership across available documents.
  SuppliedGraphs defines an explicit choice of local premises.
  TypePaths derives membership along arbitrary subclass paths.
  CardinalityConflict relates bounds on subproperties and proves
  when witnesses must coincide or must be distinct. InverseSingleton
  proves unboundedness for an inverse of a universal singleton value.
  ByteRange bounds cardinalities by finite integer intervals.
  FiniteGrowth compares lower bounds along inverse-functional
  edges and excludes a finite class containing two disjoint copies
  of itself. ProductCardinality counts inverse images under functional
  relations. XmlFunction gives a necessary equality of XML lexical
  forms for functional datatype properties under RDF 2004.
  ExactBounds characterises transfer between exact and paired bounds
  with explicit witnesses for restrictions and intersections.
  MinimumLaws proves finite minima on the universal property and
  adds minima across subproperties with disjoint ranges when the
  required restriction resources and list are present.
  SingletonProperty relates one-step chains to subproperties and
  keys on the universal class to inverse functionality. KeyWitness
  applies a key to the witness of an existential restriction.
  StringIdentity relates the denotations of plain and typed strings
  to lexical equality under the actual vocabulary of each occurrence.
  The finite proof search and catalogue replays are separate clients.
* RLCollection defines list readings in RDF graphs and pairs of positions.
  RLFirstOrder and RLGraphTheory interpret graph sentences and the LIST
  premise over arbitrary first-order domains. RLEqualityTheory,
  RLPropertyTheory and RLClassTheory specify Tables 4–9. RLConsequence
  defines first-order consequence, with an optional additional theory.
  RLForwardData derives data conflicts from the published rules
  on every translation of the corresponding structural fragment.
  RLPullback and its equality, property and class lemmas prove preservation
  of R for RLCanonicalModel. RLConsistency constructs a model of R and
  separates it from the optional RDF axioms. RLAxiomaticTriples proves how
  selecting additional ground facts changes the first-order question.
  RLCheckerTheory links R to the
  recommendation on Unknown, independently of any particular checker.
* RedundantListTypes proves an RDFS equivalence for literal lists.
  The graph transformation is optional and separate from OWL parsing.
* MappingSpec relates an RDF graph to an ontology via includes,
  declarations, annotations, expression assignments and axiom matches.
  MappingFamily determines declaration scope across resolved RDF documents.
  MappingHeaderFailure rules out derivations with no admissible header.
  MappingAssignmentFailure and MappingSimpleBody give necessary
  assignment and axiom conditions. MappingListFailure characterises
  absence of a Table 3 pattern, including on every residual subgraph.
  MappingListTypeFailure excludes whole derivations when no rule can
  consume a list type or a rest edge. MappingListReadings separates
  two readings of the list type row in Table 5. MappingSequence2004
  compares them on the literal SEQ subproduction of the OWL 1
  transformation table with every optional marker choice. MappingFirstReading
  carries them through canonical parsing. MappingFirstFamily gives
  sufficient agreement conditions for a retrieval environment, and
  MappingFirstEquivalence proves a guarded standalone reduction.
  MappingFirstStandalone characterises CP 1–5 without imports.
  MappingFirstConformance compares language and checker inputs.
  MappingFirstDL connects a standalone reading to CP 6 for the same
  source. MappingFirstTasks relates the axiom closure of each required
  input to the same Direct DL task and vocabulary across the two readings.
  DataEnumerationDL supplies sufficient typing and structural
  conditions for a fragment with finite enumerations of data values.
  MappingFamilySemantics relates their structural identities to DL,
  the three OWL 2 profiles and a shared Direct interpretation.
  MappingConformance specifies RDF/XML document and checker input
  classes by quantifying over mapped families. MappingInputFailure
  relates failed population to input classes and mandatory errors.
  MappingTaskDomain applies syntax and population failures to required
  roles. MappingTaskAnswers defines Boolean answers on admissible
  selections. MappingImportFailure propagates CP 2 failures through the
  imports closure. MappingCheckerDomain relates the Direct DL task
  conditions to the behaviour of a checker.
  MappingOpenList relates an invalid rest edge to both list-pattern
  failure and the inability to consume the entire graph.
  MappingBareAssertion excludes an untyped standalone edge with
  an ontology header. ChainComparison compares the same graph
  across the two semantics.
  MappingNamed proves when a residual graph needs no expression steps.
* ProfileMaximum distinguishes the grammar positions for maximum
  cardinalities in EL, QL and RL, independently of consistency.
  ProfileMinimum excludes object and data minima and exact counts
  from all three grammars, including the RL superclass position.
  ProfileGroups compares the disjointness, complement assertion and
  DifferentIndividuals productions separately from entailment.
  ProfileChains compares the chain and transitivity productions
  and isolates the EL range condition.
  ProfileCharacteristics separates the printed RL production from the
  reading with a missing separator supplied in both OWL 2 editions.
  ProfileOverlap calculates membership for arbitrary combinations of
  three property characteristics. DirectUniversalProperty gives one
  interpretation satisfying all three together.
* ProfileConditions combines EL, QL and RL restrictions with the DL
  conditions on each input. PrefixSpec describes written declarations
  in the functional-style syntax separately from ontology membership.
  PrefixLaws separates declaration validity from expansion.
  ProfileIdentification relates normative documents to profile claims.
* ConformanceSpec separates checker obligations and test validity.
* TestApplicability relates explicit alternative tests and status
  assertions to open-world interpretations of the test vocabulary.
* Conformance2004 gives the earlier syntax and consistency checker
  classes relative to OWL 1 syntax, interpretation and retrieval data.
  RdfCompatible2004 separates the additional Full and DL conditions,
  including two conflicts in the printed RDF-compatible DL tables.
* CheckerContract separates soundness, recommendations, termination
  and completeness across both OWL 2 editions and all checker classes.
* ToolConformance covers publication, XSD references and recommendations
  for query answer sets. DirectQueryAnswers relates substitution to the
  model theory with a fixed answer tuple across all interpretations.
* DirectSuccessorPath supplies shared witnesses for paths of arbitrary
  finite length. DirectDataUniqueness characterises data functionality.
  DirectMaximum relates global maximum-one conditions to functionality
  in either direction, with explicit coverage for qualified bounds.
* ConsistencyReduction proves the reduction to an entailment question.

Each file states its scope. These are partial formal readings of the
Recommendations. Import this module to use them without importing a
parser, document representation, proof search, API or test scorer.
-/
import L4Factoidal.OWL.StructuralSpec
import L4Factoidal.OWL.OntologyDocuments
import L4Factoidal.OWL.StructuralArity
import L4Factoidal.OWL.DLImports
import L4Factoidal.OWL.TypingExtension
import L4Factoidal.OWL.FamilySyntax
import L4Factoidal.OWL.GlobalOrderPaths
import L4Factoidal.OWL.FamilyAnonymous
import L4Factoidal.OWL.FamilyGlobal
import L4Factoidal.OWL.Anonymous2009
import L4Factoidal.OWL.RootedExtension
import L4Factoidal.OWL.AnonymousEditions
import L4Factoidal.OWL.GlobalEditions
import L4Factoidal.OWL.ProfileReadings
import L4Factoidal.OWL.ProfileInputFailure
import L4Factoidal.OWL.MappingClassFailure
import L4Factoidal.OWL.MappingInverseFailure
import L4Factoidal.OWL.DirectSemantics
import L4Factoidal.OWL.DirectConsequences
import L4Factoidal.OWL.DirectBooleanClasses
import L4Factoidal.OWL.NumericRangeBounds
import L4Factoidal.OWL.NumericEnumeration
import L4Factoidal.OWL.DirectDistinctSuccessors
import L4Factoidal.OWL.DirectDataExistence
import L4Factoidal.OWL.DirectDisjointBounds
import L4Factoidal.OWL.DirectRangeBounds
import L4Factoidal.OWL.DirectExactBounds
import L4Factoidal.OWL.DirectFunctionalEquivalence
import L4Factoidal.OWL.DirectNominalRelations
import L4Factoidal.OWL.EnumerationSize
import L4Factoidal.OWL.DirectEnumerationSize
import L4Factoidal.OWL.DirectSharedSuccessor
import L4Factoidal.OWL.DirectNominalClauses
import L4Factoidal.OWL.DirectChainAssertion
import L4Factoidal.OWL.ChainTransitivity
import L4Factoidal.OWL.DirectChainLaw
import L4Factoidal.OWL.GlobalChainTarget
import L4Factoidal.OWL.DirectMembership
import L4Factoidal.OWL.DirectEnumerationOverlap
import L4Factoidal.OWL.DirectInverseTransfer
import L4Factoidal.OWL.DirectMaximum
import L4Factoidal.OWL.DirectWitnessTransfer
import L4Factoidal.OWL.DirectComplementCover
import L4Factoidal.OWL.DirectDisjointFillers
import L4Factoidal.OWL.DirectGroupLaws
import L4Factoidal.OWL.DirectDisjointData
import L4Factoidal.OWL.DirectDomainBound
import L4Factoidal.OWL.DirectFiniteInclusion
import L4Factoidal.OWL.DirectProductCardinality
import L4Factoidal.OWL.DirectProductModel
import L4Factoidal.OWL.DirectXmlLiteral
import L4Factoidal.OWL.DirectXmlCanonical
import L4Factoidal.OWL.DirectXmlContent
import L4Factoidal.OWL.DirectXmlFunctional
import L4Factoidal.OWL.DirectXsdPattern
import L4Factoidal.OWL.DirectPatternClash
import L4Factoidal.OWL.DirectCardinalBounds
import L4Factoidal.OWL.DirectTestInputs
import L4Factoidal.OWL.DirectTestForms
import L4Factoidal.OWL.StandaloneIdentity
import L4Factoidal.OWL.DirectDocument
import L4Factoidal.OWL.DirectRdfDocument
import L4Factoidal.OWL.ConsistencyResponses
import L4Factoidal.OWL.DirectConsistencyReduction
import L4Factoidal.OWL.DirectVocabularyExtension
import L4Factoidal.OWL.DirectEquivalenceChains
import L4Factoidal.OWL.DirectProjection
import L4Factoidal.OWL.DirectCountermodels
import L4Factoidal.OWL.DirectKeyEditions
import L4Factoidal.OWL.DirectSingletonKey
import L4Factoidal.OWL.DirectExistential
import L4Factoidal.OWL.DirectSelf
import L4Factoidal.OWL.DirectDifference
import L4Factoidal.OWL.DirectRange
import L4Factoidal.OWL.DirectImplications
import L4Factoidal.OWL.InverseBound
import L4Factoidal.OWL.DirectImports
import L4Factoidal.OWL.NumericSupport
import L4Factoidal.OWL.NumericCardinality
import L4Factoidal.OWL.PrimitiveMap
import L4Factoidal.OWL.FloatingMap
import L4Factoidal.OWL.FloatingLaws
import L4Factoidal.OWL.FloatingGrid
import L4Factoidal.OWL.TimeMap
import L4Factoidal.OWL.TimeLaws
import L4Factoidal.OWL.TimeIdentity
import L4Factoidal.OWL.TimeSupport
import L4Factoidal.OWL.PatternMap
import L4Factoidal.OWL.RdfBased.Names
import L4Factoidal.OWL.RdfBased.Generalized
import L4Factoidal.OWL.RdfBased.Comprehension
import L4Factoidal.OWL.RdfBased.ComprehensionRestrictions
import L4Factoidal.OWL.RdfBased.ComprehensionScope
import L4Factoidal.OWL.RdfBased.IdentityBounds
import L4Factoidal.OWL.RdfBased.RestrictionComprehension
import L4Factoidal.OWL.RdfBased.TestInputs
import L4Factoidal.OWL.RdfBased.ConsistencyReduction
import L4Factoidal.OWL.RdfBased.ExistentialWitness
import L4Factoidal.OWL.RdfBased.JointRange
import L4Factoidal.OWL.MappingForwardData
import L4Factoidal.OWL.MappingTypedSequence
import L4Factoidal.OWL.MappingFacetSequence
import L4Factoidal.OWL.MappingForwardLists
import L4Factoidal.OWL.RdfBased.ForwardConsequences
import L4Factoidal.OWL.RdfBased.ForwardListConsequences
import L4Factoidal.OWL.RdfBased.ForwardFacetConsequences
import L4Factoidal.OWL.RdfBased.ForwardFacetExtension
import L4Factoidal.OWL.RdfBased.ForwardConflict
import L4Factoidal.OWL.RdfBased.JointValueClash
import L4Factoidal.OWL.PrefixLaws
import L4Factoidal.OWL.RdfBased.NominalLaws
import L4Factoidal.OWL.RdfBased.EnumerationProperties
import L4Factoidal.OWL.RdfBased.NominalWitnesses
import L4Factoidal.OWL.RdfBased.NegativeInfinity
import L4Factoidal.OWL.RdfBased.InverseMaximum
import L4Factoidal.OWL.RdfBased.PropertyConsequences
import L4Factoidal.OWL.RdfBased.DataClash
import L4Factoidal.OWL.RdfBased.PropertyGroupWitness
import L4Factoidal.OWL.RdfBased.GroupGraph
import L4Factoidal.OWL.RdfBased.GroupEntailment
import L4Factoidal.OWL.RdfBased.DataGroupEntailment
import L4Factoidal.OWL.RdfBased.OntologyHeader
import L4Factoidal.OWL.RdfBased.UniversalSuccessor
import L4Factoidal.OWL.RdfBased.ByteRange
import L4Factoidal.OWL.RdfBased.CardinalityConflict
import L4Factoidal.OWL.RdfBased.InverseSingleton
import L4Factoidal.OWL.RdfBased.FiniteGrowth
import L4Factoidal.OWL.RdfBased.ExactBounds
import L4Factoidal.OWL.RdfBased.ProductCardinality
import L4Factoidal.OWL.RdfBased.XmlFunction
import L4Factoidal.OWL.RdfBased.DifferentConclusion
import L4Factoidal.OWL.RdfBased.BooleanLaws
import L4Factoidal.OWL.RdfBased.RepeatedClasses
import L4Factoidal.OWL.RdfBased.EnumerationCardinality
import L4Factoidal.OWL.RdfBased.ComplementaryClasses
import L4Factoidal.OWL.RdfBased.TernaryDisjoint
import L4Factoidal.OWL.RdfBased.DisjointConclusion
import L4Factoidal.OWL.RdfBased.EnumeratedUnion
import L4Factoidal.OWL.RdfBased.EqualityPropagation
import L4Factoidal.OWL.RdfBased.PlainVocabulary
import L4Factoidal.OWL.RdfBased.StringCoverage
import L4Factoidal.OWL.RdfBased.StringIdentity
import L4Factoidal.OWL.RdfBased.UniversalPaths
import L4Factoidal.OWL.RdfBased.SequenceReadings
import L4Factoidal.OWL.RdfBased.MaximumLaws
import L4Factoidal.OWL.RdfBased.MinimumLaws
import L4Factoidal.OWL.RdfBased.SingletonProperty
import L4Factoidal.OWL.RdfBased.KeyWitness
import L4Factoidal.OWL.RdfBased.OneOfLaws
import L4Factoidal.OWL.RdfBased.NominalPair
import L4Factoidal.OWL.RdfBased.ModalWitness
import L4Factoidal.OWL.RdfBased.Rdf2004
import L4Factoidal.OWL.RdfBased.GraphCollections
import L4Factoidal.OWL.RdfBased.SuppliedGraphs
import L4Factoidal.OWL.RdfBased.TypePaths
import L4Factoidal.OWL.RdfBased.QualifiedComplement
import L4Factoidal.OWL.RdfBased.DatatypeMaps
import L4Factoidal.OWL.RdfBased.FacetConsequences
import L4Factoidal.OWL.RdfBased.DirectMap
import L4Factoidal.OWL.RdfBased.DirectReference
import L4Factoidal.OWL.RdfBased.NumericFacetConsequences
import L4Factoidal.OWL.RdfBased.FloatingFacetConsequences
import L4Factoidal.OWL.DatatypeFamily
import L4Factoidal.OWL.Base64Semantics
import L4Factoidal.OWL.HexSemantics
import L4Factoidal.OWL.BinarySemantics
import L4Factoidal.OWL.UriSemantics
import L4Factoidal.OWL.XmlLiteralSum
import L4Factoidal.OWL.FacetCoverage
import L4Factoidal.OWL.BoundFacetSpaces
import L4Factoidal.OWL.BoundTransfer
import L4Factoidal.OWL.DerivedStrings
import L4Factoidal.OWL.PlainFacets
import L4Factoidal.OWL.TextFamilies
import L4Factoidal.OWL.RdfBased.Assembly
import L4Factoidal.OWL.RdfBased.AssembledReference
import L4Factoidal.OWL.RdfBased.JointDatatypes
import L4Factoidal.OWL.RdfBased.JointPatterns
import L4Factoidal.OWL.DirectLanguageTag
import L4Factoidal.OWL.PlainLiteralPolicy
import L4Factoidal.OWL.JointXsdPattern
import L4Factoidal.OWL.JointGrammarMap
import L4Factoidal.OWL.RdfBased.JointProfiles
import L4Factoidal.OWL.RdfBased.JointRestrictions
import L4Factoidal.OWL.RLCollection
import L4Factoidal.OWL.RLFirstOrder
import L4Factoidal.OWL.RLEqualityTheory
import L4Factoidal.OWL.RLPropertyTheory
import L4Factoidal.OWL.RLClassTheory
import L4Factoidal.OWL.RLConsequence
import L4Factoidal.OWL.RLForwardData
import L4Factoidal.OWL.RLGraphTheory
import L4Factoidal.OWL.RLPullback
import L4Factoidal.OWL.RLEqualityPullback
import L4Factoidal.OWL.RLPropertyPullback
import L4Factoidal.OWL.RLClassPullback
import L4Factoidal.OWL.RLCanonicalModel
import L4Factoidal.OWL.RLConsistency
import L4Factoidal.OWL.RLAxiomaticTriples
import L4Factoidal.OWL.RLCheckerTheory
import L4Factoidal.OWL.MappingSpec
import L4Factoidal.OWL.MappingFamily
import L4Factoidal.OWL.RedundantListTypes
import L4Factoidal.OWL.MappingHeaderFailure
import L4Factoidal.OWL.MappingAssignmentFailure
import L4Factoidal.OWL.MappingListFailure
import L4Factoidal.OWL.MappingListTypeFailure
import L4Factoidal.OWL.MappingListReadings
import L4Factoidal.OWL.MappingSequence2004
import L4Factoidal.OWL.MappingListHeader
import L4Factoidal.OWL.MappingFirstReading
import L4Factoidal.OWL.MappingFirstEquivalence
import L4Factoidal.OWL.MappingFirstFamily
import L4Factoidal.OWL.MappingInputFailure
import L4Factoidal.OWL.MappingFirstStandalone
import L4Factoidal.OWL.MappingFirstConformance
import L4Factoidal.OWL.MappingFirstDL
import L4Factoidal.OWL.MappingFirstTasks
import L4Factoidal.OWL.MappingTaskDomain
import L4Factoidal.OWL.MappingTaskAnswers
import L4Factoidal.OWL.DirectEnumerationPair
import L4Factoidal.OWL.MappingOpenList
import L4Factoidal.OWL.DirectChainConclusion
import L4Factoidal.OWL.MappingBareAssertion
import L4Factoidal.OWL.ArityObstruction
import L4Factoidal.OWL.MappingEquivalenceEdge
import L4Factoidal.OWL.MappingRepeatedIntersection
import L4Factoidal.OWL.MappingArityFailure
import L4Factoidal.OWL.RdfBased.EnumerationMinimum
import L4Factoidal.OWL.RdfBased.OpposedLaws
import L4Factoidal.OWL.RdfBased.IntersectionRestrictions
import L4Factoidal.OWL.RdfBased.OpposedUnion
import L4Factoidal.OWL.RdfBased.ChainConclusion
import L4Factoidal.OWL.ChainComparison
import L4Factoidal.OWL.CorrespondenceBounds
import L4Factoidal.OWL.CorrespondenceRoles
import L4Factoidal.OWL.CorrespondenceRanges
import L4Factoidal.OWL.CorrespondenceData
import L4Factoidal.OWL.CorrespondenceObjects
import L4Factoidal.OWL.CorrespondenceVocabulary
import L4Factoidal.OWL.CorrespondenceClasses
import L4Factoidal.OWL.CorrespondenceProperties
import L4Factoidal.OWL.CorrespondenceDomains
import L4Factoidal.OWL.CorrespondenceCharacteristics
import L4Factoidal.OWL.CorrespondenceAssertions
import L4Factoidal.OWL.CorrespondenceKeys
import L4Factoidal.OWL.CorrespondenceReduct
import L4Factoidal.OWL.CorrespondenceValues
import L4Factoidal.OWL.CorrespondenceReductAxioms
import L4Factoidal.OWL.MappingImportFailure
import L4Factoidal.OWL.CheckerContract
import L4Factoidal.OWL.MappingCheckerDomain
import L4Factoidal.OWL.DataEnumerationDL
import L4Factoidal.OWL.MappingSimpleBody
import L4Factoidal.OWL.MappingFamilySemantics
import L4Factoidal.OWL.MappingConformance
import L4Factoidal.OWL.MappingNamed
import L4Factoidal.OWL.ProfileMaximum
import L4Factoidal.OWL.ProfileMinimum
import L4Factoidal.OWL.ProfileGroups
import L4Factoidal.OWL.ProfileChains
import L4Factoidal.OWL.DirectUniversalProperty
import L4Factoidal.OWL.ProfileCharacteristics
import L4Factoidal.OWL.ProfileOverlap
import L4Factoidal.OWL.ProfileIdentification
import L4Factoidal.OWL.ConformanceSpec
import L4Factoidal.OWL.TestApplicability
import L4Factoidal.OWL.Conformance2004
import L4Factoidal.OWL.RdfCompatible2004
import L4Factoidal.OWL.ToolConformance
import L4Factoidal.OWL.DirectQueryAnswers
import L4Factoidal.OWL.DirectSuccessorPath
import L4Factoidal.OWL.DirectDataUniqueness
import L4Factoidal.OWL.ConsistencyReduction
