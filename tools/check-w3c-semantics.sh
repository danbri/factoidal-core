#!/usr/bin/env bash
# Run with formal/lean4 as the working directory. Counts refer to the
# pinned fixture revisions. Update counts only after reviewing a change.
set -euo pipefail

if [[ ! -f L4Factoidal.lean || ! -f Harness/Main.lean ]]; then
  echo 'Run bash ../../tools/check-w3c-semantics.sh from formal/lean4.' >&2
  exit 2
fi
fixtures=../../third_party/testing
optional=$fixtures/w3c/sparql/sparql10/optional/manifest.ttl
optionalFilter=$fixtures/w3c/sparql/sparql10/optional-filter/manifest.ttl
sparql=$fixtures/w3c/sparql/sparql11/manifest-sparql11-query.ttl
update=$fixtures/w3c/sparql/sparql11/manifest-sparql11-update.ttl
rdf11=$fixtures/w3c/rdf/rdf11/rdf-mt/manifest.ttl
rdf12=$fixtures/w3c/rdf/rdf12/rdf-semantics/manifest.ttl
shacl=$fixtures/shacl/data-shapes-test-suite/tests
shacl12=$fixtures/shacl/shacl12-test-suite/tests
for path in "$rdf11" "$rdf12" "$optional" "$optionalFilter" "$sparql" "$update" "$shacl"/{core,sparql}/manifest.ttl \
    "$shacl12"/{core,sparql}/manifest.ttl "$fixtures/owl"/{all,profile-RL}.rdf; do
  if [[ ! -s "$path" ]]; then
    echo "Missing $path. Initialise the w3c and shacl test submodules." >&2
    exit 2
  fi
done

targets=(
  L4Factoidal.SemanticsImports
  L4Factoidal.RDF.Bcp47Tests
  L4Factoidal.Syntax.LangTagWarnings
  L4Factoidal.RDF.Spec2004TermsTests
  L4Factoidal.RDF.Spec2004AxiomsTests
  L4Factoidal.RDF.Spec2004Tests
  L4Factoidal.RDF.Spec2004DatatypesTests
  L4Factoidal.RDF.Spec2004MergeTests
  L4Factoidal.RDF.Spec2004SimpleTests
  L4Factoidal.RDF.Spec2004EntailmentTests
  L4Factoidal.RDF.Spec11Refinement
  L4Factoidal.RDF.Spec11RangeExamples
  L4Factoidal.RDF.XmlPropertyCheckTests
  L4Factoidal.RDF.EditionTheorems
  L4Factoidal.RDF.EditionTests
  L4Factoidal.RDF.Spec12Refinement
  L4Factoidal.RDF.Spec12Generalize
  L4Factoidal.RDF.Spec12Examples
  L4Factoidal.RDF.Spec12MergeTests
  L4Factoidal.RDF.EditionStrings
  L4Factoidal.RDF.Spec12Entailment
  L4Factoidal.RDF.GraphRefinement
  L4Factoidal.RDF.GraphLaws
  L4Factoidal.RDF.EntailmentSimpleBoundary
  L4Factoidal.RDF.EntailmentRegimeSoundness
  L4Factoidal.Dataflow.GraphClaim
  L4Factoidal.Dataflow.ExplainGraph
  L4Factoidal.Dataflow.PhaseD
  L4Factoidal.SPARQL.EntailmentRegimeRdfs
  L4Factoidal.RDFS.RhoDfCompleteness
  L4Factoidal.Unified.RdfsNumericWitness
  L4Factoidal.RDF.SemanticsHypothesisWitness
  L4Factoidal.RDF.EntailmentTests
  L4Factoidal.RDF.VocabularyTable
  L4Factoidal.Dataflow.Reasoner
  L4Factoidal.Unified.SparqlAdequacy
  L4Factoidal.Unified.SparqlAlgebra
  L4Factoidal.Unified.Witnesses
  L4Factoidal.SPARQL.ParserTests
  L4Factoidal.SPARQL.ParserTheorems
  L4Factoidal.SPARQL.BgpSpecTests
  L4Factoidal.SPARQL.BagTests
  L4Factoidal.SPARQL.BagImports
  L4Factoidal.SPARQL.BagComposition
  L4Factoidal.SPARQL.MinusTests
  L4Factoidal.SPARQL.LeftJoinTests
  L4Factoidal.SPARQL.InlineDataTests
  L4Factoidal.SPARQL.OptionalQueryTests
  L4Factoidal.SPARQL.BgpMultiplicityTests
  L4Factoidal.SPARQL.GraphAlgebraTests
  L4Factoidal.SPARQL.ScopingGraphTests
  L4Factoidal.SPARQL.ProjectionTheorems
  L4Factoidal.SPARQL.ExprTheorems
  L4Factoidal.SPARQL.ExprRefinement
  L4Factoidal.SPARQL.OptionalFilterScope
  L4Factoidal.Attestation.Tests
  L4Factoidal.Storage.Sbm11.IdQueryTests
  L4Factoidal.OWL.QueryRewriteNested
  L4Factoidal.OWL.Spec
  L4Factoidal.OWL.SpecTests
  L4Factoidal.OWL.StructuralEquivalenceTests
  L4Factoidal.OWL.StructuralArityTests
  L4Factoidal.OWL.DLImportTests
  L4Factoidal.OWL.DatatypeVocabularyTests
  L4Factoidal.OWL.IntegerTypesTests
  L4Factoidal.OWL.NumericLexicalTests
  L4Factoidal.OWL.NumericSupportTests
  L4Factoidal.OWL.BooleanSemanticsTests
  L4Factoidal.OWL.StringSemanticsTests
  L4Factoidal.OWL.PrimitiveMapTests
  L4Factoidal.OWL.BinaryScaleTests
  L4Factoidal.OWL.FloatingLexicalTests
  L4Factoidal.OWL.FloatingValuesTests
  L4Factoidal.OWL.FloatingScaleTests
  L4Factoidal.OWL.FloatingGridTests
  L4Factoidal.OWL.FloatingReaderTests
  L4Factoidal.OWL.FloatingCodeTests
  L4Factoidal.OWL.FloatingScopeTests
  L4Factoidal.OWL.TimeCalendarTests
  L4Factoidal.OWL.TimeSpellingTests
  L4Factoidal.OWL.TimeOrderTests
  L4Factoidal.OWL.TimeSupportTests
  L4Factoidal.OWL.TimeReaderTests
  L4Factoidal.OWL.TimeCodeTests
  L4Factoidal.OWL.TimeCheckTests
  L4Factoidal.OWL.TimeScopeTests
  L4Factoidal.OWL.PatternLanguageTests
  L4Factoidal.OWL.PatternFormTests
  L4Factoidal.OWL.PatternReaderTests
  L4Factoidal.OWL.PatternCheckTests
  L4Factoidal.OWL.PatternScopeTests
  L4Factoidal.OWL.DatatypeCheck
  L4Factoidal.OWL.EntityTypingTests
  L4Factoidal.OWL.TypingCheckTests
  L4Factoidal.OWL.TypingKeyExample
  L4Factoidal.OWL.ArityCheckTests
  L4Factoidal.OWL.ArityExamples
  L4Factoidal.OWL.TopDataCheckTests
  L4Factoidal.OWL.VocabularyCheckTests
  L4Factoidal.OWL.VersionCheckTests
  L4Factoidal.OWL.FamilyCoverageExample
  L4Factoidal.OWL.DatatypeDecisionTests
  L4Factoidal.OWL.FamilySyntaxCheckTests
  L4Factoidal.OWL.OntologyDocumentsTests
  L4Factoidal.OWL.Anonymous2009Tests
  L4Factoidal.OWL.Anonymous2009CheckTests
  L4Factoidal.OWL.GlobalCheckTests
  L4Factoidal.OWL.MappingCheckedProfiles
  L4Factoidal.OWL.JointAnnotationScopeTests
  L4Factoidal.OWL.JointFamilyTests
  L4Factoidal.OWL.JointIdentificationTests
  L4Factoidal.OWL.TestApplicabilityTests
  L4Factoidal.OWL.JointProfileFailure
  L4Factoidal.OWL.MappingClassFailureTests
  L4Factoidal.OWL.MappingInverseFailureTests
  L4Factoidal.OWL.MappingArityFailureTests
  L4Factoidal.OWL.RoleSimplicityTests
  L4Factoidal.OWL.RoleHierarchyTests
  L4Factoidal.OWL.AnonymousCheckTests
  L4Factoidal.OWL.GlobalAnonymousTests
  L4Factoidal.OWL.GlobalDatatypeTests
  L4Factoidal.OWL.GlobalHierarchyTests
  L4Factoidal.OWL.ChainTransitivityTests
  L4Factoidal.OWL.GlobalPositionTests
  L4Factoidal.OWL.GlobalRoleTests
  L4Factoidal.OWL.DatatypeDefinitionRefinement
  L4Factoidal.OWL.HierarchyRefinement
  L4Factoidal.OWL.StructureModelRefinement
  L4Factoidal.OWL.StructuralCheck
  L4Factoidal.OWL.DirectModelTests
  L4Factoidal.OWL.DirectDataTests
  L4Factoidal.OWL.DirectEnumerationSizeTests
  L4Factoidal.OWL.DirectKeyTests
  L4Factoidal.OWL.DirectQualifiedTests
  L4Factoidal.OWL.DirectDisjointDataTests
  L4Factoidal.OWL.ClassDisjointness
  L4Factoidal.OWL.DisjointConsequences
  L4Factoidal.OWL.DirectConsistencyReductionTests
  L4Factoidal.OWL.FunctionalSyntaxTests
  L4Factoidal.OWL.FunctionalCheckTests
  L4Factoidal.OWL.FunctionalReviewTests
  L4Factoidal.OWL.OwlXmlTests
  L4Factoidal.OWL.AtomicGraphSemantics
  L4Factoidal.OWL.AtomicGraphRefinement
  L4Factoidal.OWL.TableauRefinement
  L4Factoidal.OWL.CertificateRefinement
  L4Factoidal.OWL.ProfilesTests
  L4Factoidal.OWL.PrefixTests
  L4Factoidal.OWL.ProfileAnnotationCheckTests
  L4Factoidal.OWL.ProfileAssessmentTests
  L4Factoidal.OWL.NominalWitnessTests
  L4Factoidal.OWL.VerifiedNominalTests
  L4Factoidal.OWL.FiniteExpressionsTests
  L4Factoidal.OWL.FiniteRelationsTests
  L4Factoidal.OWL.FiniteClassesTests
  L4Factoidal.OWL.FiniteCheckTests
  L4Factoidal.OWL.SelfClashTests
  L4Factoidal.OWL.DisjointBoundsCheckTests
  L4Factoidal.OWL.DisjointBoundsWitnessTests
  L4Factoidal.OWL.NominalRelationCheckTests
  L4Factoidal.OWL.FunctionalEquivalenceCheckTests
  L4Factoidal.OWL.FiniteProposalTests
  L4Factoidal.OWL.SharedSuccessorClashTests
  L4Factoidal.OWL.UnionClashTests
  L4Factoidal.OWL.NominalClauseClashTests
  L4Factoidal.OWL.MappingAssignmentFailureTests
  L4Factoidal.OWL.MappingListFailureTests
  L4Factoidal.OWL.MappingSimpleBodyTests
  L4Factoidal.OWL.RedundantListTypesTests
  L4Factoidal.OWL.ChainAssertionCheckTests
  L4Factoidal.OWL.EnumerationOverlapCheckTests
  L4Factoidal.OWL.MembershipCheckTests
  L4Factoidal.OWL.MappingListTypeFailureTests
  L4Factoidal.OWL.MappingListHeaderTests
  L4Factoidal.OWL.MappingInputFailureTests
  L4Factoidal.OWL.MappingFailureCheckTests
  L4Factoidal.OWL.MappingHeaderExamples
  L4Factoidal.OWL.MappingTaskCheckTests
  L4Factoidal.OWL.MappingImportFailureTests
  L4Factoidal.OWL.Conformance2004Tests
  L4Factoidal.OWL.FiniteEdgeProposalTests
  L4Factoidal.OWL.RdfCompatible2004Tests
  L4Factoidal.OWL.InverseTransferClashTests
  L4Factoidal.OWL.WitnessTransferCheckTests
  L4Factoidal.OWL.ComplementCoverCheckTests
  L4Factoidal.OWL.DisjointFillersCheckTests
  L4Factoidal.OWL.DomainBoundCheckTests
  L4Factoidal.OWL.FiniteInclusionClashTests
  L4Factoidal.OWL.ProductCardinalityCheckTests
  L4Factoidal.OWL.FiniteFillerProposalTests
  L4Factoidal.OWL.XmlLiteralCheckTests
  L4Factoidal.Syntax.RdfXmlTests
  L4Factoidal.OWL.XmlLiteralMappingTests
  L4Factoidal.OWL.CardinalBoundsCheckTests
  L4Factoidal.OWL.BooleanClassCheckTests
  L4Factoidal.OWL.IntegerRangeCheckTests
  L4Factoidal.OWL.IntegerRangeWitnessTests
  L4Factoidal.OWL.ObjectBoundClashTests
  L4Factoidal.OWL.EdgeClashTests
  L4Factoidal.OWL.MappingHeaderFailureTests
  L4Factoidal.OWL.SuccessorPathCheckTests
  L4Factoidal.OWL.StringDisjointCheckTests
  L4Factoidal.OWL.ToolConformanceTests
  L4Factoidal.OWL.RLFirstOrderTests
  L4Factoidal.OWL.RLDataGroupTests
  L4Factoidal.OWL.RdfBased.IntegerRangeCounterTests
  L4Factoidal.OWL.RdfBased.DataGroupEntailmentTests
  L4Factoidal.OWL.RdfBased.DataGroupModelTests
  L4Factoidal.OWL.RdfBased.SomeValuesCounterTests
  L4Factoidal.OWL.RdfBased.UniversalSuccessorTests
  L4Factoidal.OWL.RdfBased.AllValuesCounterTests
  L4Factoidal.OWL.RdfBased.NoOntologyCounterTests
  L4Factoidal.OWL.RdfBased.QualifiedModelTests
  L4Factoidal.OWL.RdfBased.QualifiedComplementTests
  L4Factoidal.OWL.RdfBased.ImportExampleTests
  L4Factoidal.OWL.RdfBased.ImportComparison
  L4Factoidal.OWL.RdfBased.HierarchyModel
  L4Factoidal.OWL.CheckerContractTests
  L4Factoidal.OWL.SuccessorCheckTests
  L4Factoidal.OWL.FiniteVerificationTests
  L4Factoidal.OWL.ImpliedClashTests
  L4Factoidal.OWL.RangeCheckTests
  L4Factoidal.OWL.DifferentCheckTests
  L4Factoidal.OWL.MappingVerification
  L4Factoidal.OWL.VerifiedDirectTests
  L4Factoidal.OWL.VerifiedReadingTests
  L4Factoidal.OWL.CheckedSelectionTests
  L4Factoidal.OWL.CheckedMappingSound
  L4Factoidal.OWL.CheckedMappingArity
  L4Factoidal.OWL.CheckedMappingTests
  L4Factoidal.OWL.CheckedMappingExamples
  L4Factoidal.OWL.CheckedDataTests
  L4Factoidal.OWL.VerifiedJointTests
  L4Factoidal.OWL.VerifiedConditions
  L4Factoidal.OWL.JointScopeTests
  L4Factoidal.OWL.DirectVocabularyExtensionTests
  L4Factoidal.OWL.JointLiteralScopeTests
  L4Factoidal.OWL.JointBinaryScopeTests
  L4Factoidal.OWL.XmlCanonicalCheckTests
  L4Factoidal.OWL.JointScopeRefusalTests
  L4Factoidal.OWL.DirectXsdPatternTests
  L4Factoidal.OWL.DirectPatternClashTests
  L4Factoidal.OWL.XmlContentCheckTests
  L4Factoidal.OWL.JointXmlReadingTests
  L4Factoidal.OWL.JointFragmentsTests
  L4Factoidal.OWL.DirectLanguageTagTests
  L4Factoidal.OWL.JointTagCheckTests
  L4Factoidal.OWL.PlainLiteralReader
  L4Factoidal.OWL.NominalDLTests
  L4Factoidal.OWL.MappingFirstDLTests
  L4Factoidal.OWL.MappingAnnotationAssertionTests
  L4Factoidal.OWL.MappingAnnotationTests
  L4Factoidal.OWL.MappingApartTests
  L4Factoidal.OWL.MappingAxiomTests
  L4Factoidal.OWL.MappingBinaryCheckTests
  L4Factoidal.OWL.MappingBinaryRunTests
  L4Factoidal.OWL.MappingBinaryTests
  L4Factoidal.OWL.MappingCheckedTests
  L4Factoidal.OWL.MappingClassCheckTests
  L4Factoidal.OWL.MappingClassTests
  L4Factoidal.OWL.MappingCompoundCheckTests
  L4Factoidal.OWL.MappingCompoundTests
  L4Factoidal.OWL.MappingDataCheckTests
  L4Factoidal.OWL.MappingDataTests
  L4Factoidal.OWL.MappingDeclEnumerationTests
  L4Factoidal.OWL.MappingDeclarationTests
  L4Factoidal.OWL.MappingDecorationTests
  L4Factoidal.OWL.MappingDirectTests
  L4Factoidal.OWL.MappingDocumentTests
  L4Factoidal.OWL.MappingFamilyTests
  L4Factoidal.OWL.MappingFreshTests
  L4Factoidal.OWL.MappingHeaderTests
  L4Factoidal.OWL.MappingIncludeCheckTests
  L4Factoidal.OWL.MappingIncludeTests
  L4Factoidal.OWL.MappingInheritanceTests
  L4Factoidal.OWL.MappingLegacyTests
  L4Factoidal.OWL.MappingListRootTests
  L4Factoidal.OWL.MappingListTests
  L4Factoidal.OWL.MappingNamedTests
  L4Factoidal.OWL.MappingPreparationTests
  L4Factoidal.OWL.MappingPriorityTests
  L4Factoidal.OWL.MappingPropertyTests
  L4Factoidal.OWL.MappingReachTests
  L4Factoidal.OWL.MappingReificationTests
  L4Factoidal.OWL.MappingResolveTests
  L4Factoidal.OWL.MappingRestrictionTests
  L4Factoidal.OWL.MappingRunTests
  L4Factoidal.OWL.MappingSequenceTests
  L4Factoidal.OWL.MappingSubpropertyTests
  L4Factoidal.OWL.ProfileAnnotationsTests
  L4Factoidal.OWL.ProfileConditionsTests
  L4Factoidal.OWL.ProfileOverlapTests
  L4Factoidal.OWL.ProfileELRangeTests
  L4Factoidal.OWL.ProfileELTests
  L4Factoidal.OWL.ProfileIdentificationTests
  L4Factoidal.OWL.ProfileQLTests
  L4Factoidal.OWL.ProfileVocabularyTests
  L4Factoidal.OWL.StructuralComparisonTests
  L4Factoidal.OWL.StructuralAxiomComparisonTests
  L4Factoidal.OWL.AxiomAlignmentTests
  L4Factoidal.OWL.StringAxiomAlignmentTests
  L4Factoidal.OWL.ChainAlignmentTests
  L4Factoidal.OWL.ReadingComparisonTests
  L4Factoidal.OWL.MappingAlignmentTests
  L4Factoidal.OWL.StructureRangeTests
  L4Factoidal.OWL.Conformance
  L4Factoidal.Standards.CoreTests
  L4Factoidal.SHACL.ShaclTests
  L4Factoidal.SHACL.ShaclTheorems
  L4Factoidal.SHACL.PathTheorems
  Wasm.Ops.ReasonDl
  Wasm.Ops.ReasonDlStructural
  Wasm.Ops.ReasonSemantics
  Wasm.CoreDispatchTests
  L4Factoidal.OWL.RdfBased.VocabularyTablesTests
  L4Factoidal.OWL.RdfBased.BooleanTablesTests
  L4Factoidal.OWL.RdfBased.RelationTablesTests
  L4Factoidal.OWL.RdfBased.SequenceReadingsTests
  L4Factoidal.OWL.RdfBased.PropertyTablesTests
  L4Factoidal.OWL.RdfBased.NamesTests
  L4Factoidal.OWL.RdfBased.GeneralizedTests
  L4Factoidal.OWL.RdfBased.LegacyTransferTests
  L4Factoidal.OWL.RdfBased.ResourceClashTests
  L4Factoidal.OWL.RdfBased.PointClausesTests
  L4Factoidal.OWL.RdfBased.PointCheckTests
  L4Factoidal.OWL.RdfBased.ResourceLawTests
  L4Factoidal.OWL.RdfBased.WitnessCheckTests
  L4Factoidal.OWL.RdfBased.DerivedWitnessTests
  L4Factoidal.OWL.RdfBased.DataClashCheckTests
  L4Factoidal.OWL.RdfBased.ChainCheckTests
  L4Factoidal.OWL.ChainComparisonTests
  L4Factoidal.OWL.RationalComparisonTests
  L4Factoidal.OWL.RdfBased.BooleanCheckTests
  L4Factoidal.OWL.RdfBased.OneOfCheckTests
  L4Factoidal.OWL.RdfBased.AliasExampleTests
  L4Factoidal.OWL.RdfBased.ComprehensionTests
  L4Factoidal.OWL.RdfBased.ComprehensionScopeTests
  L4Factoidal.OWL.RdfBased.RestrictionComprehensionTests
  L4Factoidal.OWL.RdfBased.ValidityTransferTests
  L4Factoidal.OWL.RdfBased.ExistentialCheckTests
  L4Factoidal.OWL.RdfBased.JointRangeCheckTests
  L4Factoidal.OWL.PrefixRedundancyTests
  L4Factoidal.OWL.RdfBased.JointValueClashTests
  L4Factoidal.OWL.RdfBased.ForwardCheckTests
  L4Factoidal.OWL.RdfBased.ForwardDocumentTests
  L4Factoidal.OWL.RdfBased.ForwardListTests
  L4Factoidal.OWL.RdfBased.ForwardFacetTests
  L4Factoidal.OWL.RLForwardDataTests
  L4Factoidal.OWL.RLForwardModel
  L4Factoidal.OWL.RdfBased.NominalCheckTests
  L4Factoidal.OWL.RdfBased.FirstOmissionTests
  L4Factoidal.OWL.RdfBased.FirstOmissionLiteralTests
  Harness.OwlRdfReplay
  Harness.OwlScopeReport
  Harness.OwlProfileReport
  L4Factoidal.OWL.RdfBased.EnumerationCheckTests
  L4Factoidal.OWL.RdfBased.NegativeInfinityTests
  L4Factoidal.OWL.RdfBased.Model.Tests
  L4Factoidal.OWL.RdfBased.ComprehensionRestrictionTests
  L4Factoidal.OWL.RdfBased.RestrictionWitnessTests
  L4Factoidal.OWL.RdfBased.VocabularyCheckTests
  L4Factoidal.OWL.RdfBased.AliasProjectionTests
  L4Factoidal.OWL.RdfBased.JointReadableTests
  L4Factoidal.OWL.RdfBased.JointRestrictionCheckTests
  L4Factoidal.OWL.RdfBased.AliasJointDataTests
  L4Factoidal.OWL.RdfBased.DistinctClassesTests
  L4Factoidal.OWL.RdfBased.AdditionalModelCheckTests
  L4Factoidal.OWL.RdfBased.DisjointModelCheckTests
  L4Factoidal.OWL.RdfBased.DisjointComplementCheckTests
  L4Factoidal.OWL.RdfBased.DisjointComplementWitnessTests
  L4Factoidal.OWL.RdfBased.EmptyRangeCheckTests
  L4Factoidal.OWL.RdfBased.RestrictionModelCheckTests
  L4Factoidal.OWL.RdfBased.ClassListCheckTests
  L4Factoidal.OWL.RdfBased.LinkedListCheckTests
  L4Factoidal.OWL.CorrespondenceTests
  L4Factoidal.OWL.CorrespondenceModelTests
  L4Factoidal.OWL.RdfBased.StringCoverageTests
  L4Factoidal.OWL.RdfBased.EqualityPropagationTests
  L4Factoidal.OWL.RdfBased.EnumeratedUnionTests
  L4Factoidal.OWL.RdfBased.EmptyRoleModelCheckTests
  L4Factoidal.OWL.RdfBased.EnumerationListCounterTests
  L4Factoidal.OWL.RdfBased.PropertyListCheckTests
  L4Factoidal.OWL.RdfBased.MixedListCheckTests
  L4Factoidal.OWL.RdfBased.PropertyGroupWitnessTests
  L4Factoidal.OWL.RdfBased.TernaryListCheckTests
  L4Factoidal.OWL.RdfBased.RoleListCheckTests
  L4Factoidal.OWL.RdfBased.EnumerationListCheckTests
  L4Factoidal.OWL.RdfBased.SingletonCheckTests
  L4Factoidal.OWL.RdfBased.EnumerationCardinalityTests
  L4Factoidal.OWL.RdfBased.DistinctListCheckTests
  L4Factoidal.OWL.RdfBased.KeyListCheckTests
  L4Factoidal.OWL.RdfBased.DataKeyCheckTests
  L4Factoidal.OWL.RdfBased.Model.Expanded.RangeLimits
  L4Factoidal.OWL.RdfBased.LiteralAliasCheckTests
  L4Factoidal.OWL.RdfBased.OntologyModelCheckTests
  L4Factoidal.OWL.RdfBased.OpenListCheckTests
  L4Factoidal.OWL.RdfBased.MaximumCheckTests
  L4Factoidal.OWL.RdfBased.ByteRangeCheckTests
  L4Factoidal.OWL.RdfBased.InverseSingletonCheckTests
  L4Factoidal.OWL.RdfBased.CardinalityAugmentTests
  L4Factoidal.OWL.RdfBased.DistinctRequirementsCheckTests
  L4Factoidal.OWL.RdfBased.LocalMaximumCheckTests
  L4Factoidal.OWL.RdfBased.AssertedMembershipCheckTests
  L4Factoidal.OWL.RdfBased.XmlFunctionCheckTests
  L4Factoidal.OWL.RdfBased.FiniteGrowthCheckTests
  L4Factoidal.OWL.RdfBased.ProductCardinalityCheckTests
  L4Factoidal.OWL.RdfBased.RationalListTests
  L4Factoidal.OWL.RdfBased.OpenEnumerationTests
  L4Factoidal.OWL.RdfBased.OpposedCheckTests
  L4Factoidal.OWL.RdfBased.OpposedConclusionTests
  L4Factoidal.OWL.RdfBased.OpposedTailTests
  L4Factoidal.OWL.RdfBased.OpposedUnionInput
  L4Factoidal.OWL.RdfBased.ExactModelCheckTests
  L4Factoidal.OWL.RdfBased.UnitModelCheckTests
  L4Factoidal.OWL.RdfBased.UnitModelProofTests
  L4Factoidal.OWL.RdfBased.BlankKeyModelTests
  L4Factoidal.OWL.RdfBased.ExactBoundsTests
  L4Factoidal.OWL.RdfBased.PlainXmlCheckTests
  L4Factoidal.OWL.RdfBased.MinimumCheckTests
  L4Factoidal.OWL.RdfBased.InverseMaximumTests
  L4Factoidal.OWL.RdfBased.DistinctMaximumTests
  L4Factoidal.OWL.RdfBased.SharedLiteralTests
  L4Factoidal.OWL.RdfBased.SharedValueCheckTests
  L4Factoidal.OWL.RdfBased.Model.Expanded.Tests
  L4Factoidal.OWL.RdfBased.FloatingFacetTests
  L4Factoidal.OWL.RdfBased.Model.CompletionTests
  L4Factoidal.OWL.RdfBased.Model.ReferenceTests
  L4Factoidal.OWL.RdfBased.Model.Standard
  L4Factoidal.OWL.Base64Tests
  L4Factoidal.OWL.DerivedStringsTests
  L4Factoidal.OWL.RdfBased.JointDatatypeTests
  L4Factoidal.OWL.RdfBased.JointStringTests
  L4Factoidal.OWL.RdfBased.JointProfileTests
  L4Factoidal.OWL.RdfBased.Rdf2004Tests
  L4Factoidal.OWL.RdfBased.DatatypeMapsTests
  L4Factoidal.OWL.RdfBased.SemanticTablesTests
  L4Factoidal.OWL.RdfBased.SharedRestrictionCheckTests
  L4Factoidal.OWL.RdfBased.Tests
  L4Factoidal.OWL.RdfBased.BalancedTests
  Harness.Main
  Harness.RdfSemanticsRun
  Harness.ShaclProbeMain
  L4Factoidal.OWL.RLTests
  L4Factoidal.OWL.RLTheorems
  L4Factoidal.OWL.RLSemiNaiveTheorems
  L4Factoidal.Unified.OwlRlAdequacy
  L4Factoidal.SPARQLRL.OwlRlTests
  L4Factoidal.SPARQL.ExprTests
  L4Factoidal.SPARQL.NumericDerivedTests
  L4Factoidal.SPARQL.NumericBooleanTests
  L4Factoidal.SPARQL.NumericBooleanTheorems
  Harness.OwlProbe
  Harness.OwlScopedReview
  Harness.OwlFamilyInputs
  Harness.OwlStructuralInputs
  Harness.Manifest
  L4Factoidal.RDF.Isomorphism
)
lake build "${targets[@]}"

echo "Checking the RDF 1.2 N-Triples syntax manifest and language-tag diagnostics"
lake env lean Harness/LangTagReview.lean

echo "Checking RDF/XML property grammar projections and reader results"
lake env lean Harness/RdfXmlPropertyReview.lean

echo "Checking OWL applicability, approval status and alternative tests"
lake env lean Harness/OwlApplicability.lean |
  python3 -I ../../tools/owl-applicability-audit.py --log -
python3 -I ../../tools/test-owl-applicability-audit.py

# Separate partial decision procedure. Require its per-task floors,
# complete enumeration and no incorrect definite answers.
echo 'Checking OWL 2 Direct Semantics on Functional-Style Syntax'
if ! structural=$(lake env lean Harness/OwlDirectExamples.lean); then
  printf '%s\n' "$structural" >&2
  exit 1
fi
printf '%s\n' "$structural"
python3 ../../tools/owl-catalogue-audit.py --structural-log - <<<"$structural"

# The generator proposes the finite relations. The two model proofs
# check them independently, including the optional restriction link.
python3 ../../tools/gen-owl-model.py | diff -u L4Factoidal/OWL/RdfBased/Model/Matrix.lean -

lake env lean Harness/OwlRdfRestrictionReview.lean

# Check the partial rule clients independently of the native probe.
# Each previously unproved task is retained in this table.
if ! rdf_rules=$(lake env lean Harness/OwlRdfRulesReview.lean); then
  printf '%s\n' "$rdf_rules" >&2
  exit 1
fi
grep -v $'^ROW\t' <<<"$rdf_rules"
grep $'^ROW\t' <<<"$rdf_rules" | cut -f2- |
  diff -u ../../docs/test-results/owl-rdf-rule-transfer.tsv -
# Preserve both tasks in the ordinary table. Pin paired conflicts separately.
{ printf 'id\tstatus\tiri\n'; grep $'^PAIR\t' <<<"$rdf_rules" | cut -f2-; } |
  diff -u ../../docs/test-results/owl-rdf-first-omission.tsv -
python3 ../../tools/owl-catalogue-audit.py --rdf-rule-table ../../docs/test-results/owl-rdf-rule-transfer.tsv

# The joint map requires the external lexical parameters and two legal XML forms.
# Its evidence and the universal rule evidence have separate provenance.
if ! rdf_joint=$(lake env lean Harness/OwlRdfJointReview.lean); then
  printf '%s\n' "$rdf_joint" >&2
  exit 1
fi
grep -v $'^ROW\t' <<<"$rdf_joint"
grep $'^ROW\t' <<<"$rdf_joint" | cut -f2- |
  diff -u ../../docs/test-results/owl-rdf-joint-models.tsv -
python3 ../../tools/owl-catalogue-audit.py \
  --rdf-rule-table ../../docs/test-results/owl-rdf-rule-transfer.tsv \
  --rdf-joint-table ../../docs/test-results/owl-rdf-joint-models.tsv

# A root document with owl:imports and a collection with a supplied
# graph have separate answers. Check the exact exclusion inventory.
if ! rdf_imports=$(lake env lean Harness/OwlImportExample.lean); then
  printf '%s\n' "$rdf_imports" >&2
  exit 1
fi
grep -v $'^ROW\t' <<<"$rdf_imports"
grep $'^ROW\t' <<<"$rdf_imports" | cut -f2- |
  diff -u ../../docs/test-results/owl-rdf-imports.tsv -
awk -F '\t' '$5 == "import context" {print $1, $2, $3, $6}' \
  ../../docs/test-results/owl-rdf-joint-models.tsv |
  diff -u - <(awk -F '\t' 'NR > 1 {print $1, $2, $3, $6}' ../../docs/test-results/owl-rdf-imports.tsv)

# Compare root, indiscriminate inclusion and following asserted links.
if ! rdf_chains=$(lake env lean Harness/OwlImportChains.lean); then
  printf '%s\n' "$rdf_chains" >&2
  exit 1
fi
grep -v $'^ROW\t' <<<"$rdf_chains"
grep $'^ROW\t' <<<"$rdf_chains" | cut -f2- |
  diff -u ../../docs/test-results/owl-rdf-import-chains.tsv -
python3 -I ../../tools/owl-import-audit.py
python3 -I ../../tools/test-owl-import-audit.py

# The XML-sensitive proof only applies to the recovered source statements.
if ! rdf_plain=$(lake env lean Harness/OwlRdfPlainReview.lean); then
  printf '%s\n' "$rdf_plain" >&2
  exit 1
fi
grep -v $'^ROW\t' <<<"$rdf_plain"
grep $'^ROW\t' <<<"$rdf_plain" | cut -f2- |
  diff -u ../../docs/test-results/owl-rdf-plain.tsv -
python3 -I ../../tools/owl-plain-audit.py
python3 -I ../../tools/test-owl-plain-audit.py

# Table 1 on the separate Functional Syntax inputs, with prefix diagnostics.
if ! rdf_forward=$(lake env lean Harness/OwlRdfForwardReview.lean); then
  printf '%s\n' "$rdf_forward" >&2
  exit 1
fi
grep -v $'^ROW\t' <<<"$rdf_forward"
grep $'^ROW\t' <<<"$rdf_forward" | cut -f2- |
  diff -u ../../docs/test-results/owl-rdf-forward.tsv -
python3 -I ../../tools/owl-forward-audit.py
python3 -I ../../tools/owl-forward-audit.py --prefix-mode tolerant
python3 -I ../../tools/owl-forward-audit.py --prefix-mode tolerant --omit-forward-facets
python3 -I ../../tools/test-owl-forward-audit.py
python3 -I ../../tools/owl-rl-evidence-audit.py --forward --import-mode selected --prefix-mode tolerant

# Deliberately separate results under substitute datatype meanings.
if ! rdf_examples=$(lake env lean Harness/OwlRdfModelReview.lean); then
  printf '%s\n' "$rdf_examples" >&2
  exit 1
fi
grep -v $'^ROW\t' <<<"$rdf_examples"
grep $'^ROW\t' <<<"$rdf_examples" | cut -f2- |
  diff -u ../../docs/test-results/owl-rdf-example-models.tsv -
python3 ../../tools/owl-catalogue-audit.py --rdf-example-table ../../docs/test-results/owl-rdf-example-models.tsv
python3 ../../tools/test-owl-catalogue-audit.py RdfRuleCatalogue RdfJointCatalogue

lake env lean Harness/OwlDirectModelReview.lean
lake env lean Harness/OwlRationalReview.lean

# One Direct review per required form. Keep the two grammar policies,
# prefix checks and side models independent of the atomic graph API.
if ! structural=$(lake env lean Harness/OwlStructuralReview.lean); then
  printf '%s\n' "$structural" >&2
  exit 1
fi
grep -v $'^ROW\t' <<<"$structural"
grep $'^ROW\t' <<<"$structural" | cut -f2- |
  diff -u ../../docs/test-results/owl-checked-structural.tsv -
python3 -I ../../tools/owl-structural-audit.py
python3 -I ../../tools/test-owl-structural-audit.py

# Keep Functional Syntax findings separate from proposed answers.
# An XML diagnostic requires the fragment law to justify exclusion.
if ! checked_functional=$(lake env lean Harness/OwlFunctionalReview.lean); then
  printf '%s\n' "$checked_functional" >&2
  exit 1
fi
grep -v $'^ROW\t' <<<"$checked_functional"
grep $'^ROW\t' <<<"$checked_functional" | cut -f2- |
  diff -u ../../docs/test-results/owl-checked-functional.tsv -

# Repeat the RDF/XML portion on both Table 5 interpretations. A failed
# search and a certified obstruction must remain distinguishable.
if ! checked_mapping=$(lake env lean Harness/OwlCheckedMappingReview.lean); then
  printf '%s\n' "$checked_mapping" >&2
  exit 1
fi
grep -v $'^ROW\t' <<<"$checked_mapping"
grep $'^ROW\t' <<<"$checked_mapping" | cut -f2- |
  diff -u ../../docs/test-results/owl-checked-mapping.tsv -
python3 -I ../../tools/owl-checked-mapping-audit.py
python3 -I ../../tools/test-owl-checked-mapping-audit.py

# Check necessary conditions for mapping separately from reasoning scores.
if ! inputs=$(lake env lean Harness/OwlHeaderReview.lean); then
  printf '%s\n' "$inputs" >&2
  exit 1
fi
printf '%s\n' "$inputs"

# Per-document diagnostics are separate from DL reasoning scores.
echo 'Checking OWL 2 RDF mapping on standalone and importing catalogue inputs'
if ! mapping=$(lake env lean Harness/OwlMappingReview.lean); then
  printf '%s\n' "$mapping" >&2
  exit 1
fi
printf '%s\n' "$mapping"
python3 ../../tools/owl-catalogue-audit.py --mapping-log - <<<"$mapping"
python3 ../../tools/owl-family-audit.py --log - <<<"$mapping"
python3 ../../tools/owl-witness-audit.py --log - --min-correct 364 --min-approved 317 \
  --input-log <(printf '%s\n' "$inputs") \
  --preserve ../../docs/test-results/owl-direct-witness-baseline.tsv <<<"$mapping"

# Keep the competing Table 5 interpretation separate from the default
# witness table, including its unresolved tasks and datatype assumptions.
python3 ../../tools/owl-witness-audit.py --log - --input-log <(printf '%s\n' "$inputs") \
  --table5-tsv <<<"$mapping" |
  diff -u ../../docs/test-results/owl-direct-table5-any-object.tsv -
python3 ../../tools/test-owl-witness-audit.py

# Compare both serialisations for each paired case and role. The reviewed
# table records unavailable and inequivalent inputs as well as agreements.
printf '%s\n' "$structural" "$mapping" |
  python3 ../../tools/owl-syntax-audit.py --log - --tsv |
  diff -u ../../docs/test-results/owl-direct-alignment.tsv -

# §3.1.2 also requires both ontologies of each entailment test to be
# consistent. Require a separate trace on each non-conclusion.
printf '%s\n' "$structural" "$mapping" |
  python3 ../../tools/owl-syntax-audit.py --log - --validity-tsv |
  diff -u ../../docs/test-results/owl-direct-validity.tsv -
# Change the mapping reading only. Retain the separate functional syntax results.
printf '%s\n' "$structural" "$mapping" |
  python3 ../../tools/owl-syntax-audit.py --log - --input-log <(printf '%s\n' "$inputs") --table5-tsv |
  diff -u ../../docs/test-results/owl-direct-table5-syntax.tsv -
printf '%s\n' "$structural" "$mapping" |
  python3 ../../tools/owl-syntax-audit.py --log - --input-log <(printf '%s\n' "$inputs") --blocked-tsv |
  diff -u ../../docs/test-results/owl-direct-blocked.tsv -
python3 ../../tools/test-owl-syntax-audit.py

# Account for every required logical input and every remaining lexical
# and map premise before interpreting a match on the joint datatype map.
printf '%s\n' "$structural" "$mapping" |
  python3 ../../tools/owl-scope-audit.py --log - --tsv |
  diff -u ../../docs/test-results/owl-direct-scope.tsv -
# Check the stronger XML and XSD hypotheses separately. The original
# table still measures results for unconstrained external parameters.
printf '%s\n' "$structural" "$mapping" |
  python3 ../../tools/owl-scope-audit.py --log - --grammar-tsv |
  diff -u ../../docs/test-results/owl-direct-grammars.tsv -
# A semantic answer on an axiom set does not establish DL typing.
printf '%s\n' "$structural" "$mapping" |
  python3 ../../tools/owl-scope-audit.py --log - --typing-tsv |
  diff -u ../../docs/test-results/owl-direct-typing.tsv -
# Check each imported ontology in its own closure. Version conventions
# stay separate from this subset of mandatory DL conditions.
printf '%s\n' "$structural" "$mapping" |
  python3 ../../tools/owl-scope-audit.py --log - --structural-tsv |
  diff -u ../../docs/test-results/owl-direct-structure.tsv -
# One family and datatype map for the DL and profile evidence.
printf '%s\n' "$structural" "$mapping" |
  python3 ../../tools/owl-scope-audit.py --log - --membership-tsv |
  diff -u ../../docs/test-results/owl-direct-membership.tsv -
python3 ../../tools/test-owl-scope-audit.py
# Compare every explicit profile label once per test, across all
# normative inputs. Keep the separate declaration evidence visible.
printf '%s\n' "$structural" "$mapping" "$inputs" |
  python3 ../../tools/owl-profile-family-audit.py --log - --tsv |
  diff -u ../../docs/test-results/owl-profile-families.tsv -
python3 ../../tools/test-owl-profile-family-audit.py

# The runners can exit successfully for a missing manifest or a skipped
# case. Require a full score and check the diagnostics separately.
run_suite() {
  local label=$1 count=$2 output
  shift 2
  echo "Checking $label"
  if ! output=$(lake env lean --run "$@"); then
    printf '%s\n' "$output" >&2
    return 1
  fi
  printf '%s\n' "$output"
  if ! grep -Eq "^(shacl-(core|sparql) )?TOTAL: $count pass, 0 fail, 0 skip, 0 unsupported \\(out of $count\\)$" <<<"$output" ||
      ! grep -q '^HARNESS-DIAG' <<<"$output" ||
      grep -Eq '^HARNESS-DIAG.*(no_manifest|zero_tests|budget_exceeded|cap_hits|parse_failures)=[1-9]' <<<"$output"; then
    echo "Missing or unexpected score or diagnostics for $label" >&2
    return 1
  fi
  if [[ $label == shipped* ]] && ! grep -Eq '^engine: shipped; .* [1-9][0-9]* answered by the backend runner' <<<"$output"; then
    echo "No SPARQL query reached the backend" >&2
    return 1
  fi
  if [[ $label == 'OWL 2 RL' ]]; then
    # Reuse this run for the fixture diagnostics. Only the independent
    # RDF-Based replays above supply evidence for the per-task table.
    python3 -I ../../tools/owl-rl-evidence-audit.py --probe-log - --tsv <<<"$output" |
      diff -u ../../docs/test-results/owl-rl-evidence.tsv -
  fi
}

run_suite 'RDF 1.1 semantics' 48 Harness/Main.lean --quiet "$rdf11"
run_suite 'RDF 1.2 semantics' 29 Harness/Main.lean --quiet "$rdf12"
run_suite 'SPARQL OPTIONAL and filters' 12 Harness/Main.lean --quiet "$optional" "$optionalFilter"
run_suite 'SPARQL 1.1 Query' 353 Harness/Main.lean --quiet "$sparql"
run_suite 'shipped SPARQL 1.1 Query' 353 Harness/Main.lean --quiet --engine=shipped "$sparql"
run_suite 'SPARQL 1.1 Update' 157 Harness/Main.lean --quiet "$update"
run_suite 'OWL 2 RL' 126 Harness/OwlProbe.lean profile-RL.rdf
python3 -I ../../tools/test-owl-rl-evidence-audit.py
run_suite 'SHACL core' 98 Harness/ShaclProbeMain.lean "$shacl/core/manifest.ttl"
run_suite 'SHACL SPARQL' 22 Harness/ShaclProbeMain.lean "$shacl/sparql/manifest.ttl"
run_suite 'SHACL 1.2 core' 138 Harness/ShaclProbeMain.lean "$shacl12/core/manifest.ttl"
run_suite 'SHACL 1.2 SPARQL' 25 Harness/ShaclProbeMain.lean "$shacl12/sparql/manifest.ttl"
