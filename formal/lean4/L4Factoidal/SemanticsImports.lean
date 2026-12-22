/-
Dependency check for independent specifications. Inspect the actual
import edges in Lean's environment, including transitive dependencies.
The scoped RDF-to-OWL mapping is checked separately. It can depend on
the specifications but cannot become a dependency of a specification.
-/
import Lean.Elab.Command
import L4Factoidal.Spec
import L4Factoidal.OWL.AtomicGraphSemantics

open Lean in
run_cmd do
  let allowed : List Name := [
    `L4Factoidal.Spec,
    `L4Factoidal.RDF.Terms, `L4Factoidal.RDF.GraphDenotation,
    `L4Factoidal.RDF.Instance, `L4Factoidal.RDF.Interpolation, `L4Factoidal.RDF.Interpretation,
    `L4Factoidal.RDF.ContainerMembership, `L4Factoidal.RDF.VocabularyAxioms,
    `L4Factoidal.RDFS.Vocabulary,
    `L4Factoidal.RDF.Spec12, `L4Factoidal.RDF.Spec12Facts,
    `L4Factoidal.RDF.Spec12Typing, `L4Factoidal.RDF.Spec12Regimes,
    `L4Factoidal.RDF.Spec12Interpolation,
    `L4Factoidal.OWL.Spec, `L4Factoidal.OWL.DirectSpec, `L4Factoidal.OWL.DirectImports,
    `L4Factoidal.OWL.StructuralEquivalence, `L4Factoidal.OWL.StructuralArity,
    `L4Factoidal.OWL.AnonymousScope, `L4Factoidal.OWL.DLImports,
    `L4Factoidal.OWL.DatatypeVocabulary, `L4Factoidal.OWL.EntityTyping,
    `L4Factoidal.OWL.EntityVocabulary, `L4Factoidal.OWL.GlobalAnonymous,
    `L4Factoidal.OWL.GlobalChains, `L4Factoidal.OWL.GlobalDatatypes,
    `L4Factoidal.OWL.GlobalHierarchy, `L4Factoidal.OWL.GlobalPositions,
    `L4Factoidal.OWL.GlobalRestrictions, `L4Factoidal.OWL.GlobalRoles,
    `L4Factoidal.OWL.StructuralConditions,
    `L4Factoidal.OWL.MappingAnnotationProperties, `L4Factoidal.OWL.MappingAnnotations,
    `L4Factoidal.OWL.MappingAxiomAnnotations, `L4Factoidal.OWL.MappingAxioms,
    `L4Factoidal.OWL.MappingBinaryAxioms, `L4Factoidal.OWL.MappingClassExpressions,
    `L4Factoidal.OWL.MappingCompoundAxioms, `L4Factoidal.OWL.MappingDataExpressions,
    `L4Factoidal.OWL.MappingDeclarations, `L4Factoidal.OWL.MappingDecoration,
    `L4Factoidal.OWL.MappingExpressions, `L4Factoidal.OWL.MappingFamily,
    `L4Factoidal.OWL.MappingConformance,
    `L4Factoidal.OWL.MappingFamilySemantics, `L4Factoidal.OWL.MappingHeader,
    `L4Factoidal.OWL.MappingIncludes, `L4Factoidal.OWL.MappingList,
    `L4Factoidal.OWL.MappingNamed, `L4Factoidal.OWL.MappingPreparation,
    `L4Factoidal.OWL.MappingReification, `L4Factoidal.OWL.MappingSequence,
    `L4Factoidal.OWL.MappingSpec, `L4Factoidal.OWL.MappingVocabulary,
    `L4Factoidal.OWL.BooleanSemantics, `L4Factoidal.OWL.StringSemantics,
    `L4Factoidal.OWL.RealValues, `L4Factoidal.OWL.IntegerTypes,
    `L4Factoidal.OWL.NumericLexical, `L4Factoidal.OWL.NumericSpaces,
    `L4Factoidal.OWL.NumericSemantics, `L4Factoidal.OWL.NumericSupport,
    `L4Factoidal.OWL.NumericRestrictions, `L4Factoidal.OWL.NumericCardinality,
    `L4Factoidal.OWL.FiniteCardinality, `L4Factoidal.OWL.InverseBound,
    `L4Factoidal.OWL.PrimitiveSpaces, `L4Factoidal.OWL.PrimitiveMap,
    `L4Factoidal.OWL.DatatypeSum, `L4Factoidal.OWL.NumericEmbedding,
    `L4Factoidal.OWL.PrimitiveEmbedding, `L4Factoidal.OWL.BinaryScale,
    `L4Factoidal.OWL.FloatingLexical, `L4Factoidal.OWL.FloatingValues,
    `L4Factoidal.OWL.FloatingScale, `L4Factoidal.OWL.FloatingRounding,
    `L4Factoidal.OWL.FloatingMapping, `L4Factoidal.OWL.FloatingSemantics,
    `L4Factoidal.OWL.FloatingMap, `L4Factoidal.OWL.FloatingLaws, `L4Factoidal.OWL.FloatingGrid,
    `L4Factoidal.OWL.TimeCalendar, `L4Factoidal.OWL.TimeSpelling, `L4Factoidal.OWL.TimeLexical,
    `L4Factoidal.OWL.TimeOrder, `L4Factoidal.OWL.TimeIdentity, `L4Factoidal.OWL.TimeSeconds,
    `L4Factoidal.OWL.TimeImage, `L4Factoidal.OWL.TimeSupport, `L4Factoidal.OWL.TimeEmbedding,
    `L4Factoidal.OWL.TimeSemantics, `L4Factoidal.OWL.TimeMap, `L4Factoidal.OWL.TimeLaws,
    `L4Factoidal.OWL.PatternLanguage, `L4Factoidal.OWL.PatternForm,
    `L4Factoidal.OWL.PatternSemantics, `L4Factoidal.OWL.PatternMap,
    `L4Factoidal.OWL.DirectData,
    `L4Factoidal.OWL.DirectScope, `L4Factoidal.OWL.DirectExpressions,
    `L4Factoidal.OWL.DirectAxioms, `L4Factoidal.OWL.DirectModels,
    `L4Factoidal.OWL.NumericEnumeration, `L4Factoidal.OWL.DirectDistinctSuccessors,
    `L4Factoidal.OWL.RedundantListTypes,
    `L4Factoidal.OWL.MappingHeaderFailure,
    `L4Factoidal.OWL.MappingAssignmentFailure,
    `L4Factoidal.OWL.MappingListFailure,
    `L4Factoidal.OWL.MappingListTypeFailure,
    `L4Factoidal.OWL.MappingSimpleBody,
    `L4Factoidal.OWL.ToolConformance, `L4Factoidal.OWL.DirectQueryAnswers,
    `L4Factoidal.OWL.DirectSuccessorPath, `L4Factoidal.OWL.DirectDataUniqueness,
    `L4Factoidal.OWL.DirectBooleanClasses, `L4Factoidal.OWL.NumericRangeBounds,
    `L4Factoidal.OWL.DirectTestInputs, `L4Factoidal.OWL.DirectEquivalenceChains,
    `L4Factoidal.OWL.DirectDataExistence,
    `L4Factoidal.OWL.DirectDisjointBounds,
    `L4Factoidal.OWL.DirectFunctionalEquivalence,
    `L4Factoidal.OWL.DirectNominalRelations,
    `L4Factoidal.OWL.DirectSharedSuccessor,
    `L4Factoidal.OWL.DirectNominalClauses,
    `L4Factoidal.OWL.DirectChainAssertion,
    `L4Factoidal.OWL.DirectMembership,
    `L4Factoidal.OWL.DirectEnumerationOverlap,
    `L4Factoidal.OWL.DirectCardinalBounds, `L4Factoidal.OWL.DirectProjection,
    `L4Factoidal.OWL.DirectConsequences, `L4Factoidal.OWL.DirectCountermodels,
    `L4Factoidal.OWL.DirectExistential, `L4Factoidal.OWL.DirectSelf,
    `L4Factoidal.OWL.DirectDifference, `L4Factoidal.OWL.DirectRange,
    `L4Factoidal.OWL.DirectKeyEditions, `L4Factoidal.OWL.DirectImplications,
    `L4Factoidal.OWL.DirectQueries, `L4Factoidal.OWL.DirectLocality,
    `L4Factoidal.OWL.DirectExpressionLaws, `L4Factoidal.OWL.DirectAxiomLaws,
    `L4Factoidal.OWL.DirectOntologyLaws, `L4Factoidal.OWL.DirectImportsModel,
    `L4Factoidal.OWL.DirectFragment, `L4Factoidal.OWL.DirectEditions, `L4Factoidal.OWL.DirectSemantics,
    `L4Factoidal.OWL.Vocabulary, `L4Factoidal.OWL.RLCollection,
    `L4Factoidal.OWL.StructuralSpec, `L4Factoidal.OWL.ProfileSpec,
    `L4Factoidal.OWL.ProfileEL, `L4Factoidal.OWL.ProfileQL,
    `L4Factoidal.OWL.ProfileELRange, `L4Factoidal.OWL.ProfileAnnotations,
    `L4Factoidal.OWL.ProfileVocabulary, `L4Factoidal.OWL.ProfileConditions,
    `L4Factoidal.OWL.PrefixSpec, `L4Factoidal.OWL.ProfileIdentification,
    `L4Factoidal.OWL.Conformance2004,
    `L4Factoidal.OWL.RdfCompatible2004,
    `L4Factoidal.OWL.ConformanceSpec, `L4Factoidal.OWL.ConsistencyReduction,
    `L4Factoidal.OWL.RdfBased.VocabularyTables,
    `L4Factoidal.OWL.RdfBased.BooleanTables,
    `L4Factoidal.OWL.RdfBased.RestrictionTables,
    `L4Factoidal.OWL.RdfBased.FacetTable,
    `L4Factoidal.OWL.RdfBased.RelationTables,
    `L4Factoidal.OWL.RdfBased.PropertyTables,
    `L4Factoidal.OWL.RdfBased.SharedRestriction,
    `L4Factoidal.OWL.RdfBased.DatatypeMaps, `L4Factoidal.OWL.RdfBased.FacetConsequences,
    `L4Factoidal.OWL.RdfBased.SemanticTables, `L4Factoidal.OWL.RdfBased.Interpretations,
    `L4Factoidal.OWL.RdfBased.Conditions,
    `L4Factoidal.SHACL.PathSyntax, `L4Factoidal.SHACL.PathSpec,
    `L4Factoidal.SPARQL.BagSpec,
    `L4Factoidal.SPARQL.MinusSpec,
    `L4Factoidal.RDF.Spec11,
    `L4Factoidal.SPARQL.BgpSemantics, `L4Factoidal.SHACL.Vocabulary,
    `L4Factoidal.SHACL.InstanceSpec]
  let env ← getEnv
  for src in `L4Factoidal.OWL.AtomicGraphSemantics :: allowed do
    let some idx := env.getModuleIdx? src
      | throwError "Missing module in specification entry points: {src}"
    let some data := env.header.moduleData[idx]?
      | throwError "No module data for {src}"
    for dep in data.imports do
      let dst := dep.module
      if [`Init, `Std, `Lean].any (·.isPrefixOf dst) then continue
      unless allowed.contains dst do
        throwError "Unexpected import in independent semantics: {src} imports {dst}"
      if [`L4Factoidal.RDF.Terms, `L4Factoidal.OWL.DirectSpec, `L4Factoidal.OWL.ConformanceSpec].contains src then
        throwError "Abstract definitions must stand alone: {src} imports {dst}"
