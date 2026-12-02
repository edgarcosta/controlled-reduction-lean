import PoleReduction.Toric.WeightedSpecialization
import PoleReduction.Algorithm.VerifiedProjectiveAlgorithm
import PoleReduction.Algorithm.AllCoefficientReconstruction
import PoleReduction.Algorithm.IntegerResidueDecoding
import PoleReduction.Algorithm.FiniteDeterminant
import PoleReduction.Algorithm.FiniteFrobeniusProduct
import PoleReduction.Algorithm.FiniteCutoffs
import PoleReduction.Algorithm.AllCoefficientBudget
import PoleReduction.Algorithm.VerifiedProjectiveColumns
import PoleReduction.Algorithm.ProjectiveColumnNormalization
import PoleReduction.Algorithm.ProjectiveSparseCongruence
import PoleReduction.Algorithm.FiniteProjectiveSparseSum
import PoleReduction.Algorithm.ProjectiveTerminalCoordinates
import PoleReduction.Algorithm.ProjectiveReductionRounding
import PoleReduction.Algorithm.ProjectiveReductionInterpretation
import PoleReduction.Algorithm.ProjectiveReductionSchedule
import PoleReduction.Algorithm.FiniteProjectiveReductionMaps
import PoleReduction.Algorithm.ComputedProjectiveSplittings
import PoleReduction.Algorithm.ComputedGriffithsBasis
import PoleReduction.Algorithm.IntegralComputedComplements
import PoleReduction.Algorithm.OrderedElimination
import PoleReduction.Algorithm.ProjectiveCoefficientMatrices
import PoleReduction.Algorithm.HomogeneousEnumeration
import PoleReduction.Algorithm.ProjectiveInput
import PoleReduction.Algorithm.ExactModularDivision
import PoleReduction.Algorithm.FiniteCoefficientOperations
import PoleReduction.Algorithm.TruncatedCoefficients
import PoleReduction.Algorithm.CoefficientInput
import PoleReduction.Toric.FanConstruction.SignRefinement
import PoleReduction.Toric.FanConstruction.GlobalDescent
import PoleReduction.Toric.FanConstruction.WeightDescent
import PoleReduction
import PoleReduction.Toric.FanConstruction.Basic
import PoleReduction.Toric.FanConstruction.LocalStar
import PoleReduction.Toric.FanConstruction.StarIntersections
import PoleReduction.Toric.FanConstruction.StarCover
import PoleReduction.Toric.SmoothFanExistence
import Lean.Util.CollectAxioms

/-! # Trust check for the public precision theorems -/

open Lean Elab Command

run_cmd do
  let endpoints := #[

    ``Projective.VerifiedAlgorithm.projectiveAlgorithmRank,
    ``Projective.VerifiedAlgorithm.projectiveCoordinateSets,
    ``Projective.VerifiedAlgorithm.mem_projectiveCoordinateSets,
    ``Projective.VerifiedAlgorithm.projectiveCoordinateCheck,
    ``Projective.VerifiedAlgorithm.projectiveSelectedCoordinates,
    ``Projective.VerifiedAlgorithm.ProjectiveAlgorithmScope,
    ``Projective.VerifiedAlgorithm.projectiveAlgorithmScope_of_degree_gt,
    ``Projective.VerifiedAlgorithm.projectiveSelectedCoordinates_valid,
    ``Projective.VerifiedAlgorithm.projectiveSelectedInput,
    ``Projective.VerifiedAlgorithm.projectiveAlgorithmRelative,
    ``Projective.VerifiedAlgorithm.projectiveAlgorithmStorage,
    ``Projective.VerifiedAlgorithm.projectiveAlgorithmMatrix,
    ``Projective.VerifiedAlgorithm.projectiveAlgorithmResidue,
    ``Projective.VerifiedAlgorithm.ProjectiveAlgorithmCohomology,
    ``Projective.VerifiedAlgorithm.projectiveExactMatrix,
    ``Projective.VerifiedAlgorithm.ProjectiveFrobeniusComparison.mk,
    ``Projective.VerifiedAlgorithm.projectiveTarget,
    ``Projective.VerifiedAlgorithm.ProjectiveIntegralWeilBound,
    ``Projective.VerifiedAlgorithm.ProjectiveAlgorithmPoint,
    ``Projective.VerifiedAlgorithm.projectiveAlgorithmPoint_finite,
    ``Projective.VerifiedAlgorithm.ProjectiveAlgorithmZetaFunction,
    ``Projective.VerifiedAlgorithm.projectiveTateDenominator,

    ``Projective.VerifiedAlgorithm.projectiveAlgorithm,
    ``Projective.VerifiedAlgorithm.projectiveAlgorithm_eq_none_iff,
    ``Projective.VerifiedAlgorithm.projectiveAlgorithm_some_check,
    ``Projective.VerifiedAlgorithm.projectiveAlgorithm_complete,
    ``Projective.VerifiedAlgorithm.projectiveAlgorithm_correct,
    ``Projective.VerifiedAlgorithm.projectiveAlgorithm_zeta,
    ``Projective.VerifiedAlgorithm.projectiveAlgorithm_empty,

    ``Projective.VerifiedAlgorithm.reconstructCoefficients,
    ``Projective.VerifiedAlgorithm.reconstructCoefficients_coeff,
    ``Projective.VerifiedAlgorithm.reconstructCoefficients_coeff_eq,
    ``Projective.VerifiedAlgorithm.reconstructAllCoefficients,
    ``Projective.VerifiedAlgorithm.reconstructAllCoefficients_eq,
    ``Projective.VerifiedAlgorithm.reconstructAllCoefficients_zero,

    ``Projective.VerifiedAlgorithm.decodeIntegerResidue,
    ``Projective.VerifiedAlgorithm.decodeIntegerResidue_search,
    ``Projective.VerifiedAlgorithm.decodeIntegerResidue_spec,
    ``Projective.VerifiedAlgorithm.decodeIntegerResidue_eq_emod,
    ``Projective.VerifiedAlgorithm.decodeIntegerResidue_default,
    ``Projective.VerifiedAlgorithm.decodeIntegerResidue_zero_precision,
    ``Projective.VerifiedAlgorithm.decodeIntegerResidue_coeff,

    ``Projective.VerifiedAlgorithm.finiteCharpolyRev,
    ``Projective.VerifiedAlgorithm.finiteCharpolyRev_map,
    ``Projective.VerifiedAlgorithm.finiteCharpolyRev_quotient,
    ``Projective.VerifiedAlgorithm.finiteCharpolyRev_transition,
    ``Projective.VerifiedAlgorithm.finiteCharpolyRev_natDegree_le,
    ``Projective.VerifiedAlgorithm.finiteCharpolyRev_coeff_zero,
    ``Projective.VerifiedAlgorithm.finiteCharpolyRev_isEmpty,
    ``Projective.VerifiedAlgorithm.finiteCharpolyRev_precision,

    ``Projective.VerifiedAlgorithm.homogeneousRankCheck,
    ``Projective.VerifiedAlgorithm.homogeneousRankCheck_iff,
    ``Projective.VerifiedAlgorithm.homogeneousRankCheck_iff_rank,
    ``Projective.VerifiedAlgorithm.homogeneous_mem_ideal_of_degree_mem,
    ``Projective.VerifiedAlgorithm.homogeneousRankCheck_decompositions,
    ``Projective.VerifiedAlgorithm.controlledRankCheck,
    ``Projective.VerifiedAlgorithm.controlledRankCheck_smooth,
    ``Projective.VerifiedAlgorithm.controlledRankCheck_of_smooth,
    ``Projective.VerifiedAlgorithm.controlledRankCheck_univ_of_smooth,
    ``Projective.VerifiedAlgorithm.controlledRankCheck_decompositions,
    ``Projective.VerifiedAlgorithm.controlledSeed_residue_mem_of_macaulay,
    ``Projective.VerifiedAlgorithm.projectiveColumnRankCheck,
    ``Projective.VerifiedAlgorithm.projectiveColumnsOfRank,
    ``Projective.VerifiedAlgorithm.projectiveColumnsOfRank_representative,
    ``Projective.VerifiedAlgorithm.projectiveColumnsOfRank_precision,
    ``Projective.VerifiedAlgorithm.projectiveColumns_eq_none_iff,
    ``Projective.VerifiedAlgorithm.projectiveColumns_some_check,
    ``Projective.VerifiedAlgorithm.projectiveColumns_isSome_of_smooth,
    ``Projective.VerifiedAlgorithm.projectiveColumns_isSome_of_univ,
    ``Projective.VerifiedAlgorithm.projectiveColumns_decompositions,

    ``Projective.VerifiedAlgorithm.finiteFrobeniusProduct,
    ``Projective.VerifiedAlgorithm.finiteFrobeniusProduct_zero,
    ``Projective.VerifiedAlgorithm.finiteFrobeniusProduct_one,
    ``Projective.VerifiedAlgorithm.finiteFrobeniusProduct_succ,
    ``Projective.VerifiedAlgorithm.finiteFrobeniusProduct_map,
    ``Projective.VerifiedAlgorithm.finiteFrobeniusProduct_column_divisible,
    ``Projective.VerifiedAlgorithm.finiteFrobeniusProduct_precision_truncated,
    ``Projective.VerifiedAlgorithm.finiteFrobeniusProduct_precision,

    ``Projective.VerifiedAlgorithm.columnCutoff,
    ``Projective.VerifiedAlgorithm.columnCutoff_search,
    ``Projective.VerifiedAlgorithm.columnCutoff_spec,
    ``Projective.VerifiedAlgorithm.columnCutoff_minimal,
    ``Projective.VerifiedAlgorithm.columnCutoff_tail,
    ``Projective.VerifiedAlgorithm.workingBudget,
    ``Projective.VerifiedAlgorithm.workingBudget_eq_max,
    ``Projective.VerifiedAlgorithm.workingBudget_valid,
    ``Projective.VerifiedAlgorithm.workingBudget_pos,
    ``Projective.VerifiedAlgorithm.columnBudget,
    ``Projective.VerifiedAlgorithm.computedColumnBudget,
    ``Projective.VerifiedAlgorithm.computedColumnBudget_relative_le,
    ``Projective.VerifiedAlgorithm.computedColumnBudget_relative_of_pos,
    ``Projective.VerifiedAlgorithm.computedColumnBudget_pos,
    ``Projective.VerifiedAlgorithm.computedColumnBudget_rank_zero,
    ``Projective.VerifiedAlgorithm.projectiveColumns_rank_zero,

    ``Projective.VerifiedAlgorithm.coefficientBound,
    ``Projective.VerifiedAlgorithm.coefficientBound_zero,
    ``Projective.VerifiedAlgorithm.coefficientBound_eq_ceil,
    ``Projective.VerifiedAlgorithm.coefficientBound_of_weil,
    ``Projective.VerifiedAlgorithm.coefficientPrecision,
    ``Projective.VerifiedAlgorithm.coefficientPrecision_search,
    ``Projective.VerifiedAlgorithm.coefficientPrecision_valid,
    ``Projective.VerifiedAlgorithm.coefficientPrecision_minimal,
    ``Projective.VerifiedAlgorithm.uniformCoefficientPrecision,
    ``Projective.VerifiedAlgorithm.uniformCoefficientPrecision_empty,
    ``Projective.VerifiedAlgorithm.coefficientPrecision_le_uniform,
    ``Projective.VerifiedAlgorithm.allCoefficientBudget,
    ``Projective.VerifiedAlgorithm.allCoefficientBudget_rank_zero,
    ``Projective.VerifiedAlgorithm.uniformCoefficientPrecision_weighted,
    ``Projective.VerifiedAlgorithm.uniformCoefficientPrecision_coeff_congr,
    ``Projective.VerifiedAlgorithm.allCoefficientBudget_valid,
    ``Projective.VerifiedAlgorithm.allCoefficientBudget_constant,
    ``Projective.VerifiedAlgorithm.computedAllCoefficientBudget,
    ``Projective.VerifiedAlgorithm.computedGriffithsWeight_add_pole,
    ``Projective.VerifiedAlgorithm.computedAllCoefficientBudget_valid,

    ``Projective.ToricChart.reduction_of_weighted_sum_eq_zero,
    ``Projective.ToricChart.exists_faceSupport_refinement,
    ``Projective.ToricChart.reduction_of_laurent_sum_eq_zero,

    ``Projective.VerifiedAlgorithm.ProjectiveColumnInput,
    ``Projective.VerifiedAlgorithm.ProjectiveColumnBudget,
    ``Projective.VerifiedAlgorithm.ProjectiveColumnIndex,
    ``Projective.VerifiedAlgorithm.projectiveColumnPole,
    ``Projective.VerifiedAlgorithm.projectiveFiniteColumn,
    ``Projective.VerifiedAlgorithm.projectiveColumns,
    ``Projective.VerifiedAlgorithm.projectiveColumns_representative,
    ``Projective.VerifiedAlgorithm.projectiveColumns_precision,

    ``Projective.VerifiedAlgorithm.projectiveDenominator,
    ``Projective.VerifiedAlgorithm.projectiveDivisionLoss,
    ``Projective.VerifiedAlgorithm.projectiveDivisionLoss_bounds,
    ``Projective.VerifiedAlgorithm.projectiveDivisionLoss_nonneg,
    ``Projective.VerifiedAlgorithm.projectiveDivisionLoss_le_workingPrecision,
    ``Projective.VerifiedAlgorithm.projectiveDenominatorUnit,
    ``Projective.VerifiedAlgorithm.projectiveDenominator_factorization,
    ``Projective.VerifiedAlgorithm.normalizedProjectiveColumn,
    ``Projective.VerifiedAlgorithm.normalizedProjectiveColumn_truncate,
    ``Projective.VerifiedAlgorithm.terminalBlockInput,
    ``Projective.VerifiedAlgorithm.terminalBlockInput_map,
    ``Projective.VerifiedAlgorithm.projectiveCarriedVector,
    ``Projective.VerifiedAlgorithm.projectiveCarriedLift,
    ``Projective.VerifiedAlgorithm.projectiveCarriedVector_truncate,
    ``Projective.VerifiedAlgorithm.terminalBlockInput_spec,
    ``Projective.VerifiedAlgorithm.projectiveCarriedLift_spec,
    ``Projective.VerifiedAlgorithm.projectiveCarriedBlocks,
    ``Projective.VerifiedAlgorithm.projectiveCarriedBlocks_pole,
    ``Projective.VerifiedAlgorithm.projectiveCarried_rounding,
    ``Projective.VerifiedAlgorithm.projectiveCarried_precision,
    ``Projective.VerifiedAlgorithm.projectiveCarriedLift_divisible,
    ``Projective.VerifiedAlgorithm.projectiveCarried_divisible,
    ``Projective.VerifiedAlgorithm.normalizedProjectiveColumn_spec,

    ``Projective.VerifiedAlgorithm.finiteProjectiveSparseLift,
    ``Projective.VerifiedAlgorithm.finiteProjectiveSparseLift_eq_rounded,
    ``Projective.VerifiedAlgorithm.finiteProjectiveSparse_class_congr,
    ``Projective.VerifiedAlgorithm.finiteProjectiveSparse_regroup,

    ``Projective.VerifiedAlgorithm.finiteProjectiveSparseNumerator,
    ``Projective.VerifiedAlgorithm.finiteProjectiveSparseNumerator_spec,
    ``Projective.VerifiedAlgorithm.finiteProjectiveSparse_support,
    ``Projective.VerifiedAlgorithm.finiteProjectiveSparse_support_count_le,
    ``Projective.VerifiedAlgorithm.TerminalInputIndex,
    ``Projective.VerifiedAlgorithm.TerminalRelations,
    ``Projective.VerifiedAlgorithm.TerminalQuotients,
    ``Projective.VerifiedAlgorithm.terminalRemainderMatrix,
    ``Projective.VerifiedAlgorithm.terminalCoefficient,
    ``Projective.VerifiedAlgorithm.terminalDivergenceMatrix,
    ``Projective.VerifiedAlgorithm.terminalClearedMatrix,
    ``Projective.VerifiedAlgorithm.terminalFactorialUnit,
    ``Projective.VerifiedAlgorithm.exactTerminalCoordinates,
    ``Projective.VerifiedAlgorithm.terminalCoordinates,
    ``Projective.VerifiedAlgorithm.terminalCoordinates_truncate,
    ``Projective.VerifiedAlgorithm.terminalClassMap,
    ``Projective.VerifiedAlgorithm.terminalClearedMatrix_spec,
    ``Projective.VerifiedAlgorithm.exactTerminalCoordinates_spec,
    ``Projective.VerifiedAlgorithm.terminalCoordinates_mem,
    ``Projective.VerifiedAlgorithm.terminalCoordinates_factorial,
    ``Projective.VerifiedAlgorithm.terminalCoordinates_transition,
    ``Projective.VerifiedAlgorithm.terminalCoordinates_spec,
    ``Projective.VerifiedAlgorithm.homogeneousRepresentative,
    ``Projective.VerifiedAlgorithm.homogeneousRepresentative_truncate,
    ``Projective.VerifiedAlgorithm.finiteProjectiveCarried,
    ``Projective.VerifiedAlgorithm.finiteProjectiveCarried_pole,
    ``Projective.VerifiedAlgorithm.finiteProjectiveCarried_truncate,
    ``Projective.VerifiedAlgorithm.projectiveCarriedClass,
    ``Projective.VerifiedAlgorithm.projectiveNumerator_congr,
    ``Projective.VerifiedAlgorithm.projectiveCarriedClass_congr,
    ``Projective.VerifiedAlgorithm.finiteProjectiveCarried_source_congr,
    ``Projective.VerifiedAlgorithm.projectiveFactorial_mem,
    ``Projective.VerifiedAlgorithm.projectiveSourceError_carried,
    ``Projective.VerifiedAlgorithm.finiteProjectiveCarried_congr,
    ``Projective.VerifiedAlgorithm.finiteProjectiveCarried_lift_independent,
    ``Projective.VerifiedAlgorithm.scheduleMonomialLower_truncate,
    ``Projective.VerifiedAlgorithm.projectiveLower_truncate,
    ``Projective.VerifiedAlgorithm.scheduleMonomialLower_exact,
    ``Projective.VerifiedAlgorithm.projectiveLower_exact,
    ``Projective.VerifiedAlgorithm.exactProjectiveReduction,
    ``Projective.VerifiedAlgorithm.truncateProjectiveTerminal,
    ``Projective.VerifiedAlgorithm.exactProjectiveReduction_truncate,
    ``Projective.VerifiedAlgorithm.projectiveSchedule_terminal_pole,
    ``Projective.VerifiedAlgorithm.exactProjectiveReduction_pole,
    ``Projective.VerifiedAlgorithm.projectiveSchedule_factorial,
    ``Projective.VerifiedAlgorithm.exactProjectiveReduction_factorial,
    ``Projective.VerifiedAlgorithm.projectiveReduction_exact,
    ``Projective.VerifiedAlgorithm.projectiveCarried_blocks_exact,
    ``Projective.VerifiedAlgorithm.projectiveCarried_exact,
    ``Projective.VerifiedAlgorithm.firstSubexponent,
    ``Projective.VerifiedAlgorithm.firstSubexponent_spec,
    ``Projective.VerifiedAlgorithm.scheduleSeedExponent,
    ``Projective.VerifiedAlgorithm.scheduleReductionExponent,
    ``Projective.VerifiedAlgorithm.scheduleRemainingExponent,
    ``Projective.VerifiedAlgorithm.ProjectiveExponentConditions,
    ``Projective.VerifiedAlgorithm.scheduleExponents_spec,
    ``Projective.VerifiedAlgorithm.scheduleSeed,
    ``Projective.VerifiedAlgorithm.scheduleSeed_spec,
    ``Projective.VerifiedAlgorithm.scheduleMonomialOutput,
    ``Projective.VerifiedAlgorithm.scheduleMonomialLower,
    ``Projective.VerifiedAlgorithm.projectiveLower,
    ``Projective.VerifiedAlgorithm.ProjectiveTransition,
    ``Projective.VerifiedAlgorithm.projectiveScheduleWith,
    ``Projective.VerifiedAlgorithm.projectiveScheduleTerminal,
    ``Projective.VerifiedAlgorithm.IsProjectiveSchedule,
    ``Projective.VerifiedAlgorithm.projectiveScheduleWith_chain,
    ``Projective.VerifiedAlgorithm.projectiveScheduleWith_length,
    ``Projective.VerifiedAlgorithm.IsProjectiveSchedule_terminal,
    ``Projective.VerifiedAlgorithm.ProjectiveTransitionAdmissible,
    ``Projective.VerifiedAlgorithm.IsProjectiveSchedule_admissible,
    ``Projective.VerifiedAlgorithm.ProjectiveScheduleSpec,
    ``Projective.VerifiedAlgorithm.scheduleMonomialOutput_truncate,
    ``Projective.VerifiedAlgorithm.scheduleMonomialLower_spec,
    ``Projective.VerifiedAlgorithm.scheduleCoordinates,
    ``Projective.VerifiedAlgorithm.scheduleCoordinates_nonempty,
    ``Projective.VerifiedAlgorithm.scheduleCoordinates_card,
    ``Projective.VerifiedAlgorithm.scheduleCoordinates_smooth,
    ``Projective.VerifiedAlgorithm.projectiveScheduleEquation,
    ``Projective.VerifiedAlgorithm.projectiveScheduleEquation_residue,
    ``Projective.VerifiedAlgorithm.projectiveScheduleEquation_homogeneous,
    ``Projective.VerifiedAlgorithm.ProjectiveTransition.pole,
    ``Projective.VerifiedAlgorithm.ProjectiveTransition.source,
    ``Projective.VerifiedAlgorithm.ProjectiveTransition.target,
    ``Projective.VerifiedAlgorithm.IsProjectiveSchedule.stop,
    ``Projective.VerifiedAlgorithm.IsProjectiveSchedule.step,
    ``Projective.VerifiedAlgorithm.ProjectiveScheduleSpec.connected,
    ``Projective.VerifiedAlgorithm.ProjectiveScheduleSpec.length_eq,
    ``Projective.VerifiedAlgorithm.ProjectiveScheduleSpec.admissible,
    ``Projective.VerifiedAlgorithm.ProjectiveScheduleSpec.terminal_pole,
    ``Projective.VerifiedAlgorithm.ProjectiveScheduleSpec.monomial_factorization,
    ``Projective.VerifiedAlgorithm.projectiveSchedule,
    ``Projective.VerifiedAlgorithm.projectiveSchedule_spec,
    ``Projective.VerifiedAlgorithm.projectiveSchedule_total,
    ``Projective.VerifiedAlgorithm.controlledSeedMap,
    ``Projective.VerifiedAlgorithm.controlledCoefficientMap,
    ``Projective.VerifiedAlgorithm.controlledCoefficientMatrix,
    ``Projective.VerifiedAlgorithm.controlledCoefficientMatrix_apply,
    ``Projective.VerifiedAlgorithm.controlledSeedMap_map,
    ``Projective.VerifiedAlgorithm.controlledCoefficientMap_map,
    ``Projective.VerifiedAlgorithm.controlledCoefficientMatrix_map,
    ``Projective.VerifiedAlgorithm.exactProjectiveReductionMap,
    ``Projective.VerifiedAlgorithm.finiteProjectiveReductionMap,
    ``Projective.VerifiedAlgorithm.finiteProjectiveReductionMap_truncate,
    ``Projective.VerifiedAlgorithm.controlledSeed_residue_mem,
    ``Projective.VerifiedAlgorithm.exactProjectiveReductionMap_apply,
    ``Projective.VerifiedAlgorithm.finiteProjectiveReductionMap_apply,
    ``Projective.VerifiedAlgorithm.finiteProjectiveReductionMap_spec,

    ``Projective.VerifiedAlgorithm.generatorBlockIndex,
    ``Projective.VerifiedAlgorithm.homogeneousRelationMatrix,
    ``Projective.VerifiedAlgorithm.homogeneousRelationMatrix_apply,
    ``Projective.VerifiedAlgorithm.homogeneousRelationMatrix_map,
    ``Projective.VerifiedAlgorithm.PolynomialSplittingMaps,
    ``Projective.VerifiedAlgorithm.polynomialSplittingMaps,
    ``Projective.VerifiedAlgorithm.polynomialSplittingMaps_remainder_apply,
    ``Projective.VerifiedAlgorithm.polynomialSplittingMaps_coefficient_apply,
    ``Projective.VerifiedAlgorithm.computedProjectiveSplittings,
    ``Projective.VerifiedAlgorithm.computedProjectiveSplittings_spec,
    ``Projective.VerifiedAlgorithm.computedFiniteProjectiveSplittings,
    ``Projective.VerifiedAlgorithm.computedFiniteProjectiveSplittings_spec,
    ``Projective.VerifiedAlgorithm.mapHomogeneous,
    ``Projective.VerifiedAlgorithm.homogeneousSynthesis_map,
    ``Projective.VerifiedAlgorithm.polynomialSplittingMaps_map,
    ``Projective.VerifiedAlgorithm.computedProjectiveSplittings_eq_truncate,
    ``Projective.VerifiedAlgorithm.homogeneousRelationMatrix_range,
    ``Projective.VerifiedAlgorithm.homogeneousRelationMatrix_surjective,
    ``Projective.VerifiedAlgorithm.homogeneousRelationMatrix_rank,
    ``Projective.VerifiedAlgorithm.computedProjectiveComplement_empty,
    ``Projective.VerifiedAlgorithm.computedProjectiveSplittings_remainder_eq_zero,
    ``Projective.VerifiedAlgorithm.computedProjectiveSplittings_zero_above,
    ``Projective.VerifiedAlgorithm.computedProjectiveSplittings_equal_degree_zero_above,
    ``Projective.VerifiedAlgorithm.computedProjectiveSplittings_truncate,
    ``Projective.VerifiedAlgorithm.computedHomogeneousSplitting,
    ``Projective.VerifiedAlgorithm.computedRemainderSplitting,
    ``Projective.VerifiedAlgorithm.computedDerivativeSplittings,
    ``Projective.VerifiedAlgorithm.controlledGeneratorDegree,
    ``Projective.VerifiedAlgorithm.controlledGeneratorDegree_homogeneous,
    ``Projective.VerifiedAlgorithm.computedControlledSplitting,
    ``Projective.VerifiedAlgorithm.computedRecursiveSplittings,
    ``Projective.VerifiedAlgorithm.computedRecursiveSplittings_spec,

    ``Projective.VerifiedAlgorithm.generatorColumnIndex,
    ``Projective.VerifiedAlgorithm.griffithsRelationMatrix,
    ``Projective.VerifiedAlgorithm.griffithsRelationMatrix_apply,
    ``Projective.VerifiedAlgorithm.griffithsRelationMatrix_range,
    ``Projective.VerifiedAlgorithm.griffithsRelationMatrix_rank,
    ``Projective.VerifiedAlgorithm.GriffithsRows,
    ``Projective.VerifiedAlgorithm.griffithsRows_card,
    ``Projective.VerifiedAlgorithm.computedGriffithsMonomial,
    ``Projective.VerifiedAlgorithm.complementColumns_synthesis,
    ``Projective.VerifiedAlgorithm.computedGriffithsRemainderCoordinates,
    ``Projective.VerifiedAlgorithm.computedGriffithsDecomposition,
    ``Projective.VerifiedAlgorithm.ComputedGriffithsIndex,
    ``Projective.VerifiedAlgorithm.instFintypeComputedGriffithsIndex,
    ``Projective.VerifiedAlgorithm.instLinearOrderComputedGriffithsIndex,
    ``Projective.VerifiedAlgorithm.computedGriffithsPole,
    ``Projective.VerifiedAlgorithm.computedGriffithsPole_bounds,
    ``Projective.VerifiedAlgorithm.computedGriffithsIndex_card,
    ``Projective.VerifiedAlgorithm.computedGriffithsFamily,
    ``Projective.VerifiedAlgorithm.computedGriffithsFamily_span,
    ``Projective.VerifiedAlgorithm.computedGriffithsQuotient_span,
    ``Projective.VerifiedAlgorithm.computedGriffithsQuotientBasis,
    ``Projective.VerifiedAlgorithm.computedGriffithsQuotient_coordinates,
    ``Projective.VerifiedAlgorithm.computedGriffithsFamily_linearIndependent,
    ``Projective.VerifiedAlgorithm.computedGriffithsBasis,
    ``Projective.VerifiedAlgorithm.computedGriffithsBasis_apply,
    ``Projective.VerifiedAlgorithm.computedGriffithsFamily_fieldSpan,
    ``Projective.VerifiedAlgorithm.computedGriffithsCohomologyBasis,
    ``Projective.VerifiedAlgorithm.computedGriffithsCohomologyBasis_apply,
    ``Projective.VerifiedAlgorithm.computedGriffithsMonomials,
    ``Projective.VerifiedAlgorithm.mem_computedGriffithsMonomials,
    ``Projective.VerifiedAlgorithm.computedGriffithsCoordinates,
    ``Projective.VerifiedAlgorithm.computedGriffithsBasis_spec,
    ``Projective.VerifiedAlgorithm.computedGriffithsBasis_empty,

    ``Projective.VerifiedAlgorithm.residueElimination,
    ``Projective.VerifiedAlgorithm.ComplementRows,
    ``Projective.VerifiedAlgorithm.integralCompletion,
    ``Projective.VerifiedAlgorithm.integralCompletion_residue,
    ``Projective.VerifiedAlgorithm.integralCompletion_det_residue_ne_zero,
    ``Projective.VerifiedAlgorithm.integralDeterminantUnit,
    ``Projective.VerifiedAlgorithm.integralCompletionInverse,
    ``Projective.VerifiedAlgorithm.integralCompletion_inverse,
    ``Projective.VerifiedAlgorithm.complementColumns,
    ``Projective.VerifiedAlgorithm.selectedColumnInclusion,
    ``Projective.VerifiedAlgorithm.computedRelationCoefficients,
    ``Projective.VerifiedAlgorithm.computedQuotientCoordinates,
    ``Projective.VerifiedAlgorithm.computedDecomposition,
    ``Projective.VerifiedAlgorithm.computedCoordinates_columns,
    ``Projective.VerifiedAlgorithm.computedIntegralComplement,
    ``Projective.VerifiedAlgorithm.RelationQuotient,
    ``Projective.VerifiedAlgorithm.complementQuotientMap,
    ``Projective.VerifiedAlgorithm.computedDecomposition_apply,
    ``Projective.VerifiedAlgorithm.complementQuotientMap_coordinates,
    ``Projective.VerifiedAlgorithm.complementQuotientMap_surjective,
    ``Projective.VerifiedAlgorithm.complementRows_card,
    ``Projective.VerifiedAlgorithm.complementQuotientMap_bijective,
    ``Projective.VerifiedAlgorithm.computedCoordinates_relations,
    ``Projective.VerifiedAlgorithm.computedComplementEquiv,
    ``Projective.VerifiedAlgorithm.computedQuotientEquiv,
    ``Projective.VerifiedAlgorithm.computedComplementQuotientEquiv,
    ``Projective.VerifiedAlgorithm.computedComplementQuotientEquiv_apply,
    ``Projective.VerifiedAlgorithm.computedIntegralComplement_spec,
    ``Projective.VerifiedAlgorithm.computedFiniteInverse,
    ``Projective.VerifiedAlgorithm.computedFiniteInverse_eq_truncate,
    ``Projective.VerifiedAlgorithm.computedSplitting,
    ``Projective.VerifiedAlgorithm.computedSplitting_eq_truncate,
    ``Projective.VerifiedAlgorithm.computedSplitting_truncate,
    ``Projective.VerifiedAlgorithm.computedSplitting_transition,

    ``Projective.VerifiedAlgorithm.firstPivot,
    ``Projective.VerifiedAlgorithm.firstPivot_spec,
    ``Projective.VerifiedAlgorithm.firstPivot_none,
    ``Projective.VerifiedAlgorithm.pivotOperation,
    ``Projective.VerifiedAlgorithm.pivotOperation_mul,
    ``Projective.VerifiedAlgorithm.pivotOperation_column,
    ``Projective.VerifiedAlgorithm.eliminationStep,
    ``Projective.VerifiedAlgorithm.eliminationPrefix,
    ``Projective.VerifiedAlgorithm.eliminationPrefix_invariant,
    ``Projective.VerifiedAlgorithm.EliminationData.pivotIndex,
    ``Projective.VerifiedAlgorithm.EliminationData.pivotIndex_spec,
    ``Projective.VerifiedAlgorithm.EliminationData.completion,
    ``Projective.VerifiedAlgorithm.EliminationData.minor,
    ``Projective.VerifiedAlgorithm.EliminationData.transform_completion,
    ``Projective.VerifiedAlgorithm.EliminationData.completion_transform,
    ``Projective.VerifiedAlgorithm.EliminationData.minor_leftInverse,
    ``Projective.VerifiedAlgorithm.EliminationData.minor_det_ne_zero,
    ``Projective.VerifiedAlgorithm.EliminationData.rank_eq,
    ``Projective.VerifiedAlgorithm.eliminationPrefix_zero,
    ``Projective.VerifiedAlgorithm.orderedElimination_zero,
    ``Projective.VerifiedAlgorithm.orderedElimination_empty_columns,
    ``Projective.VerifiedAlgorithm.orderedElimination_empty_rows,
    ``Projective.VerifiedAlgorithm.coefficientResidue,
    ``Projective.VerifiedAlgorithm.coefficientResidue_apply,
    ``Projective.VerifiedAlgorithm.finiteUnitMinorInverse,
    ``Projective.VerifiedAlgorithm.finiteUnitMinorInverse_of_isUnit,
    ``Projective.VerifiedAlgorithm.finiteUnitMinorInverse_zero_precision,

    ``Projective.VerifiedAlgorithm.orderedElimination,
    ``Projective.VerifiedAlgorithm.orderedElimination_spec,
    ``Projective.VerifiedAlgorithm.finiteUnitMinorInverse_spec,
    ``Projective.VerifiedAlgorithm.homogeneousCoefficientCoordinates_symm_repr,
    ``Projective.VerifiedAlgorithm.homogeneousCoordinates_symm_repr,
    ``Projective.VerifiedAlgorithm.polynomialCoefficientMatrix,
    ``Projective.VerifiedAlgorithm.polynomialCoefficientMatrix_spec,
    ``Projective.VerifiedAlgorithm.homogeneousMultiplicationMatrix,
    ``Projective.VerifiedAlgorithm.homogeneousMultiplicationMatrix_spec,
    ``Projective.VerifiedAlgorithm.homogeneousScalarMatrix,
    ``Projective.VerifiedAlgorithm.homogeneousScalarMatrix_spec,
    ``Projective.VerifiedAlgorithm.homogeneousPartialMatrix,
    ``Projective.VerifiedAlgorithm.homogeneousPartialMatrix_spec,
    ``Projective.VerifiedAlgorithm.homogeneousLogPartialMatrix,
    ``Projective.VerifiedAlgorithm.homogeneousLogPartialMatrix_spec,
    ``Projective.VerifiedAlgorithm.homogeneousGeneratorMatrix,
    ``Projective.VerifiedAlgorithm.homogeneousGeneratorMatrix_spec,
    ``Projective.VerifiedAlgorithm.projectiveGeneratorMatrix,
    ``Projective.VerifiedAlgorithm.projectiveGeneratorMatrix_spec,
    ``Projective.VerifiedAlgorithm.projectiveLogGeneratorMatrix,
    ``Projective.VerifiedAlgorithm.logGenerator_homogeneous,
    ``Projective.VerifiedAlgorithm.projectiveLogGeneratorMatrix_spec,
    ``Projective.VerifiedAlgorithm.homogeneousScalarMatrix_map,
    ``Projective.VerifiedAlgorithm.homogeneousPartialMatrix_map,
    ``Projective.VerifiedAlgorithm.homogeneousLogPartialMatrix_map,
    ``Projective.VerifiedAlgorithm.homogeneousMultiplicationMatrix_map,
    ``Projective.VerifiedAlgorithm.homogeneousGeneratorMatrix_map,
    ``Projective.VerifiedAlgorithm.projectiveGeneratorMatrix_truncate,
    ``Projective.VerifiedAlgorithm.projectiveLogGeneratorMatrix_map,
    ``Projective.VerifiedAlgorithm.projectiveGeneratorMatrix_witt_truncate,
    ``Projective.VerifiedAlgorithm.projectiveGeneratorMatrix_transition,
    ``Projective.VerifiedAlgorithm.homogeneousMonomials,
    ``Projective.VerifiedAlgorithm.homogeneousMonomials_nodup,
    ``Projective.VerifiedAlgorithm.homogeneousMonomials_ordered,
    ``Projective.VerifiedAlgorithm.homogeneousMonomials_complete,
    ``Projective.VerifiedAlgorithm.homogeneousMonomials_eq_nil_of_neg,
    ``Projective.VerifiedAlgorithm.homogeneousMonomialIndex,
    ``Projective.VerifiedAlgorithm.homogeneousMonomialIndex_apply,
    ``Projective.VerifiedAlgorithm.homogeneousSynthesis,
    ``Projective.VerifiedAlgorithm.homogeneousSynthesis_coeff,
    ``Projective.VerifiedAlgorithm.homogeneousCoefficientCoordinates,
    ``Projective.VerifiedAlgorithm.homogeneousCoordinates,
    ``Projective.VerifiedAlgorithm.homogeneousCoordinates_coeff,
    ``Projective.VerifiedAlgorithm.homogeneousCoordinates_symm_apply,
    ``Projective.VerifiedAlgorithm.ProjectiveInput,
    ``Projective.VerifiedAlgorithm.projectiveLift,
    ``Projective.VerifiedAlgorithm.projectiveLift_residue,
    ``Projective.VerifiedAlgorithm.projectiveLift_support,
    ``Projective.VerifiedAlgorithm.projectiveLift_homogeneous,
    ``Projective.VerifiedAlgorithm.projectiveLift_smooth,
    ``Projective.VerifiedAlgorithm.projectiveLift_baseChange_smooth,
    ``Projective.VerifiedAlgorithm.multiplyPrimePower,
    ``Projective.VerifiedAlgorithm.multiplyPrimePower_truncate,
    ``Projective.VerifiedAlgorithm.multiplyPrimePower_injective,
    ``Projective.VerifiedAlgorithm.dividePrimePower,
    ``Projective.VerifiedAlgorithm.dividePrimePower_mul,
    ``Projective.VerifiedAlgorithm.dividePrimePower_spec,
    ``Projective.VerifiedAlgorithm.dividePrimePower_independent,
    ``Projective.VerifiedAlgorithm.representative,
    ``Projective.VerifiedAlgorithm.representative_spec,
    ``Projective.VerifiedAlgorithm.representative_coeff,
    ``Projective.VerifiedAlgorithm.representative_add,
    ``Projective.VerifiedAlgorithm.representative_mul,
    ``Projective.VerifiedAlgorithm.finiteFrobenius,
    ``Projective.VerifiedAlgorithm.finiteFrobenius_coeff,
    ``Projective.VerifiedAlgorithm.finiteFrobenius_symm_coeff,
    ``Projective.VerifiedAlgorithm.finiteFrobenius_truncate,
    ``Projective.VerifiedAlgorithm.finiteFrobenius_transition,
    ``Projective.VerifiedAlgorithm.finiteFrobenius_symm_truncate,
    ``Projective.VerifiedAlgorithm.finiteFrobenius_symm_transition,
    ``Projective.VerifiedAlgorithm.unitInverse,
    ``Projective.VerifiedAlgorithm.unitInverse_spec,
    ``Projective.VerifiedAlgorithm.unitInverse_eq_some_iff,
    ``Projective.VerifiedAlgorithm.unitInverse_eq_none_iff,
    ``Projective.VerifiedAlgorithm.isUnit_of_coeff_zero_ne_zero,
    ``Projective.VerifiedAlgorithm.unitInverse_of_coeff_zero_ne_zero,
    ``Projective.VerifiedAlgorithm.unitInverse_zero_precision,
    ``Projective.VerifiedAlgorithm.A,
    ``Projective.VerifiedAlgorithm.aEnumeration,
    ``Projective.VerifiedAlgorithm.aEnumeration_coeff,
    ``Projective.VerifiedAlgorithm.orderedElements,
    ``Projective.VerifiedAlgorithm.orderedElements_nodup,
    ``Projective.VerifiedAlgorithm.mem_orderedElements,
    ``Projective.VerifiedAlgorithm.truncate_eq_iff_dvd,
    ``Projective.VerifiedAlgorithm.ker_truncate,
    ``Projective.VerifiedAlgorithm.zero_precision,
    ``Projective.VerifiedAlgorithm.quotientEquiv,
    ``Projective.VerifiedAlgorithm.quotientEquiv_mk,
    ``Projective.VerifiedAlgorithm.quotientEquiv_symm_apply,
    ``Projective.VerifiedAlgorithm.quotientTransition,
    ``Projective.VerifiedAlgorithm.quotientTransition_mk,
    ``Projective.VerifiedAlgorithm.quotientEquiv_transition,
    ``Projective.VerifiedAlgorithm.CoefficientInput,
    ``Projective.VerifiedAlgorithm.CoefficientInput.card,
    ``Projective.VerifiedAlgorithm.coefficientLift,
    ``Projective.VerifiedAlgorithm.coefficientLift_residue,
    ``Projective.ToricChart.SmoothFan.toric_atlas_smooth_proper,
    ``Projective.CommonResidue.intrinsic_mixed_denominator_reduction,
    ``Projective.CommonResidue.intrinsic_terminal_regularity,
    ``Projective.CommonResidue.Intrinsic.log_mixed_reduction,
    ``Projective.CommonResidue.Intrinsic.resK_intrinsic_tmul,
    ``Projective.FrobeniusPrecision.centeredRepresentative_eq_of_congr_of_abs_le,
    ``Projective.ToricChart.SmoothFan.equationCharacter_cocycle,
    ``Projective.ToricChart.SmoothFan.support_common_ray,
    ``Projective.CommonResidue.exists_surjective_residue_with_regular_kernel,
    ``Matrix.mulVec_congr_mod_pow,
    ``Projective.pole_exponent_attained,
    ``Submodule.pow_smul_mem_of_lattice_comparison,
    ``AlgebraicGeometry.Scheme.exists_finite_affine_cover_of_locally_good,
    ``Projective.CommonResidue.exists_logDifferential_sq_zero,
    ``Projective.CommonResidue.exists_closed_lift_of_ambient_descent,
    ``Projective.Hypersurface.wittStandardCechGlobalClosedIntegralLift,
    ``Projective.Hypersurface.exists_basis_ambientStandardCech_homology,
    ``Projective.Hypersurface.exists_basis_ambientStandardCechTotal_homology,
    ``Projective.Hypersurface.logarithmicRatioWedge_closed_generates_and_primitive,
    ``CochainComplex.subsingleton_homology_of_iso,
    ``Projective.ToricChart.SmoothFan.exists_scheme_affine_cover_with_overlap_isomorphisms,
    ``Projective.ToricChart.SmoothFan.schemeGlueData,
    ``Projective.ToricChart.SmoothFan.exists_cone_containing_face,
    ``Projective.ToricChart.SmoothFan.schemeBase,
    ``Projective.ToricChart.SmoothFan.chart_schemeBase,
    ``Projective.ToricChart.SmoothFan.schemeOverlapIso,
    ``Projective.ToricChart.SmoothFan.schemeOverlapIso_fst,
    ``Projective.ToricChart.SmoothFan.schemeOverlapIso_snd,
    ``Projective.ToricChart.SmoothFan.smooth_schemeBase,
    ``Projective.ToricChart.SmoothFan.compactSpace_glued,
    ``Projective.ToricChart.SmoothFan.quasiCompact_schemeBase,
    ``Projective.ToricChart.SmoothFan.quasiSeparatedSpace_glued,
    ``Projective.ToricChart.SmoothFan.quasiSeparated_schemeBase,
    ``Projective.CommonResidue.terminalRegularity_of_equiv,
    ``AlgebraicGeometry.Scheme.exists_finite_affine_cover_of_locally_good,
    ``Projective.CommonResidue.exists_logDifferential_sq_zero,
    ``Projective.Toric.effective_global_primitive,
    ``Projective.Toric.toric_boundedRepresentative_of_smoothFan,
    ``Projective.Toric.toric_coordinates_of_smoothFan,
    ``Projective.Toric.toric_boundedRepresentative,
    ``Projective.Toric.toric_coordinates,
    ``Projective.ToricChart.SmoothFan.effectiveCover_isAdapted,
    ``Projective.ToricChart.SmoothFan.effectiveLogChartModel,
    ``Projective.ToricChart.SmoothFan.effectiveToGeneric_differential,
    ``Projective.ToricChart.SmoothFan.effective_ambient_cohomology,
    ``Projective.ToricChart.SmoothFan.effective_generic_ambient_cohomology,
    ``Projective.ToricChart.SmoothFan.effective_closed_integral_lift,
    ``Projective.ToricChart.SmoothFan.effective_ambient_coefficient_integral,
    ``Projective.ToricChart.SmoothFan.effective_integral_log_representative,

    ``Projective.ToricChart.SmoothFan.effectiveData,
    ``Projective.ToricChart.SmoothFan.effectiveInt,
    ``Projective.ToricChart.SmoothFan.effectiveRes,
    ``Projective.ToricChart.SmoothFan.effectiveD,
    ``Projective.ToricChart.SmoothFan.effectivePole,
    ``Projective.ToricChart.SmoothFan.effectiveLog,
    ``Projective.ToricChart.SmoothFan.effectiveFrame,
    ``Projective.ToricChart.SmoothFan.effectiveDivide,
    ``Projective.ToricChart.SmoothFan.effectivePoleEquiv,
    ``Projective.ToricChart.SmoothFan.effectivePoleEquiv_divide,
    ``Projective.ToricChart.SmoothFan.effectiveRes_comp,
    ``Projective.ToricChart.SmoothFan.effectiveD_res,
    ``Projective.ToricChart.SmoothFan.effectiveD_sq,
    ``Projective.ToricChart.SmoothFan.effectiveD_pole,
    ``Projective.ToricChart.SmoothFan.effectiveLog_le_bounded,
    ``Projective.ToricChart.SmoothFan.effective_form_rows_exact,
    ``Projective.ToricChart.SmoothFan.effective_form_global_sections,

    ``Projective.ToricChart.SmoothFan.vertex_mem_extremePoints,
    ``Projective.ToricChart.FanConstruction.smoothFan_exists,
    ``Projective.ToricChart.FanConstruction.smoothFan_fullDimensional,
    ``Projective.ToricChart.FanConstruction.newton_minimum_on_real_cone,
    ``Projective.ToricChart.FanConstruction.coherent_refinement,
    ``Projective.ToricChart.FanConstruction.finite_sign_refinement,
    ``Projective.ToricChart.FanConstruction.common_minimizer,
    ``Projective.ToricChart.FanConstruction.maximal_pair_exists,
    ``Projective.ToricChart.FanConstruction.star_cost_decreases,
    ``Projective.ToricChart.FanConstruction.improving_refinement,

    ``Projective.ToricChart.FanConstruction.sum_ray_not_old,
    ``Projective.ToricChart.FanConstruction.star_intersections,
    ``Projective.ToricChart.FanConstruction.star_cover,
    ``Projective.ToricChart.FanConstruction.star_refinement,
    ``Projective.ToricChart.FanConstruction.addRay_coordinates,
    ``Projective.ToricChart.FanConstruction.local_star_cover,
    ``Projective.ToricChart.FanConstruction.orthants_exist,
    ``Projective.ToricChart.FanConstruction.refines_trans,
    ``Projective.ToricChart.FanConstruction.adapted_of_refines,
    ``Projective.ToricChart.SmoothFan.RationalFunctions,
    ``Projective.ToricChart.SmoothFan.EffectivePiece,
    ``Projective.ToricChart.SmoothFan.effectivePieceFintype,
    ``Projective.ToricChart.SmoothFan.effectivePiece_nonempty,
    ``Projective.ToricChart.SmoothFan.comparisonConeNonempty,
    ``Projective.ToricChart.SmoothFan.comparisonEffectivePieceNonempty,
    ``Projective.ToricChart.SmoothFan.effective_pieces_cover,
    ``Projective.ToricChart.SmoothFan.effectiveInter,
    ``Projective.ToricChart.SmoothFan.pieceElement_ne_zero,
    ``Projective.ToricChart.SmoothFan.effectiveInterElement_ne_zero,
    ``Projective.ToricChart.SmoothFan.isUnit_chartToFraction,
    ``Projective.ToricChart.SmoothFan.chartToFraction,
    ``Projective.ToricChart.SmoothFan.chartToFraction_injective,
    ``Projective.ToricChart.SmoothFan.fractionSections,
    ``Projective.ToricChart.SmoothFan.effectiveNumeratorSections,
    ``Projective.ToricChart.SmoothFan.mixedElement,
    ``Projective.ToricChart.SmoothFan.mixedElement_ne_zero,
    ``Projective.ToricChart.SmoothFan.mixedNumeratorSections,
    ``Projective.ToricChart.SmoothFan.maximalFractionSections,
    ``Projective.ToricChart.SmoothFan.exists_effectiveMixedCover,
    ``Projective.ToricChart.SmoothFan.effectiveNumeratorSections_exact,
    ``Projective.ToricChart.SmoothFan.effective_global_sections,
    ``Projective.ToricChart.SmoothFan.dualCharacter,
    ``Projective.ToricChart.SmoothFan.chartToLaurent,
    ``Projective.ToricChart.SmoothFan.chartToLaurent_injective,
    ``Projective.ToricChart.SmoothFan.chartToLaurent_equation,
    ``Projective.ToricChart.SmoothFan.maximalInterElement,
    ``Projective.ToricChart.SmoothFan.isUnit_chartToLaurent_inter,
    ``Projective.ToricChart.SmoothFan.maximalInterToLaurent,
    ``Projective.ToricChart.SmoothFan.maximalInterToLaurent_injective,
    ``Projective.ToricChart.SmoothFan.twistedInterMap,
    ``Projective.ToricChart.SmoothFan.mem_twistedInter_range_iff,
    ``Projective.ToricChart.SmoothFan.exists_maximalRestriction,
    ``Projective.ToricChart.SmoothFan.local_pole_generator,
    ``Projective.ToricChart.SmoothFan.maximalNumeratorSections,
    ``Projective.ToricChart.SmoothFan.maximalNumeratorSections_restricts,
    ``Projective.ToricChart.SmoothFan.maximalNumeratorSections_exact,
    ``Projective.ToricChart.SmoothFan.global_numerator_sections_iff,
    ``Projective.ToricChart.chartBoundary,
    ``Projective.ToricChart.coordinateLog,
    ``Projective.ToricChart.characterLog,
    ``Projective.ToricChart.characterBasis,
    ``Projective.ToricChart.characterBasis_apply,
    ``Projective.ToricChart.characterFormsEquiv,
    ``Projective.ToricChart.character_exterior_closed,
    ``Projective.ToricChart.characterFormsEquiv_pullback,
    ``Projective.ToricChart.formallySmooth_quotient_of_isUnit,
    ``Projective.ToricChart.SmoothFan.isUnit_aeval_pieceElement_iff,
    ``Projective.ToricChart.SmoothFan.formallySmooth_inter,
    ``Projective.ToricChart.SmoothFan.isUnit_restriction,
    ``Projective.ToricChart.SmoothFan.restriction_map_t,
    ``Projective.ToricChart.SmoothFan.restriction_map_y,
    ``Projective.ToricChart.SmoothFan.restriction_comp,
    ``Projective.ToricChart.SmoothFan.isUnit_t_of_missesDivisor,
    ``Projective.ToricChart.SmoothFan.span_pieces_eq_top,
    ``Projective.ToricChart.SmoothFan.toricAdaptedCover,
    ``Projective.ToricChart.SmoothFan.toricAdaptedCover_isAdapted,
    ``Projective.ToricChart.SmoothFan.toricLogChartModel,
    ``Projective.ToricChart.SmoothFan.toric_commonResidue,
    ``Projective.CommonResidue.LogChartData.quotientD_logGenerator,
    ``Projective.CommonResidue.LogChartData.dDiv_logFormMap,
    ``Projective.CommonResidue.LogChartData.divForms_flat,
    ``Projective.CommonResidue.LogChartData.divToK_injective,
    ``Projective.CommonResidue.LogChartData.isSMulRegular_divisor_boundary,
    ``Projective.CommonResidue.LogChartData.isSMulRegular_boundary,
    ``Projective.CommonResidue.LogChartData.subsingleton_H_of_isUnit,
    ``Projective.CommonResidue.LogChartData.dK_dK,
    ``Projective.CommonResidue.LogChartData.dK_mem_LK,
    ``Projective.CommonResidue.LogChartData.resK_dK,
    ``Projective.CommonResidue.LogChartData.resK_dK_zero,
    ``Projective.CommonResidue.LogChartData.mem_LK_of_isUnit,
    ``Projective.CommonResidue.smul_boundarySymbol,
    ``Projective.CommonResidue.LogChartHom.isUnit_map_t,
    ``Projective.CommonResidue.LogChartHom.map_yA,
    ``Projective.CommonResidue.LogChartHom.map_t_mem,
    ``Projective.CommonResidue.LogChartHom.map_yC,
    ``Projective.CommonResidue.LogChartHom.intMap_reg,
    ``Projective.CommonResidue.LogChartHom.intMap_mem_pole,
    ``Projective.CommonResidue.LogChartHom.divMap_logFormMap,
    ``Projective.CommonResidue.LogChartHom.dDivK_divKMap,
    ``Projective.CommonResidue.LogChartHom.divMap_comp,
    ``Projective.CommonResidue.LogChartHom.divKMap_comp,
    ``Projective.CommonResidue.LogChartHom.genMap_comp,
    ``Projective.CommonResidue.LogChartHom.dK_genMap,
    ``Projective.CommonResidue.LogChartHom.genMap_mem_LK,
    ``Projective.CommonResidue.LogChartHom.resK_genMap,
    ``Projective.ToricChart.SmoothFan.dotProduct_vertex_sub_common,
    ``Projective.ToricChart.laurentMonomial_add,
    ``Projective.ToricChart.isUnit_laurentMonomial,
    ``Projective.ToricChart.map_laurentMonomial,
    ``Projective.ToricChart.SmoothFan.transitionPoint_self,
    ``Projective.ToricChart.SmoothFan.isUnit_transitionPoint,
    ``Projective.ToricChart.SmoothFan.transitionPoint_common,
    ``Projective.ToricChart.SmoothFan.transitionPoint_trans,
    ``Projective.ToricChart.SmoothFan.map_transitionPoint,
    ``Projective.ToricChart.SmoothFan.isUnit_equationCharacter,
    ``Projective.ToricChart.SmoothFan.aeval_transitionPoint_equation,
    ``Projective.ToricChart.SmoothFan.isUnit_transition_overlapElement,
    ``Projective.ToricChart.SmoothFan.overlapHom_comp_overlapHom,
    ``Projective.ToricChart.SmoothFan.overlapHom_equation,
    ``Projective.ToricChart.FaceNondegenerateOver.of_isAlgClosed,
    ``Projective.ToricChart.faceNondegenerate_of_residueFields,
    ``Projective.ToricChart.faceNondegenerate_of_geometricFibers,
    ``Projective.ToricChart.SmoothFan.overlapEquiv,
    ``Projective.ToricChart.laurentMonomial_comp,
    ``Projective.ToricChart.constantCoeff_chartPolynomial,
    ``Projective.ToricChart.aeval_chartPolynomial_units,
    ``Projective.ToricChart.chartTransverse_of_faceNondegenerate,
    ``Projective.ToricChart.span_coverElement_eq_top,
    ``Projective.ToricChart.formallySmooth_quotient_of_isUnit_pderiv,
    ``Projective.ToricChart.toricLogChartData,
    ``Projective.ToricChart.coverLogChartData,
    ``Projective.ToricVanishing.complete_of_lattice,
    ``Projective.ToricVanishing.forall_exists_le_iff_mem_convexHull,
    ``Projective.ToricVanishing.mem_allowed_iff_of_minimizer,
    ``Projective.ToricVanishing.mem_allowed_singleton_iff,
    ``Projective.ToricVanishing.convexHull_dilateWeights,
    ``Projective.ToricVanishing.zero_cocycle_newton_support,
    ``Projective.ToricVanishing.newton_support_constant_cocycle,
    ``Projective.ToricVanishing.mem_nerve_iff,
    ``Projective.ToricVanishing.exists_primitive,
    ``Projective.ToricVanishing.zero_cocycle,
    ``Projective.ToricVanishing.constant_cocycle,
    ``Projective.FiniteOrderedCech.CoverComparison.global_sections_eq,
    ``Projective.FiniteOrderedCech.CoverComparison.positiveExact_iff,
    ``Projective.FiniteOrderedCech.CoverComparison.exists_primitive_on_second_cover,
    ``Projective.CommonResidue.CechTotal.bounded_elimination,
    ``Projective.CommonResidue.CechTotal.head_boundary_has_compatible_primitive,
    ``Projective.CommonResidue.CechTotal.bounded_global_representative,
    ``Projective.ConvexNerve.isLowerSet_nerve,
    ``Projective.ConvexNerve.acyclic_nerve,
    ``Projective.AugmentedCech.delta_delta,
    ``Projective.AugmentedCech.acyclic_of_insert_mem,
    ``Projective.AugmentedCech.acyclic_union,
    ``Projective.AugmentedCech.exists_primitive_of_acyclic,
    ``Projective.AugmentedCech.exists_primitive_of_acyclic_graded,
    ``Projective.FrobeniusColumn.truncation_of_tail,
    ``Projective.FrobeniusColumn.tail_bound_of_gap,
    ``Projective.FrobeniusColumn.coefficient_bound_of_tail,
    ``Projective.FrobeniusColumn.kept_coefficients_of_tail,
    ``Projective.FrobeniusColumn.coefficient_truncation_of_tail,
    ``Projective.FrobeniusColumn.column_precision_of_tail,
    ``Projective.DifferentialForms.griffithsPhi_monotone,
    ``Projective.DifferentialForms.griffithsPhi_clears,
    ``Projective.DifferentialForms.griffithsPhi_tail_of_gap,
    ``Projective.DifferentialForms.witt_column_precision_of_tail,
    ``Projective.DifferentialForms.dworkSeries_truncation_phi,
    ``Projective.DifferentialForms.dworkSeries_coefficient_truncation_phi,
    ``Projective.DifferentialForms.witt_dwork_column_precision_phi,
    ``Projective.DifferentialForms.witt_frobenius_column_precision_phi,
    ``Projective.DifferentialForms.thesis_frobenius_column_phi,
    ``Projective.DifferentialForms.thesisColumnApproximationPhi,
    ``Projective.DifferentialForms.thesis_frobenius_polynomial_phi,
    ``Projective.DifferentialForms.controlledIdeal_eq_top_of_linear,
    ``Projective.DifferentialForms.witt_controlledSplitting_linear_nonempty,
    ``Projective.DifferentialForms.witt_controlled_reduction_of_pos,
    ``Projective.Koszul.RemainderSplitting.idempotent,
    ``Projective.Koszul.RemainderSplitting.remainder_eq_zero_iff,
    ``Projective.Koszul.RemainderSplitting.quotientEquiv,
    ``Projective.Koszul.RemainderSplitting.quotientEquiv_apply,
    ``Projective.Koszul.liftedQuotientMonomial_basis,
    ``Projective.Koszul.remainderSplitting_nonempty,
    ``Projective.Koszul.witt_stride_quotient_free_finrank,
    ``Projective.Koszul.remainder_eq_zero_above,
    ``Projective.Koszul.bounded_exponents_residue_card,
    ``Projective.Koszul.sum_stride_hilbertPolynomial_coeff,
    ``Projective.Koszul.sum_stride_hilbertFunction,
    ``Projective.Koszul.finrank_stride_quotientPieces,
    ``Projective.Koszul.shifted_top_quotientPiece_subsingleton,
    ``Projective.ToricFixedPoint.atOrigin_sum_coordinate_mul,
    ``Projective.DifferentialForms.torus_dividedNumerator_reduction,
    ``Projective.Hypersurface.wittAllPoleBoundedRepresentative,
    ``Projective.DifferentialForms.wittAllPoleGeometricClearing,
    ``Projective.DifferentialForms.complementGeometricPoleSubmodule_all_poleExponent_clears,
    ``Projective.DifferentialForms.complementNumeratorPoleSubmodule_all_poleExponent_clears,
    ``Projective.DifferentialForms.complementGeometric_leastClearingExponent_le_all_poleExponent,
    ``Projective.DifferentialForms.complementNumerator_leastClearingExponent_le_all_poleExponent,
    ``Projective.DifferentialForms.wittGriffithsCohomologyBasis,
    ``Projective.DifferentialForms.mem_wittGriffithsNumeratorLattice_iff_coordinates,
    ``Projective.ActualMixedDenominatorResidue.exists_mixedForm_reduction_with_residue,
    ``Projective.DifferentialForms.exteriorDerivative_sum_logarithmicSlotPrimitive,
    ``Projective.ToricFixedPoint.atOrigin_eq_of_logarithmic_boundary,
    ``Projective.ToricFixedPoint.ambientCoefficient_integral_of_logarithmic_boundary,
    ``Projective.ToricFixedPoint.atOrigin_chartBaseChange,
    ``Projective.Toric.supportedIn_raisePole,
    ``Projective.Toric.laurentComplementPresentationEquiv,
    ``Projective.Toric.smallPole_boundedRepresentative,
    ``Projective.Toric.smallPole_scaledBoundedRepresentative,
    ``Projective.Toric.smallPole_poleExponent_boundedRepresentative,
    ``Projective.DifferentialForms.toricLine_allPole_identity,
    ``Projective.poleExponent_eq_factorial_iff,
    ``Projective.poleExponent_first_improvement,
    ``Projective.padicValNat_prod_le_poleExponent,
    ``Projective.CommonResidue.logCotangent_projective_of_formallySmooth,
    ``Projective.CommonResidue.LogChartData.divisor_logCotangent_projective,
    ``Projective.CommonResidue.LogChartData.divisor_flat_boundary,
    ``Projective.CommonResidue.LogChartData.divisor_flat,
    ``Projective.CommonResidue.AdaptedCover.commonResidue,
    ``Projective.CommonResidue.standardCover_commonResidue,
    ``Projective.CommonResidue.standardAdaptedCover_isAdapted,
    ``Projective.CommonResidue.standardAdaptedCover_mixedDenominatorReduction,
    ``Projective.CommonResidue.standardAdaptedCover_terminalRegularity,
    ``Projective.CommonResidue.logFormsEmbedding_injective,
    ``Projective.CommonResidue.LogFiniteJet.comparison_bijective,
    ``Projective.CommonResidue.LogFiniteJet.equiv_naturality,
    ``Projective.CommonResidue.LogResidueOne.ker_residue,
    ``Projective.CommonResidue.LogResidueOne.inclusion_injective,
    ``Projective.CommonResidue.log_mixed_reduction,
    ``Projective.CommonResidue.log_terminal_regularity,
    ``Projective.CommonResidue.AdaptedCover.mixedDenominatorReduction_of_missesDivisor,
    ``Projective.CommonResidue.AdaptedCover.mixedDenominatorReduction_of_logChartModels,
    ``Projective.CommonResidue.AdaptedCover.terminalRegularity_of_logChartModels,
    ``Projective.CommonResidue.AdaptedCover.commonResidue_of_logChartModels,
    ``Projective.DifferentialForms.griffithsPhi_eq_leastClearingExponent,
    ``Projective.DifferentialForms.griffithsPhi_le_poleExponent,
    ``Projective.DifferentialForms.griffithsPhi_eq_zero_of_le,
    ``Projective.DifferentialForms.griffithsPhi_le_log,
    ``Projective.DifferentialForms.griffithsPhi_le_log_sum,
    ``Projective.poleExponent_prime_mul,
    ``Projective.poleExponent_prime_mul_le,
    ``Projective.frobeniusGap_succ,
    ``Projective.frobeniusGap_monotone,
    ``Projective.frobeniusGap_ge_of_pow_le,
    ``Projective.FrobeniusColumn.normalizedColumn_divisible,
    ``Projective.FrobeniusColumn.truncation,
    ``Projective.FrobeniusColumn.coefficient_truncation,
    ``Projective.FrobeniusColumn.working_precision_of_reduction,
    ``Projective.FrobeniusColumn.column_precision,
    ``Projective.DifferentialForms.witt_column_precision,
    ``Projective.DworkLift.lift_X,
    ``Projective.DworkLift.lift_C,
    ``Projective.DworkLift.lift_isWeightedHomogeneous,
    ``Projective.DworkLift.exists_lift_sub_pow_eq,
    ``Projective.DworkLift.exists_homogeneous_lift_sub_pow_eq,
    ``Projective.DworkLift.regroup,
    ``Projective.FrobeniusColumn.isPrecomplete_of_basis,
    ``Projective.FrobeniusColumn.exists_expansion,
    ``Projective.FrobeniusColumn.Expansion.unique,
    ``Projective.FrobeniusColumn.expansion_seriesSum,
    ``Projective.DifferentialForms.dworkTermNumerator_mem,
    ``Projective.DifferentialForms.dworkTerm_mem,
    ``Projective.DifferentialForms.lemma110Numerator_mem,
    ``Projective.DifferentialForms.lemma110_regroup,
    ``Projective.DifferentialForms.lemma110_exponent_count_le,
    ``Projective.DifferentialForms.lemma110_pow_support_count_le,
    ``Projective.DifferentialForms.lemma110Numerator_support_count_le,
    ``Projective.DifferentialForms.wittGriffithsNumeratorLattice_isPrecomplete,
    ``Projective.DifferentialForms.expansion_dworkSeries,
    ``Projective.DifferentialForms.dworkSeries_unique,
    ``Projective.DifferentialForms.witt_dwork_column_precision,
    ``Projective.DifferentialForms.witt_frobenius_column_precision,
    ``Projective.FrobeniusPrecision.frobeniusProduct_column_precision,
    ``Projective.FrobeniusPrecision.charpolyRev_coeff_congr_weighted,
    ``Projective.FrobeniusSummary.end_to_end_precision,
    ``Projective.ThesisPrecisionTables.table11,
    ``Projective.ThesisPrecisionTables.table12_p3,
    ``Projective.ThesisPrecisionTables.table12_middle,
    ``Projective.ThesisPrecisionTables.table12_large,
    ``Projective.ThesisPrecisionTables.table13_p5,
    ``Projective.ThesisPrecisionTables.table13_middle,
    ``Projective.ThesisPrecisionTables.table13_23_to_41,
    ``Projective.ThesisPrecisionTables.table13_large,
    ``Projective.ThesisPrecisionTables.table13_p3_arithmetic,
    ``Projective.ToricChart.FanConstruction.score_decreases,
    ``Projective.ToricChart.FanConstruction.two_powers_lt,
    ``Projective.FrobeniusPrecision.nat_pow_dvd_of_cast_dvd,
    ``Projective.FrobeniusPrecision.int_pow_dvd_of_cast_dvd,
    ``Projective.DifferentialForms.witt_int_pow_dvd_of_cast_dvd,
    ``Projective.DifferentialForms.witt_end_to_end_precision,
    ``Projective.DifferentialForms.witt_column_precision_unconditional_reduction,
    ``Projective.DifferentialForms.controlledMatrix_homogeneous,
    ``Projective.DifferentialForms.controlledMatrix_affine,
    ``Projective.DifferentialForms.controlled_reduction,
    ``Projective.DifferentialForms.complementNumeratorClass_factorial_telescope,
    ``Projective.DifferentialForms.controlledSplitting_nonempty_of_residue,
    ``Projective.DifferentialForms.witt_controlledSplitting_nonempty,
    ``Projective.DifferentialForms.witt_controlledSplitting_univ_nonempty,
    ``Projective.DifferentialForms.witt_controlled_reduction,
    ``Projective.DifferentialForms.witt_controlled_reduction_smooth,
    ``Projective.DifferentialForms.RecursivePiece,
    ``Projective.DifferentialForms.logJacobianGenerator,
    ``Projective.DifferentialForms.RecursiveSplittings,
    ``Projective.DifferentialForms.recursiveLowerPolynomial,
    ``Projective.DifferentialForms.recursiveLowerPolynomial_homogeneous,
    ``Projective.DifferentialForms.recursiveLower,
    ``Projective.DifferentialForms.recursiveBlock,
    ``Projective.DifferentialForms.recursiveBlock_diagonal,
    ``Projective.DifferentialForms.recursiveBlock_above,
    ``Projective.DifferentialForms.recursiveBlock_step,
    ``Projective.DifferentialForms.recursiveBlock_polynomial,
    ``Projective.DifferentialForms.recursiveShift,
    ``Projective.DifferentialForms.recursiveShift_val,
    ``Projective.DifferentialForms.RecursiveComplement,
    ``Projective.DifferentialForms.recursiveReduction,
    ``Projective.DifferentialForms.recursiveReduction_apply,
    ``Projective.DifferentialForms.recursiveReduction_block_polynomial,
    ``Projective.DifferentialForms.recursiveReduction_matrix,
    ``Projective.DifferentialForms.recursiveNumerator,
    ``Projective.DifferentialForms.recursive_reduction_identity,
    ``Projective.DifferentialForms.recursiveReduction_class,
    ``Projective.DifferentialForms.witt_recursiveSplittings,
    ``Projective.DifferentialForms.factorial_mem_griffiths_lattice,
    ``Projective.DifferentialForms.griffithsPhi_le_factorial,
    ``Projective.DifferentialForms.thesis_lemma_1_7,
    ``Projective.DifferentialForms.controlled_dwork_carried,
    ``Projective.DifferentialForms.thesis_frobenius_column,
    ``Projective.DifferentialForms.thesisColumnApproximation,
    ``Projective.DifferentialForms.thesis_frobenius_polynomial,    ``Projective.DifferentialForms.Remark116.controlled_polynomial_reduction,
    ``Projective.DifferentialForms.Remark116.witt_controlled_polynomial_reduction,
    ``Projective.DifferentialForms.Remark116.witt_remark116,
    ``Projective.DifferentialForms.Remark116.affine_domain_maps,
    ``Projective.DifferentialForms.Remark116.exact_degree_balance,
    ``Projective.DifferentialForms.Remark116.witt_exact_controlledSplitting,
    ``Projective.DifferentialForms.Remark116.polynomial_domain_iff,
    ``Projective.DifferentialForms.Remark116.missing_nonempty,
    ``Projective.DifferentialForms.Remark116.polynomial_seed,
    ``Projective.DifferentialForms.Remark116.linear_degree_domain_zero,
    ``Projective.DifferentialForms.thesis_frobenius_polynomial,
    ``Projective.FrobeniusPrecision.powerSum_zero,
    ``Projective.FrobeniusPrecision.sum_antidiagonal_coeff_mul_powerSum,
    ``Projective.FrobeniusPrecision.powerSum_map,
    ``Projective.FrobeniusPrecision.powerSum_prod_one_sub,
    ``Projective.FrobeniusPrecision.powerSum_sq_le_of_roots,
    ``Projective.FrobeniusPrecision.low_coeff_eq_of_powerSum_sq_le,
    ``Projective.FrobeniusPrecision.hodgeBudget_le,
    ``Projective.DifferentialForms.witt_end_to_end_precision_newton,
    ``Projective.ThesisPrecisionTables.table12_recovery_middle,
    ``Projective.ThesisPrecisionTables.table12_recovery_large,
    ``Projective.ThesisPrecisionTables.table13_recovery_p3,
    ``Projective.ThesisPrecisionTables.table13_recovery_p5,
    ``Projective.ThesisPrecisionTables.table13_recovery_middle,
    ``Projective.ThesisPrecisionTables.table13_recovery_23_to_41,
    ``Projective.ThesisPrecisionTables.table13_recovery_large,
    ``Projective.ThesisPrecisionTables.table14_recovery_p3,
    ``Projective.ThesisPrecisionTables.table14_recovery_p5,
    ``Projective.ThesisPrecisionTables.table14_recovery_middle,
    ``Projective.ThesisPrecisionTables.table14_recovery_p23,
    ``Projective.ThesisPrecisionTables.table14_recovery_large,
    ``Projective.ThesisPrecisionTables.table15_recovery_p3,
    ``Projective.ThesisPrecisionTables.table15_recovery_large,
  ]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in endpoints do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
    logInfo m!"{name}: {axioms}"

#check Projective.ToricChart.FanConstruction.orthants_exist
#check Projective.ToricChart.FanConstruction.refines_trans
#check Projective.ToricChart.FanConstruction.adapted_of_refines

#print axioms Projective.ToricChart.FanConstruction.orthants_exist
#print axioms Projective.ToricChart.FanConstruction.refines_trans
#print axioms Projective.ToricChart.FanConstruction.adapted_of_refines

#check Projective.ToricChart.FanConstruction.addRay_coordinates
#check Projective.ToricChart.FanConstruction.local_star_cover

#print axioms Projective.ToricChart.FanConstruction.addRay_coordinates
#print axioms Projective.ToricChart.FanConstruction.local_star_cover

#check Projective.ToricChart.FanConstruction.sum_ray_not_old
#check Projective.ToricChart.FanConstruction.star_intersections

#print axioms Projective.ToricChart.FanConstruction.sum_ray_not_old
#print axioms Projective.ToricChart.FanConstruction.star_intersections
#check Projective.ToricChart.FanConstruction.star_cover
#check Projective.ToricChart.FanConstruction.star_refinement

#print axioms Projective.ToricChart.FanConstruction.star_cover
#print axioms Projective.ToricChart.FanConstruction.star_refinement
#check Projective.ToricChart.FanConstruction.score_decreases
#check Projective.ToricChart.FanConstruction.two_powers_lt

#print axioms Projective.ToricChart.FanConstruction.score_decreases
#print axioms Projective.ToricChart.FanConstruction.two_powers_lt

#check Projective.ToricChart.FanConstruction.maximal_pair_exists
#print axioms Projective.ToricChart.FanConstruction.maximal_pair_exists
#check Projective.ToricChart.FanConstruction.star_cost_decreases
#print axioms Projective.ToricChart.FanConstruction.star_cost_decreases
#check Projective.ToricChart.FanConstruction.improving_refinement
#print axioms Projective.ToricChart.FanConstruction.improving_refinement

#check Projective.ToricChart.FanConstruction.coherent_refinement
#check Projective.ToricChart.FanConstruction.finite_sign_refinement
#check Projective.ToricChart.FanConstruction.common_minimizer

#print axioms Projective.ToricChart.FanConstruction.coherent_refinement
#print axioms Projective.ToricChart.FanConstruction.finite_sign_refinement
#print axioms Projective.ToricChart.FanConstruction.common_minimizer

#check Projective.ToricChart.SmoothFan.vertex_mem_extremePoints
#check Projective.Toric.toric_boundedRepresentative
#check Projective.Toric.toric_coordinates
#check Projective.ToricChart.FanConstruction.smoothFan_exists
#check Projective.ToricChart.FanConstruction.smoothFan_fullDimensional
#check Projective.ToricChart.FanConstruction.newton_minimum_on_real_cone

#print axioms Projective.ToricChart.SmoothFan.vertex_mem_extremePoints
#print axioms Projective.ToricChart.FanConstruction.smoothFan_exists
#print axioms Projective.ToricChart.FanConstruction.smoothFan_fullDimensional
#print axioms Projective.ToricChart.FanConstruction.newton_minimum_on_real_cone

#print axioms Projective.Toric.effective_global_primitive
#print axioms Projective.Toric.toric_boundedRepresentative_of_smoothFan
#print axioms Projective.Toric.toric_coordinates_of_smoothFan
#print axioms Projective.Toric.toric_boundedRepresentative
#print axioms Projective.Toric.toric_coordinates

#print axioms Projective.pole_exponent_attained
#check Submodule.pow_smul_mem_of_lattice_comparison
#print axioms Submodule.pow_smul_mem_of_lattice_comparison
#print axioms Projective.CommonResidue.exists_logDifferential_sq_zero

#check Projective.CommonResidue.exists_surjective_residue_with_regular_kernel
#print axioms Projective.CommonResidue.exists_surjective_residue_with_regular_kernel
#print axioms AlgebraicGeometry.Scheme.exists_finite_affine_cover_of_locally_good
#print axioms Projective.Hypersurface.exists_basis_ambientStandardCech_homology

#print axioms Projective.Hypersurface.exists_basis_ambientStandardCechTotal_homology
#print axioms Projective.Hypersurface.logarithmicRatioWedge_closed_generates_and_primitive
#check Projective.CommonResidue.exists_surjective_residue_with_regular_kernel
#print axioms Projective.CommonResidue.exists_surjective_residue_with_regular_kernel
#print axioms AlgebraicGeometry.Scheme.exists_finite_affine_cover_of_locally_good
#print axioms Projective.Hypersurface.exists_basis_ambientStandardCech_homology
#print axioms AlgebraicGeometry.Scheme.exists_finite_affine_cover_of_locally_good
#print axioms Projective.Hypersurface.exists_basis_ambientStandardCech_homology

#print axioms Projective.FrobeniusPrecision.centeredRepresentative_eq_of_congr_of_abs_le
#check Projective.CommonResidue.exists_surjective_residue_with_regular_kernel
#print axioms Projective.CommonResidue.exists_surjective_residue_with_regular_kernel

#check Projective.CommonResidue.intrinsic_mixed_denominator_reduction
#check Projective.CommonResidue.intrinsic_terminal_regularity
#print axioms Projective.CommonResidue.intrinsic_mixed_denominator_reduction
#print axioms Projective.CommonResidue.intrinsic_terminal_regularity
#print axioms Projective.CommonResidue.Intrinsic.log_mixed_reduction
#print axioms Projective.CommonResidue.Intrinsic.resK_intrinsic_tmul
#print axioms AlgebraicGeometry.Scheme.exists_finite_affine_cover_of_locally_good

#check Projective.CommonResidue.terminalRegularity_of_equiv
#print axioms Projective.CommonResidue.terminalRegularity_of_equiv

#print axioms Projective.ToricChart.integer_solution_of_ordered_group_solution
#print axioms Projective.ToricChart.exists_integer_sign_model
#print axioms Projective.ToricChart.SmoothFan.exists_cone_containing_face_weights
#print axioms Projective.ToricChart.SmoothFan.inter_weights

#print axioms Projective.ToricChart.SmoothFan.exists_integral_transition
#print axioms Projective.ToricChart.SmoothFan.overlap_units_of_integral_transition
#print axioms Projective.ToricChart.SmoothFan.exists_chart_eval_over_base
#print axioms Projective.ToricChart.SmoothFan.proper_schemeBase
#check Projective.ToricChart.SmoothFan.toric_atlas_smooth_proper
#print axioms Projective.ToricChart.SmoothFan.toric_atlas_smooth_proper

#check Projective.DifferentialForms.Remark116.polynomial_domain_iff
#check Projective.DifferentialForms.Remark116.missing_nonempty
#check Projective.DifferentialForms.Remark116.polynomial_seed
#check Projective.DifferentialForms.Remark116.linear_degree_domain_zero
#check Projective.DifferentialForms.Remark116.exact_degree_balance
#check Projective.DifferentialForms.Remark116.witt_exact_controlledSplitting
#check Projective.DifferentialForms.Remark116.affine_domain_maps
#check Projective.DifferentialForms.Remark116.witt_remark116
#check Projective.VerifiedAlgorithm.CoefficientInput
#check Projective.VerifiedAlgorithm.CoefficientInput.card
#check Projective.VerifiedAlgorithm.coefficientLift
#check Projective.VerifiedAlgorithm.coefficientLift_residue

#print axioms Projective.VerifiedAlgorithm.CoefficientInput
#print axioms Projective.VerifiedAlgorithm.CoefficientInput.card
#print axioms Projective.VerifiedAlgorithm.coefficientLift
#print axioms Projective.VerifiedAlgorithm.coefficientLift_residue

#check Projective.VerifiedAlgorithm.A
#print axioms Projective.VerifiedAlgorithm.A
#check Projective.VerifiedAlgorithm.aEnumeration
#print axioms Projective.VerifiedAlgorithm.aEnumeration
#check Projective.VerifiedAlgorithm.aEnumeration_coeff
#print axioms Projective.VerifiedAlgorithm.aEnumeration_coeff
#check Projective.VerifiedAlgorithm.orderedElements
#print axioms Projective.VerifiedAlgorithm.orderedElements
#check Projective.VerifiedAlgorithm.orderedElements_nodup
#print axioms Projective.VerifiedAlgorithm.orderedElements_nodup
#check Projective.VerifiedAlgorithm.mem_orderedElements
#print axioms Projective.VerifiedAlgorithm.mem_orderedElements
#check Projective.VerifiedAlgorithm.truncate_eq_iff_dvd
#print axioms Projective.VerifiedAlgorithm.truncate_eq_iff_dvd
#check Projective.VerifiedAlgorithm.ker_truncate
#print axioms Projective.VerifiedAlgorithm.ker_truncate
#check Projective.VerifiedAlgorithm.zero_precision
#print axioms Projective.VerifiedAlgorithm.zero_precision
#check Projective.VerifiedAlgorithm.quotientEquiv
#print axioms Projective.VerifiedAlgorithm.quotientEquiv
#check Projective.VerifiedAlgorithm.quotientEquiv_mk
#print axioms Projective.VerifiedAlgorithm.quotientEquiv_mk
#check Projective.VerifiedAlgorithm.quotientEquiv_symm_apply
#print axioms Projective.VerifiedAlgorithm.quotientEquiv_symm_apply
#check Projective.VerifiedAlgorithm.quotientTransition
#print axioms Projective.VerifiedAlgorithm.quotientTransition
#check Projective.VerifiedAlgorithm.quotientTransition_mk
#print axioms Projective.VerifiedAlgorithm.quotientTransition_mk
#check Projective.VerifiedAlgorithm.quotientEquiv_transition
#print axioms Projective.VerifiedAlgorithm.quotientEquiv_transition

#check Projective.VerifiedAlgorithm.representative
#print axioms Projective.VerifiedAlgorithm.representative
#check Projective.VerifiedAlgorithm.representative_spec
#print axioms Projective.VerifiedAlgorithm.representative_spec
#check Projective.VerifiedAlgorithm.representative_coeff
#print axioms Projective.VerifiedAlgorithm.representative_coeff
#check Projective.VerifiedAlgorithm.representative_add
#print axioms Projective.VerifiedAlgorithm.representative_add
#check Projective.VerifiedAlgorithm.representative_mul
#print axioms Projective.VerifiedAlgorithm.representative_mul
#check Projective.VerifiedAlgorithm.finiteFrobenius
#print axioms Projective.VerifiedAlgorithm.finiteFrobenius
#check Projective.VerifiedAlgorithm.finiteFrobenius_coeff
#print axioms Projective.VerifiedAlgorithm.finiteFrobenius_coeff
#check Projective.VerifiedAlgorithm.finiteFrobenius_symm_coeff
#print axioms Projective.VerifiedAlgorithm.finiteFrobenius_symm_coeff
#check Projective.VerifiedAlgorithm.finiteFrobenius_truncate
#print axioms Projective.VerifiedAlgorithm.finiteFrobenius_truncate
#check Projective.VerifiedAlgorithm.finiteFrobenius_transition
#print axioms Projective.VerifiedAlgorithm.finiteFrobenius_transition
#check Projective.VerifiedAlgorithm.finiteFrobenius_symm_truncate
#print axioms Projective.VerifiedAlgorithm.finiteFrobenius_symm_truncate
#check Projective.VerifiedAlgorithm.finiteFrobenius_symm_transition
#print axioms Projective.VerifiedAlgorithm.finiteFrobenius_symm_transition
#check Projective.VerifiedAlgorithm.unitInverse
#print axioms Projective.VerifiedAlgorithm.unitInverse
#check Projective.VerifiedAlgorithm.unitInverse_spec
#print axioms Projective.VerifiedAlgorithm.unitInverse_spec
#check Projective.VerifiedAlgorithm.unitInverse_eq_some_iff
#print axioms Projective.VerifiedAlgorithm.unitInverse_eq_some_iff
#check Projective.VerifiedAlgorithm.unitInverse_eq_none_iff
#print axioms Projective.VerifiedAlgorithm.unitInverse_eq_none_iff
#check Projective.VerifiedAlgorithm.isUnit_of_coeff_zero_ne_zero
#print axioms Projective.VerifiedAlgorithm.isUnit_of_coeff_zero_ne_zero
#check Projective.VerifiedAlgorithm.unitInverse_of_coeff_zero_ne_zero
#print axioms Projective.VerifiedAlgorithm.unitInverse_of_coeff_zero_ne_zero
#check Projective.VerifiedAlgorithm.unitInverse_zero_precision
#print axioms Projective.VerifiedAlgorithm.unitInverse_zero_precision

#check Projective.VerifiedAlgorithm.dividePrimePower
#print axioms Projective.VerifiedAlgorithm.dividePrimePower
#check Projective.VerifiedAlgorithm.dividePrimePower_spec
#print axioms Projective.VerifiedAlgorithm.dividePrimePower_spec
#check Projective.VerifiedAlgorithm.dividePrimePower_independent
#print axioms Projective.VerifiedAlgorithm.dividePrimePower_independent
#check Projective.VerifiedAlgorithm.multiplyPrimePower
#print axioms Projective.VerifiedAlgorithm.multiplyPrimePower
#check Projective.VerifiedAlgorithm.multiplyPrimePower_truncate
#print axioms Projective.VerifiedAlgorithm.multiplyPrimePower_truncate
#check Projective.VerifiedAlgorithm.multiplyPrimePower_injective
#print axioms Projective.VerifiedAlgorithm.multiplyPrimePower_injective
#check Projective.VerifiedAlgorithm.dividePrimePower_mul
#print axioms Projective.VerifiedAlgorithm.dividePrimePower_mul

#check Projective.VerifiedAlgorithm.ProjectiveInput
#print axioms Projective.VerifiedAlgorithm.ProjectiveInput
#check Projective.VerifiedAlgorithm.projectiveLift
#print axioms Projective.VerifiedAlgorithm.projectiveLift
#check Projective.VerifiedAlgorithm.projectiveLift_residue
#print axioms Projective.VerifiedAlgorithm.projectiveLift_residue
#check Projective.VerifiedAlgorithm.projectiveLift_support
#print axioms Projective.VerifiedAlgorithm.projectiveLift_support
#check Projective.VerifiedAlgorithm.projectiveLift_homogeneous
#print axioms Projective.VerifiedAlgorithm.projectiveLift_homogeneous
#check Projective.VerifiedAlgorithm.projectiveLift_smooth
#print axioms Projective.VerifiedAlgorithm.projectiveLift_smooth
#check Projective.VerifiedAlgorithm.projectiveLift_baseChange_smooth
#print axioms Projective.VerifiedAlgorithm.projectiveLift_baseChange_smooth

#check Projective.VerifiedAlgorithm.homogeneousMonomials
#print axioms Projective.VerifiedAlgorithm.homogeneousMonomials
#check Projective.VerifiedAlgorithm.homogeneousMonomials_nodup
#print axioms Projective.VerifiedAlgorithm.homogeneousMonomials_nodup
#check Projective.VerifiedAlgorithm.homogeneousMonomials_ordered
#print axioms Projective.VerifiedAlgorithm.homogeneousMonomials_ordered
#check Projective.VerifiedAlgorithm.homogeneousMonomials_complete
#print axioms Projective.VerifiedAlgorithm.homogeneousMonomials_complete
#check Projective.VerifiedAlgorithm.homogeneousMonomials_eq_nil_of_neg
#print axioms Projective.VerifiedAlgorithm.homogeneousMonomials_eq_nil_of_neg
#check Projective.VerifiedAlgorithm.homogeneousMonomialIndex
#print axioms Projective.VerifiedAlgorithm.homogeneousMonomialIndex
#check Projective.VerifiedAlgorithm.homogeneousMonomialIndex_apply
#print axioms Projective.VerifiedAlgorithm.homogeneousMonomialIndex_apply
#check Projective.VerifiedAlgorithm.homogeneousSynthesis
#print axioms Projective.VerifiedAlgorithm.homogeneousSynthesis
#check Projective.VerifiedAlgorithm.homogeneousSynthesis_coeff
#print axioms Projective.VerifiedAlgorithm.homogeneousSynthesis_coeff
#check Projective.VerifiedAlgorithm.homogeneousCoefficientCoordinates
#print axioms Projective.VerifiedAlgorithm.homogeneousCoefficientCoordinates
#check Projective.VerifiedAlgorithm.homogeneousCoordinates
#print axioms Projective.VerifiedAlgorithm.homogeneousCoordinates
#check Projective.VerifiedAlgorithm.homogeneousCoordinates_coeff
#print axioms Projective.VerifiedAlgorithm.homogeneousCoordinates_coeff
#check Projective.VerifiedAlgorithm.homogeneousCoordinates_symm_apply
#print axioms Projective.VerifiedAlgorithm.homogeneousCoordinates_symm_apply

#check Projective.VerifiedAlgorithm.homogeneousCoefficientCoordinates_symm_repr
#print axioms Projective.VerifiedAlgorithm.homogeneousCoefficientCoordinates_symm_repr
#check Projective.VerifiedAlgorithm.homogeneousCoordinates_symm_repr
#print axioms Projective.VerifiedAlgorithm.homogeneousCoordinates_symm_repr
#check Projective.VerifiedAlgorithm.polynomialCoefficientMatrix
#print axioms Projective.VerifiedAlgorithm.polynomialCoefficientMatrix
#check Projective.VerifiedAlgorithm.polynomialCoefficientMatrix_spec
#print axioms Projective.VerifiedAlgorithm.polynomialCoefficientMatrix_spec
#check Projective.VerifiedAlgorithm.homogeneousMultiplicationMatrix
#print axioms Projective.VerifiedAlgorithm.homogeneousMultiplicationMatrix
#check Projective.VerifiedAlgorithm.homogeneousMultiplicationMatrix_spec
#print axioms Projective.VerifiedAlgorithm.homogeneousMultiplicationMatrix_spec
#check Projective.VerifiedAlgorithm.homogeneousScalarMatrix
#print axioms Projective.VerifiedAlgorithm.homogeneousScalarMatrix
#check Projective.VerifiedAlgorithm.homogeneousScalarMatrix_spec
#print axioms Projective.VerifiedAlgorithm.homogeneousScalarMatrix_spec
#check Projective.VerifiedAlgorithm.homogeneousPartialMatrix
#print axioms Projective.VerifiedAlgorithm.homogeneousPartialMatrix
#check Projective.VerifiedAlgorithm.homogeneousPartialMatrix_spec
#print axioms Projective.VerifiedAlgorithm.homogeneousPartialMatrix_spec
#check Projective.VerifiedAlgorithm.homogeneousLogPartialMatrix
#print axioms Projective.VerifiedAlgorithm.homogeneousLogPartialMatrix
#check Projective.VerifiedAlgorithm.homogeneousLogPartialMatrix_spec
#print axioms Projective.VerifiedAlgorithm.homogeneousLogPartialMatrix_spec
#check Projective.VerifiedAlgorithm.homogeneousGeneratorMatrix
#print axioms Projective.VerifiedAlgorithm.homogeneousGeneratorMatrix
#check Projective.VerifiedAlgorithm.homogeneousGeneratorMatrix_spec
#print axioms Projective.VerifiedAlgorithm.homogeneousGeneratorMatrix_spec
#check Projective.VerifiedAlgorithm.projectiveGeneratorMatrix
#print axioms Projective.VerifiedAlgorithm.projectiveGeneratorMatrix
#check Projective.VerifiedAlgorithm.projectiveGeneratorMatrix_spec
#print axioms Projective.VerifiedAlgorithm.projectiveGeneratorMatrix_spec
#check Projective.VerifiedAlgorithm.projectiveLogGeneratorMatrix
#print axioms Projective.VerifiedAlgorithm.projectiveLogGeneratorMatrix
#check Projective.VerifiedAlgorithm.logGenerator_homogeneous
#print axioms Projective.VerifiedAlgorithm.logGenerator_homogeneous
#check Projective.VerifiedAlgorithm.projectiveLogGeneratorMatrix_spec
#print axioms Projective.VerifiedAlgorithm.projectiveLogGeneratorMatrix_spec
#check Projective.VerifiedAlgorithm.homogeneousScalarMatrix_map
#print axioms Projective.VerifiedAlgorithm.homogeneousScalarMatrix_map
#check Projective.VerifiedAlgorithm.homogeneousPartialMatrix_map
#print axioms Projective.VerifiedAlgorithm.homogeneousPartialMatrix_map
#check Projective.VerifiedAlgorithm.homogeneousLogPartialMatrix_map
#print axioms Projective.VerifiedAlgorithm.homogeneousLogPartialMatrix_map
#check Projective.VerifiedAlgorithm.homogeneousMultiplicationMatrix_map
#print axioms Projective.VerifiedAlgorithm.homogeneousMultiplicationMatrix_map
#check Projective.VerifiedAlgorithm.homogeneousGeneratorMatrix_map
#print axioms Projective.VerifiedAlgorithm.homogeneousGeneratorMatrix_map
#check Projective.VerifiedAlgorithm.projectiveGeneratorMatrix_truncate
#print axioms Projective.VerifiedAlgorithm.projectiveGeneratorMatrix_truncate
#check Projective.VerifiedAlgorithm.projectiveLogGeneratorMatrix_map
#print axioms Projective.VerifiedAlgorithm.projectiveLogGeneratorMatrix_map
#check Projective.VerifiedAlgorithm.projectiveGeneratorMatrix_witt_truncate
#print axioms Projective.VerifiedAlgorithm.projectiveGeneratorMatrix_witt_truncate
#check Projective.VerifiedAlgorithm.projectiveGeneratorMatrix_transition
#print axioms Projective.VerifiedAlgorithm.projectiveGeneratorMatrix_transition

#check Projective.VerifiedAlgorithm.orderedElimination
#print axioms Projective.VerifiedAlgorithm.orderedElimination
#check Projective.VerifiedAlgorithm.orderedElimination_spec
#print axioms Projective.VerifiedAlgorithm.orderedElimination_spec
#check Projective.VerifiedAlgorithm.finiteUnitMinorInverse_spec
#print axioms Projective.VerifiedAlgorithm.finiteUnitMinorInverse_spec

#check Projective.VerifiedAlgorithm.firstPivot
#print axioms Projective.VerifiedAlgorithm.firstPivot
#check Projective.VerifiedAlgorithm.firstPivot_spec
#print axioms Projective.VerifiedAlgorithm.firstPivot_spec
#check Projective.VerifiedAlgorithm.firstPivot_none
#print axioms Projective.VerifiedAlgorithm.firstPivot_none
#check Projective.VerifiedAlgorithm.pivotOperation
#print axioms Projective.VerifiedAlgorithm.pivotOperation
#check Projective.VerifiedAlgorithm.pivotOperation_mul
#print axioms Projective.VerifiedAlgorithm.pivotOperation_mul
#check Projective.VerifiedAlgorithm.pivotOperation_column
#print axioms Projective.VerifiedAlgorithm.pivotOperation_column
#check Projective.VerifiedAlgorithm.eliminationStep
#print axioms Projective.VerifiedAlgorithm.eliminationStep
#check Projective.VerifiedAlgorithm.eliminationPrefix
#print axioms Projective.VerifiedAlgorithm.eliminationPrefix
#check Projective.VerifiedAlgorithm.eliminationPrefix_invariant
#print axioms Projective.VerifiedAlgorithm.eliminationPrefix_invariant
#check Projective.VerifiedAlgorithm.EliminationData.pivotIndex
#print axioms Projective.VerifiedAlgorithm.EliminationData.pivotIndex
#check Projective.VerifiedAlgorithm.EliminationData.pivotIndex_spec
#print axioms Projective.VerifiedAlgorithm.EliminationData.pivotIndex_spec
#check Projective.VerifiedAlgorithm.EliminationData.completion
#print axioms Projective.VerifiedAlgorithm.EliminationData.completion
#check Projective.VerifiedAlgorithm.EliminationData.minor
#print axioms Projective.VerifiedAlgorithm.EliminationData.minor
#check Projective.VerifiedAlgorithm.EliminationData.transform_completion
#print axioms Projective.VerifiedAlgorithm.EliminationData.transform_completion
#check Projective.VerifiedAlgorithm.EliminationData.completion_transform
#print axioms Projective.VerifiedAlgorithm.EliminationData.completion_transform
#check Projective.VerifiedAlgorithm.EliminationData.minor_leftInverse
#print axioms Projective.VerifiedAlgorithm.EliminationData.minor_leftInverse
#check Projective.VerifiedAlgorithm.EliminationData.minor_det_ne_zero
#print axioms Projective.VerifiedAlgorithm.EliminationData.minor_det_ne_zero
#check Projective.VerifiedAlgorithm.EliminationData.rank_eq
#print axioms Projective.VerifiedAlgorithm.EliminationData.rank_eq
#check Projective.VerifiedAlgorithm.eliminationPrefix_zero
#print axioms Projective.VerifiedAlgorithm.eliminationPrefix_zero
#check Projective.VerifiedAlgorithm.orderedElimination_zero
#print axioms Projective.VerifiedAlgorithm.orderedElimination_zero
#check Projective.VerifiedAlgorithm.orderedElimination_empty_columns
#print axioms Projective.VerifiedAlgorithm.orderedElimination_empty_columns
#check Projective.VerifiedAlgorithm.orderedElimination_empty_rows
#print axioms Projective.VerifiedAlgorithm.orderedElimination_empty_rows
#check Projective.VerifiedAlgorithm.coefficientResidue
#print axioms Projective.VerifiedAlgorithm.coefficientResidue
#check Projective.VerifiedAlgorithm.coefficientResidue_apply
#print axioms Projective.VerifiedAlgorithm.coefficientResidue_apply
#check Projective.VerifiedAlgorithm.finiteUnitMinorInverse
#print axioms Projective.VerifiedAlgorithm.finiteUnitMinorInverse
#check Projective.VerifiedAlgorithm.finiteUnitMinorInverse_of_isUnit
#print axioms Projective.VerifiedAlgorithm.finiteUnitMinorInverse_of_isUnit
#check Projective.VerifiedAlgorithm.finiteUnitMinorInverse_zero_precision
#print axioms Projective.VerifiedAlgorithm.finiteUnitMinorInverse_zero_precision

#check Projective.VerifiedAlgorithm.residueElimination
#print axioms Projective.VerifiedAlgorithm.residueElimination
#check Projective.VerifiedAlgorithm.ComplementRows
#print axioms Projective.VerifiedAlgorithm.ComplementRows
#check Projective.VerifiedAlgorithm.integralCompletion
#print axioms Projective.VerifiedAlgorithm.integralCompletion
#check Projective.VerifiedAlgorithm.integralCompletion_residue
#print axioms Projective.VerifiedAlgorithm.integralCompletion_residue
#check Projective.VerifiedAlgorithm.integralCompletion_det_residue_ne_zero
#print axioms Projective.VerifiedAlgorithm.integralCompletion_det_residue_ne_zero
#check Projective.VerifiedAlgorithm.integralDeterminantUnit
#print axioms Projective.VerifiedAlgorithm.integralDeterminantUnit
#check Projective.VerifiedAlgorithm.integralCompletionInverse
#print axioms Projective.VerifiedAlgorithm.integralCompletionInverse
#check Projective.VerifiedAlgorithm.integralCompletion_inverse
#print axioms Projective.VerifiedAlgorithm.integralCompletion_inverse
#check Projective.VerifiedAlgorithm.complementColumns
#print axioms Projective.VerifiedAlgorithm.complementColumns
#check Projective.VerifiedAlgorithm.selectedColumnInclusion
#print axioms Projective.VerifiedAlgorithm.selectedColumnInclusion
#check Projective.VerifiedAlgorithm.computedRelationCoefficients
#print axioms Projective.VerifiedAlgorithm.computedRelationCoefficients
#check Projective.VerifiedAlgorithm.computedQuotientCoordinates
#print axioms Projective.VerifiedAlgorithm.computedQuotientCoordinates
#check Projective.VerifiedAlgorithm.computedDecomposition
#print axioms Projective.VerifiedAlgorithm.computedDecomposition
#check Projective.VerifiedAlgorithm.computedCoordinates_columns
#print axioms Projective.VerifiedAlgorithm.computedCoordinates_columns
#check Projective.VerifiedAlgorithm.computedIntegralComplement
#print axioms Projective.VerifiedAlgorithm.computedIntegralComplement
#check Projective.VerifiedAlgorithm.RelationQuotient
#print axioms Projective.VerifiedAlgorithm.RelationQuotient
#check Projective.VerifiedAlgorithm.complementQuotientMap
#print axioms Projective.VerifiedAlgorithm.complementQuotientMap
#check Projective.VerifiedAlgorithm.computedDecomposition_apply
#print axioms Projective.VerifiedAlgorithm.computedDecomposition_apply
#check Projective.VerifiedAlgorithm.complementQuotientMap_coordinates
#print axioms Projective.VerifiedAlgorithm.complementQuotientMap_coordinates
#check Projective.VerifiedAlgorithm.complementQuotientMap_surjective
#print axioms Projective.VerifiedAlgorithm.complementQuotientMap_surjective
#check Projective.VerifiedAlgorithm.complementRows_card
#print axioms Projective.VerifiedAlgorithm.complementRows_card
#check Projective.VerifiedAlgorithm.complementQuotientMap_bijective
#print axioms Projective.VerifiedAlgorithm.complementQuotientMap_bijective
#check Projective.VerifiedAlgorithm.computedCoordinates_relations
#print axioms Projective.VerifiedAlgorithm.computedCoordinates_relations
#check Projective.VerifiedAlgorithm.computedComplementEquiv
#print axioms Projective.VerifiedAlgorithm.computedComplementEquiv
#check Projective.VerifiedAlgorithm.computedQuotientEquiv
#print axioms Projective.VerifiedAlgorithm.computedQuotientEquiv
#check Projective.VerifiedAlgorithm.computedComplementQuotientEquiv
#print axioms Projective.VerifiedAlgorithm.computedComplementQuotientEquiv
#check Projective.VerifiedAlgorithm.computedComplementQuotientEquiv_apply
#print axioms Projective.VerifiedAlgorithm.computedComplementQuotientEquiv_apply
#check Projective.VerifiedAlgorithm.computedIntegralComplement_spec
#print axioms Projective.VerifiedAlgorithm.computedIntegralComplement_spec
#check Projective.VerifiedAlgorithm.computedFiniteInverse
#print axioms Projective.VerifiedAlgorithm.computedFiniteInverse
#check Projective.VerifiedAlgorithm.computedFiniteInverse_eq_truncate
#print axioms Projective.VerifiedAlgorithm.computedFiniteInverse_eq_truncate
#check Projective.VerifiedAlgorithm.computedSplitting
#print axioms Projective.VerifiedAlgorithm.computedSplitting
#check Projective.VerifiedAlgorithm.computedSplitting_eq_truncate
#print axioms Projective.VerifiedAlgorithm.computedSplitting_eq_truncate
#check Projective.VerifiedAlgorithm.computedSplitting_truncate
#print axioms Projective.VerifiedAlgorithm.computedSplitting_truncate
#check Projective.VerifiedAlgorithm.computedSplitting_transition
#print axioms Projective.VerifiedAlgorithm.computedSplitting_transition

#check Projective.VerifiedAlgorithm.generatorColumnIndex
#print axioms Projective.VerifiedAlgorithm.generatorColumnIndex
#check Projective.VerifiedAlgorithm.griffithsRelationMatrix
#print axioms Projective.VerifiedAlgorithm.griffithsRelationMatrix
#check Projective.VerifiedAlgorithm.griffithsRelationMatrix_apply
#print axioms Projective.VerifiedAlgorithm.griffithsRelationMatrix_apply
#check Projective.VerifiedAlgorithm.griffithsRelationMatrix_range
#print axioms Projective.VerifiedAlgorithm.griffithsRelationMatrix_range
#check Projective.VerifiedAlgorithm.griffithsRelationMatrix_rank
#print axioms Projective.VerifiedAlgorithm.griffithsRelationMatrix_rank
#check Projective.VerifiedAlgorithm.GriffithsRows
#print axioms Projective.VerifiedAlgorithm.GriffithsRows
#check Projective.VerifiedAlgorithm.griffithsRows_card
#print axioms Projective.VerifiedAlgorithm.griffithsRows_card
#check Projective.VerifiedAlgorithm.computedGriffithsMonomial
#print axioms Projective.VerifiedAlgorithm.computedGriffithsMonomial
#check Projective.VerifiedAlgorithm.complementColumns_synthesis
#print axioms Projective.VerifiedAlgorithm.complementColumns_synthesis
#check Projective.VerifiedAlgorithm.computedGriffithsRemainderCoordinates
#print axioms Projective.VerifiedAlgorithm.computedGriffithsRemainderCoordinates
#check Projective.VerifiedAlgorithm.computedGriffithsDecomposition
#print axioms Projective.VerifiedAlgorithm.computedGriffithsDecomposition
#check Projective.VerifiedAlgorithm.ComputedGriffithsIndex
#print axioms Projective.VerifiedAlgorithm.ComputedGriffithsIndex
#check Projective.VerifiedAlgorithm.computedGriffithsPole
#print axioms Projective.VerifiedAlgorithm.computedGriffithsPole
#check Projective.VerifiedAlgorithm.computedGriffithsPole_bounds
#print axioms Projective.VerifiedAlgorithm.computedGriffithsPole_bounds
#check Projective.VerifiedAlgorithm.computedGriffithsIndex_card
#print axioms Projective.VerifiedAlgorithm.computedGriffithsIndex_card
#check Projective.VerifiedAlgorithm.computedGriffithsFamily
#print axioms Projective.VerifiedAlgorithm.computedGriffithsFamily
#check Projective.VerifiedAlgorithm.computedGriffithsFamily_span
#print axioms Projective.VerifiedAlgorithm.computedGriffithsFamily_span
#check Projective.VerifiedAlgorithm.computedGriffithsQuotient_span
#print axioms Projective.VerifiedAlgorithm.computedGriffithsQuotient_span
#check Projective.VerifiedAlgorithm.computedGriffithsQuotientBasis
#print axioms Projective.VerifiedAlgorithm.computedGriffithsQuotientBasis
#check Projective.VerifiedAlgorithm.computedGriffithsQuotient_coordinates
#print axioms Projective.VerifiedAlgorithm.computedGriffithsQuotient_coordinates
#check Projective.VerifiedAlgorithm.computedGriffithsFamily_linearIndependent
#print axioms Projective.VerifiedAlgorithm.computedGriffithsFamily_linearIndependent
#check Projective.VerifiedAlgorithm.computedGriffithsBasis
#print axioms Projective.VerifiedAlgorithm.computedGriffithsBasis
#check Projective.VerifiedAlgorithm.computedGriffithsBasis_apply
#print axioms Projective.VerifiedAlgorithm.computedGriffithsBasis_apply
#check Projective.VerifiedAlgorithm.computedGriffithsFamily_fieldSpan
#print axioms Projective.VerifiedAlgorithm.computedGriffithsFamily_fieldSpan
#check Projective.VerifiedAlgorithm.computedGriffithsCohomologyBasis
#print axioms Projective.VerifiedAlgorithm.computedGriffithsCohomologyBasis
#check Projective.VerifiedAlgorithm.computedGriffithsCohomologyBasis_apply
#print axioms Projective.VerifiedAlgorithm.computedGriffithsCohomologyBasis_apply
#check Projective.VerifiedAlgorithm.computedGriffithsMonomials
#print axioms Projective.VerifiedAlgorithm.computedGriffithsMonomials
#check Projective.VerifiedAlgorithm.mem_computedGriffithsMonomials
#print axioms Projective.VerifiedAlgorithm.mem_computedGriffithsMonomials
#check Projective.VerifiedAlgorithm.computedGriffithsCoordinates
#print axioms Projective.VerifiedAlgorithm.computedGriffithsCoordinates
#check Projective.VerifiedAlgorithm.computedGriffithsBasis_spec
#print axioms Projective.VerifiedAlgorithm.computedGriffithsBasis_spec
#check Projective.VerifiedAlgorithm.computedGriffithsBasis_empty
#print axioms Projective.VerifiedAlgorithm.computedGriffithsBasis_empty

#check Projective.VerifiedAlgorithm.instFintypeComputedGriffithsIndex
#print axioms Projective.VerifiedAlgorithm.instFintypeComputedGriffithsIndex
#check Projective.VerifiedAlgorithm.instLinearOrderComputedGriffithsIndex
#print axioms Projective.VerifiedAlgorithm.instLinearOrderComputedGriffithsIndex

#check Projective.VerifiedAlgorithm.generatorBlockIndex
#print axioms Projective.VerifiedAlgorithm.generatorBlockIndex
#check Projective.VerifiedAlgorithm.homogeneousRelationMatrix
#print axioms Projective.VerifiedAlgorithm.homogeneousRelationMatrix
#check Projective.VerifiedAlgorithm.homogeneousRelationMatrix_apply
#print axioms Projective.VerifiedAlgorithm.homogeneousRelationMatrix_apply
#check Projective.VerifiedAlgorithm.homogeneousRelationMatrix_map
#print axioms Projective.VerifiedAlgorithm.homogeneousRelationMatrix_map
#check Projective.VerifiedAlgorithm.PolynomialSplittingMaps
#print axioms Projective.VerifiedAlgorithm.PolynomialSplittingMaps
#check Projective.VerifiedAlgorithm.polynomialSplittingMaps
#print axioms Projective.VerifiedAlgorithm.polynomialSplittingMaps
#check Projective.VerifiedAlgorithm.polynomialSplittingMaps_remainder_apply
#print axioms Projective.VerifiedAlgorithm.polynomialSplittingMaps_remainder_apply
#check Projective.VerifiedAlgorithm.polynomialSplittingMaps_coefficient_apply
#print axioms Projective.VerifiedAlgorithm.polynomialSplittingMaps_coefficient_apply
#check Projective.VerifiedAlgorithm.computedProjectiveSplittings
#print axioms Projective.VerifiedAlgorithm.computedProjectiveSplittings
#check Projective.VerifiedAlgorithm.computedProjectiveSplittings_spec
#print axioms Projective.VerifiedAlgorithm.computedProjectiveSplittings_spec
#check Projective.VerifiedAlgorithm.computedFiniteProjectiveSplittings
#print axioms Projective.VerifiedAlgorithm.computedFiniteProjectiveSplittings
#check Projective.VerifiedAlgorithm.computedFiniteProjectiveSplittings_spec
#print axioms Projective.VerifiedAlgorithm.computedFiniteProjectiveSplittings_spec
#check Projective.VerifiedAlgorithm.mapHomogeneous
#print axioms Projective.VerifiedAlgorithm.mapHomogeneous
#check Projective.VerifiedAlgorithm.homogeneousSynthesis_map
#print axioms Projective.VerifiedAlgorithm.homogeneousSynthesis_map
#check Projective.VerifiedAlgorithm.polynomialSplittingMaps_map
#print axioms Projective.VerifiedAlgorithm.polynomialSplittingMaps_map
#check Projective.VerifiedAlgorithm.computedProjectiveSplittings_eq_truncate
#print axioms Projective.VerifiedAlgorithm.computedProjectiveSplittings_eq_truncate
#check Projective.VerifiedAlgorithm.homogeneousRelationMatrix_range
#print axioms Projective.VerifiedAlgorithm.homogeneousRelationMatrix_range
#check Projective.VerifiedAlgorithm.homogeneousRelationMatrix_surjective
#print axioms Projective.VerifiedAlgorithm.homogeneousRelationMatrix_surjective
#check Projective.VerifiedAlgorithm.homogeneousRelationMatrix_rank
#print axioms Projective.VerifiedAlgorithm.homogeneousRelationMatrix_rank
#check Projective.VerifiedAlgorithm.computedProjectiveComplement_empty
#print axioms Projective.VerifiedAlgorithm.computedProjectiveComplement_empty
#check Projective.VerifiedAlgorithm.computedProjectiveSplittings_remainder_eq_zero
#print axioms Projective.VerifiedAlgorithm.computedProjectiveSplittings_remainder_eq_zero
#check Projective.VerifiedAlgorithm.computedProjectiveSplittings_zero_above
#print axioms Projective.VerifiedAlgorithm.computedProjectiveSplittings_zero_above
#check Projective.VerifiedAlgorithm.computedProjectiveSplittings_equal_degree_zero_above
#print axioms Projective.VerifiedAlgorithm.computedProjectiveSplittings_equal_degree_zero_above
#check Projective.VerifiedAlgorithm.computedProjectiveSplittings_truncate
#print axioms Projective.VerifiedAlgorithm.computedProjectiveSplittings_truncate
#check Projective.VerifiedAlgorithm.computedHomogeneousSplitting
#print axioms Projective.VerifiedAlgorithm.computedHomogeneousSplitting
#check Projective.VerifiedAlgorithm.computedRemainderSplitting
#print axioms Projective.VerifiedAlgorithm.computedRemainderSplitting
#check Projective.VerifiedAlgorithm.computedDerivativeSplittings
#print axioms Projective.VerifiedAlgorithm.computedDerivativeSplittings
#check Projective.VerifiedAlgorithm.controlledGeneratorDegree
#print axioms Projective.VerifiedAlgorithm.controlledGeneratorDegree
#check Projective.VerifiedAlgorithm.controlledGeneratorDegree_homogeneous
#print axioms Projective.VerifiedAlgorithm.controlledGeneratorDegree_homogeneous
#check Projective.VerifiedAlgorithm.computedControlledSplitting
#print axioms Projective.VerifiedAlgorithm.computedControlledSplitting
#check Projective.VerifiedAlgorithm.computedRecursiveSplittings
#print axioms Projective.VerifiedAlgorithm.computedRecursiveSplittings
#check Projective.VerifiedAlgorithm.computedRecursiveSplittings_spec
#print axioms Projective.VerifiedAlgorithm.computedRecursiveSplittings_spec

#check Projective.VerifiedAlgorithm.controlledSeedMap
#print axioms Projective.VerifiedAlgorithm.controlledSeedMap
#check Projective.VerifiedAlgorithm.controlledCoefficientMap
#print axioms Projective.VerifiedAlgorithm.controlledCoefficientMap
#check Projective.VerifiedAlgorithm.controlledCoefficientMatrix
#print axioms Projective.VerifiedAlgorithm.controlledCoefficientMatrix
#check Projective.VerifiedAlgorithm.controlledCoefficientMatrix_apply
#print axioms Projective.VerifiedAlgorithm.controlledCoefficientMatrix_apply
#check Projective.VerifiedAlgorithm.controlledSeedMap_map
#print axioms Projective.VerifiedAlgorithm.controlledSeedMap_map
#check Projective.VerifiedAlgorithm.controlledCoefficientMap_map
#print axioms Projective.VerifiedAlgorithm.controlledCoefficientMap_map
#check Projective.VerifiedAlgorithm.controlledCoefficientMatrix_map
#print axioms Projective.VerifiedAlgorithm.controlledCoefficientMatrix_map
#check Projective.VerifiedAlgorithm.exactProjectiveReductionMap
#print axioms Projective.VerifiedAlgorithm.exactProjectiveReductionMap
#check Projective.VerifiedAlgorithm.finiteProjectiveReductionMap
#print axioms Projective.VerifiedAlgorithm.finiteProjectiveReductionMap
#check Projective.VerifiedAlgorithm.finiteProjectiveReductionMap_truncate
#print axioms Projective.VerifiedAlgorithm.finiteProjectiveReductionMap_truncate
#check Projective.VerifiedAlgorithm.controlledSeed_residue_mem
#print axioms Projective.VerifiedAlgorithm.controlledSeed_residue_mem
#check Projective.VerifiedAlgorithm.exactProjectiveReductionMap_apply
#print axioms Projective.VerifiedAlgorithm.exactProjectiveReductionMap_apply
#check Projective.VerifiedAlgorithm.finiteProjectiveReductionMap_apply
#print axioms Projective.VerifiedAlgorithm.finiteProjectiveReductionMap_apply
#check Projective.VerifiedAlgorithm.finiteProjectiveReductionMap_spec
#print axioms Projective.VerifiedAlgorithm.finiteProjectiveReductionMap_spec

#check Projective.VerifiedAlgorithm.firstSubexponent
#print axioms Projective.VerifiedAlgorithm.firstSubexponent
#check Projective.VerifiedAlgorithm.firstSubexponent_spec
#print axioms Projective.VerifiedAlgorithm.firstSubexponent_spec
#check Projective.VerifiedAlgorithm.scheduleSeedExponent
#print axioms Projective.VerifiedAlgorithm.scheduleSeedExponent
#check Projective.VerifiedAlgorithm.scheduleReductionExponent
#print axioms Projective.VerifiedAlgorithm.scheduleReductionExponent
#check Projective.VerifiedAlgorithm.scheduleRemainingExponent
#print axioms Projective.VerifiedAlgorithm.scheduleRemainingExponent
#check Projective.VerifiedAlgorithm.ProjectiveExponentConditions
#print axioms Projective.VerifiedAlgorithm.ProjectiveExponentConditions
#check Projective.VerifiedAlgorithm.scheduleExponents_spec
#print axioms Projective.VerifiedAlgorithm.scheduleExponents_spec
#check Projective.VerifiedAlgorithm.scheduleSeed
#print axioms Projective.VerifiedAlgorithm.scheduleSeed
#check Projective.VerifiedAlgorithm.scheduleSeed_spec
#print axioms Projective.VerifiedAlgorithm.scheduleSeed_spec
#check Projective.VerifiedAlgorithm.scheduleMonomialOutput
#print axioms Projective.VerifiedAlgorithm.scheduleMonomialOutput
#check Projective.VerifiedAlgorithm.scheduleMonomialLower
#print axioms Projective.VerifiedAlgorithm.scheduleMonomialLower
#check Projective.VerifiedAlgorithm.projectiveLower
#print axioms Projective.VerifiedAlgorithm.projectiveLower
#check Projective.VerifiedAlgorithm.ProjectiveTransition
#print axioms Projective.VerifiedAlgorithm.ProjectiveTransition
#check Projective.VerifiedAlgorithm.projectiveScheduleWith
#print axioms Projective.VerifiedAlgorithm.projectiveScheduleWith
#check Projective.VerifiedAlgorithm.projectiveScheduleTerminal
#print axioms Projective.VerifiedAlgorithm.projectiveScheduleTerminal
#check Projective.VerifiedAlgorithm.IsProjectiveSchedule
#print axioms Projective.VerifiedAlgorithm.IsProjectiveSchedule
#check Projective.VerifiedAlgorithm.projectiveScheduleWith_chain
#print axioms Projective.VerifiedAlgorithm.projectiveScheduleWith_chain
#check Projective.VerifiedAlgorithm.projectiveScheduleWith_length
#print axioms Projective.VerifiedAlgorithm.projectiveScheduleWith_length
#check Projective.VerifiedAlgorithm.IsProjectiveSchedule_terminal
#print axioms Projective.VerifiedAlgorithm.IsProjectiveSchedule_terminal
#check Projective.VerifiedAlgorithm.ProjectiveTransitionAdmissible
#print axioms Projective.VerifiedAlgorithm.ProjectiveTransitionAdmissible
#check Projective.VerifiedAlgorithm.IsProjectiveSchedule_admissible
#print axioms Projective.VerifiedAlgorithm.IsProjectiveSchedule_admissible
#check Projective.VerifiedAlgorithm.ProjectiveScheduleSpec
#print axioms Projective.VerifiedAlgorithm.ProjectiveScheduleSpec
#check Projective.VerifiedAlgorithm.scheduleMonomialOutput_truncate
#print axioms Projective.VerifiedAlgorithm.scheduleMonomialOutput_truncate
#check Projective.VerifiedAlgorithm.scheduleMonomialLower_spec
#print axioms Projective.VerifiedAlgorithm.scheduleMonomialLower_spec
#check Projective.VerifiedAlgorithm.projectiveSchedule
#print axioms Projective.VerifiedAlgorithm.projectiveSchedule
#check Projective.VerifiedAlgorithm.projectiveSchedule_spec
#print axioms Projective.VerifiedAlgorithm.projectiveSchedule_spec
#check Projective.VerifiedAlgorithm.scheduleCoordinates
#print axioms Projective.VerifiedAlgorithm.scheduleCoordinates
#check Projective.VerifiedAlgorithm.scheduleCoordinates_nonempty
#print axioms Projective.VerifiedAlgorithm.scheduleCoordinates_nonempty
#check Projective.VerifiedAlgorithm.scheduleCoordinates_card
#print axioms Projective.VerifiedAlgorithm.scheduleCoordinates_card
#check Projective.VerifiedAlgorithm.scheduleCoordinates_smooth
#print axioms Projective.VerifiedAlgorithm.scheduleCoordinates_smooth
#check Projective.VerifiedAlgorithm.projectiveScheduleEquation
#print axioms Projective.VerifiedAlgorithm.projectiveScheduleEquation
#check Projective.VerifiedAlgorithm.projectiveScheduleEquation_residue
#print axioms Projective.VerifiedAlgorithm.projectiveScheduleEquation_residue
#check Projective.VerifiedAlgorithm.projectiveScheduleEquation_homogeneous
#print axioms Projective.VerifiedAlgorithm.projectiveScheduleEquation_homogeneous
#check Projective.VerifiedAlgorithm.projectiveSchedule_total
#print axioms Projective.VerifiedAlgorithm.projectiveSchedule_total
#check Projective.VerifiedAlgorithm.ProjectiveTransition.pole
#print axioms Projective.VerifiedAlgorithm.ProjectiveTransition.pole
#check Projective.VerifiedAlgorithm.ProjectiveTransition.source
#print axioms Projective.VerifiedAlgorithm.ProjectiveTransition.source
#check Projective.VerifiedAlgorithm.ProjectiveTransition.target
#print axioms Projective.VerifiedAlgorithm.ProjectiveTransition.target
#check Projective.VerifiedAlgorithm.IsProjectiveSchedule.stop
#print axioms Projective.VerifiedAlgorithm.IsProjectiveSchedule.stop
#check Projective.VerifiedAlgorithm.IsProjectiveSchedule.step
#print axioms Projective.VerifiedAlgorithm.IsProjectiveSchedule.step
#check Projective.VerifiedAlgorithm.ProjectiveScheduleSpec.connected
#print axioms Projective.VerifiedAlgorithm.ProjectiveScheduleSpec.connected
#check Projective.VerifiedAlgorithm.ProjectiveScheduleSpec.length_eq
#print axioms Projective.VerifiedAlgorithm.ProjectiveScheduleSpec.length_eq
#check Projective.VerifiedAlgorithm.ProjectiveScheduleSpec.admissible
#print axioms Projective.VerifiedAlgorithm.ProjectiveScheduleSpec.admissible
#check Projective.VerifiedAlgorithm.ProjectiveScheduleSpec.terminal_pole
#print axioms Projective.VerifiedAlgorithm.ProjectiveScheduleSpec.terminal_pole
#check Projective.VerifiedAlgorithm.ProjectiveScheduleSpec.monomial_factorization
#print axioms Projective.VerifiedAlgorithm.ProjectiveScheduleSpec.monomial_factorization

#check Projective.VerifiedAlgorithm.scheduleMonomialLower_truncate
#print axioms Projective.VerifiedAlgorithm.scheduleMonomialLower_truncate
#check Projective.VerifiedAlgorithm.projectiveLower_truncate
#print axioms Projective.VerifiedAlgorithm.projectiveLower_truncate
#check Projective.VerifiedAlgorithm.scheduleMonomialLower_exact
#print axioms Projective.VerifiedAlgorithm.scheduleMonomialLower_exact
#check Projective.VerifiedAlgorithm.projectiveLower_exact
#print axioms Projective.VerifiedAlgorithm.projectiveLower_exact
#check Projective.VerifiedAlgorithm.exactProjectiveReduction
#print axioms Projective.VerifiedAlgorithm.exactProjectiveReduction
#check Projective.VerifiedAlgorithm.truncateProjectiveTerminal
#print axioms Projective.VerifiedAlgorithm.truncateProjectiveTerminal
#check Projective.VerifiedAlgorithm.exactProjectiveReduction_truncate
#print axioms Projective.VerifiedAlgorithm.exactProjectiveReduction_truncate
#check Projective.VerifiedAlgorithm.projectiveSchedule_terminal_pole
#print axioms Projective.VerifiedAlgorithm.projectiveSchedule_terminal_pole
#check Projective.VerifiedAlgorithm.exactProjectiveReduction_pole
#print axioms Projective.VerifiedAlgorithm.exactProjectiveReduction_pole
#check Projective.VerifiedAlgorithm.projectiveSchedule_factorial
#print axioms Projective.VerifiedAlgorithm.projectiveSchedule_factorial
#check Projective.VerifiedAlgorithm.exactProjectiveReduction_factorial
#print axioms Projective.VerifiedAlgorithm.exactProjectiveReduction_factorial
#check Projective.VerifiedAlgorithm.projectiveReduction_exact
#print axioms Projective.VerifiedAlgorithm.projectiveReduction_exact
#check Projective.VerifiedAlgorithm.projectiveCarried_blocks_exact
#print axioms Projective.VerifiedAlgorithm.projectiveCarried_blocks_exact
#check Projective.VerifiedAlgorithm.projectiveCarried_exact
#print axioms Projective.VerifiedAlgorithm.projectiveCarried_exact

#check Projective.VerifiedAlgorithm.homogeneousRepresentative
#print axioms Projective.VerifiedAlgorithm.homogeneousRepresentative
#check Projective.VerifiedAlgorithm.homogeneousRepresentative_truncate
#print axioms Projective.VerifiedAlgorithm.homogeneousRepresentative_truncate
#check Projective.VerifiedAlgorithm.finiteProjectiveCarried
#print axioms Projective.VerifiedAlgorithm.finiteProjectiveCarried
#check Projective.VerifiedAlgorithm.finiteProjectiveCarried_pole
#print axioms Projective.VerifiedAlgorithm.finiteProjectiveCarried_pole
#check Projective.VerifiedAlgorithm.finiteProjectiveCarried_truncate
#print axioms Projective.VerifiedAlgorithm.finiteProjectiveCarried_truncate
#check Projective.VerifiedAlgorithm.projectiveCarriedClass
#print axioms Projective.VerifiedAlgorithm.projectiveCarriedClass
#check Projective.VerifiedAlgorithm.projectiveNumerator_congr
#print axioms Projective.VerifiedAlgorithm.projectiveNumerator_congr
#check Projective.VerifiedAlgorithm.projectiveCarriedClass_congr
#print axioms Projective.VerifiedAlgorithm.projectiveCarriedClass_congr
#check Projective.VerifiedAlgorithm.finiteProjectiveCarried_source_congr
#print axioms Projective.VerifiedAlgorithm.finiteProjectiveCarried_source_congr
#check Projective.VerifiedAlgorithm.projectiveFactorial_mem
#print axioms Projective.VerifiedAlgorithm.projectiveFactorial_mem
#check Projective.VerifiedAlgorithm.projectiveSourceError_carried
#print axioms Projective.VerifiedAlgorithm.projectiveSourceError_carried
#check Projective.VerifiedAlgorithm.finiteProjectiveCarried_congr
#print axioms Projective.VerifiedAlgorithm.finiteProjectiveCarried_congr
#check Projective.VerifiedAlgorithm.finiteProjectiveCarried_lift_independent
#print axioms Projective.VerifiedAlgorithm.finiteProjectiveCarried_lift_independent

#check Projective.VerifiedAlgorithm.TerminalInputIndex
#print axioms Projective.VerifiedAlgorithm.TerminalInputIndex
#check Projective.VerifiedAlgorithm.TerminalRelations
#print axioms Projective.VerifiedAlgorithm.TerminalRelations
#check Projective.VerifiedAlgorithm.TerminalQuotients
#print axioms Projective.VerifiedAlgorithm.TerminalQuotients
#check Projective.VerifiedAlgorithm.terminalRemainderMatrix
#print axioms Projective.VerifiedAlgorithm.terminalRemainderMatrix
#check Projective.VerifiedAlgorithm.terminalCoefficient
#print axioms Projective.VerifiedAlgorithm.terminalCoefficient
#check Projective.VerifiedAlgorithm.terminalDivergenceMatrix
#print axioms Projective.VerifiedAlgorithm.terminalDivergenceMatrix
#check Projective.VerifiedAlgorithm.terminalClearedMatrix
#print axioms Projective.VerifiedAlgorithm.terminalClearedMatrix
#check Projective.VerifiedAlgorithm.terminalFactorialUnit
#print axioms Projective.VerifiedAlgorithm.terminalFactorialUnit
#check Projective.VerifiedAlgorithm.exactTerminalCoordinates
#print axioms Projective.VerifiedAlgorithm.exactTerminalCoordinates
#check Projective.VerifiedAlgorithm.terminalCoordinates
#print axioms Projective.VerifiedAlgorithm.terminalCoordinates
#check Projective.VerifiedAlgorithm.terminalCoordinates_truncate
#print axioms Projective.VerifiedAlgorithm.terminalCoordinates_truncate
#check Projective.VerifiedAlgorithm.terminalClassMap
#print axioms Projective.VerifiedAlgorithm.terminalClassMap
#check Projective.VerifiedAlgorithm.terminalClearedMatrix_spec
#print axioms Projective.VerifiedAlgorithm.terminalClearedMatrix_spec
#check Projective.VerifiedAlgorithm.exactTerminalCoordinates_spec
#print axioms Projective.VerifiedAlgorithm.exactTerminalCoordinates_spec
#check Projective.VerifiedAlgorithm.terminalCoordinates_mem
#print axioms Projective.VerifiedAlgorithm.terminalCoordinates_mem
#check Projective.VerifiedAlgorithm.terminalCoordinates_factorial
#print axioms Projective.VerifiedAlgorithm.terminalCoordinates_factorial
#check Projective.VerifiedAlgorithm.terminalCoordinates_transition
#print axioms Projective.VerifiedAlgorithm.terminalCoordinates_transition
#check Projective.VerifiedAlgorithm.terminalCoordinates_spec
#print axioms Projective.VerifiedAlgorithm.terminalCoordinates_spec

#check Projective.VerifiedAlgorithm.finiteProjectiveSparseNumerator
#print axioms Projective.VerifiedAlgorithm.finiteProjectiveSparseNumerator
#check Projective.VerifiedAlgorithm.finiteProjectiveSparseNumerator_spec
#print axioms Projective.VerifiedAlgorithm.finiteProjectiveSparseNumerator_spec
#check Projective.VerifiedAlgorithm.finiteProjectiveSparse_support
#print axioms Projective.VerifiedAlgorithm.finiteProjectiveSparse_support
#check Projective.VerifiedAlgorithm.finiteProjectiveSparse_support_count_le
#print axioms Projective.VerifiedAlgorithm.finiteProjectiveSparse_support_count_le

#check Projective.VerifiedAlgorithm.finiteProjectiveSparseLift
#print axioms Projective.VerifiedAlgorithm.finiteProjectiveSparseLift
#check Projective.VerifiedAlgorithm.finiteProjectiveSparseLift_eq_rounded
#print axioms Projective.VerifiedAlgorithm.finiteProjectiveSparseLift_eq_rounded
#check Projective.VerifiedAlgorithm.finiteProjectiveSparse_class_congr
#print axioms Projective.VerifiedAlgorithm.finiteProjectiveSparse_class_congr
#check Projective.VerifiedAlgorithm.finiteProjectiveSparse_regroup
#print axioms Projective.VerifiedAlgorithm.finiteProjectiveSparse_regroup

#check Projective.VerifiedAlgorithm.projectiveDenominator
#print axioms Projective.VerifiedAlgorithm.projectiveDenominator
#check Projective.VerifiedAlgorithm.projectiveDivisionLoss
#print axioms Projective.VerifiedAlgorithm.projectiveDivisionLoss
#check Projective.VerifiedAlgorithm.projectiveDivisionLoss_bounds
#print axioms Projective.VerifiedAlgorithm.projectiveDivisionLoss_bounds
#check Projective.VerifiedAlgorithm.projectiveDivisionLoss_nonneg
#print axioms Projective.VerifiedAlgorithm.projectiveDivisionLoss_nonneg
#check Projective.VerifiedAlgorithm.projectiveDivisionLoss_le_workingPrecision
#print axioms Projective.VerifiedAlgorithm.projectiveDivisionLoss_le_workingPrecision
#check Projective.VerifiedAlgorithm.projectiveDenominatorUnit
#print axioms Projective.VerifiedAlgorithm.projectiveDenominatorUnit
#check Projective.VerifiedAlgorithm.projectiveDenominator_factorization
#print axioms Projective.VerifiedAlgorithm.projectiveDenominator_factorization
#check Projective.VerifiedAlgorithm.normalizedProjectiveColumn
#print axioms Projective.VerifiedAlgorithm.normalizedProjectiveColumn
#check Projective.VerifiedAlgorithm.normalizedProjectiveColumn_truncate
#print axioms Projective.VerifiedAlgorithm.normalizedProjectiveColumn_truncate
#check Projective.VerifiedAlgorithm.terminalBlockInput
#print axioms Projective.VerifiedAlgorithm.terminalBlockInput
#check Projective.VerifiedAlgorithm.terminalBlockInput_map
#print axioms Projective.VerifiedAlgorithm.terminalBlockInput_map
#check Projective.VerifiedAlgorithm.projectiveCarriedVector
#print axioms Projective.VerifiedAlgorithm.projectiveCarriedVector
#check Projective.VerifiedAlgorithm.projectiveCarriedLift
#print axioms Projective.VerifiedAlgorithm.projectiveCarriedLift
#check Projective.VerifiedAlgorithm.projectiveCarriedVector_truncate
#print axioms Projective.VerifiedAlgorithm.projectiveCarriedVector_truncate
#check Projective.VerifiedAlgorithm.terminalBlockInput_spec
#print axioms Projective.VerifiedAlgorithm.terminalBlockInput_spec
#check Projective.VerifiedAlgorithm.projectiveCarriedLift_spec
#print axioms Projective.VerifiedAlgorithm.projectiveCarriedLift_spec
#check Projective.VerifiedAlgorithm.projectiveCarriedBlocks
#print axioms Projective.VerifiedAlgorithm.projectiveCarriedBlocks
#check Projective.VerifiedAlgorithm.projectiveCarriedBlocks_pole
#print axioms Projective.VerifiedAlgorithm.projectiveCarriedBlocks_pole
#check Projective.VerifiedAlgorithm.projectiveCarried_rounding
#print axioms Projective.VerifiedAlgorithm.projectiveCarried_rounding
#check Projective.VerifiedAlgorithm.projectiveCarried_precision
#print axioms Projective.VerifiedAlgorithm.projectiveCarried_precision
#check Projective.VerifiedAlgorithm.projectiveCarriedLift_divisible
#print axioms Projective.VerifiedAlgorithm.projectiveCarriedLift_divisible
#check Projective.VerifiedAlgorithm.projectiveCarried_divisible
#print axioms Projective.VerifiedAlgorithm.projectiveCarried_divisible
#check Projective.VerifiedAlgorithm.normalizedProjectiveColumn_spec
#print axioms Projective.VerifiedAlgorithm.normalizedProjectiveColumn_spec

#check Projective.VerifiedAlgorithm.ProjectiveColumnInput
#print axioms Projective.VerifiedAlgorithm.ProjectiveColumnInput
#check Projective.VerifiedAlgorithm.ProjectiveColumnBudget
#print axioms Projective.VerifiedAlgorithm.ProjectiveColumnBudget
#check Projective.VerifiedAlgorithm.ProjectiveColumnIndex
#print axioms Projective.VerifiedAlgorithm.ProjectiveColumnIndex
#check Projective.VerifiedAlgorithm.projectiveColumnPole
#print axioms Projective.VerifiedAlgorithm.projectiveColumnPole
#check Projective.VerifiedAlgorithm.projectiveFiniteColumn
#print axioms Projective.VerifiedAlgorithm.projectiveFiniteColumn
#check Projective.VerifiedAlgorithm.projectiveColumns
#print axioms Projective.VerifiedAlgorithm.projectiveColumns
#check Projective.VerifiedAlgorithm.projectiveColumns_representative
#print axioms Projective.VerifiedAlgorithm.projectiveColumns_representative
#check Projective.VerifiedAlgorithm.projectiveColumns_precision
#print axioms Projective.VerifiedAlgorithm.projectiveColumns_precision

#check Projective.ToricChart.reduction_of_weighted_sum_eq_zero
#print axioms Projective.ToricChart.reduction_of_weighted_sum_eq_zero
#check Projective.ToricChart.exists_faceSupport_refinement
#print axioms Projective.ToricChart.exists_faceSupport_refinement
#check Projective.ToricChart.reduction_of_laurent_sum_eq_zero
#print axioms Projective.ToricChart.reduction_of_laurent_sum_eq_zero

#check Projective.VerifiedAlgorithm.coefficientBound
#print axioms Projective.VerifiedAlgorithm.coefficientBound
#check Projective.VerifiedAlgorithm.coefficientBound_zero
#print axioms Projective.VerifiedAlgorithm.coefficientBound_zero
#check Projective.VerifiedAlgorithm.coefficientBound_eq_ceil
#print axioms Projective.VerifiedAlgorithm.coefficientBound_eq_ceil
#check Projective.VerifiedAlgorithm.coefficientBound_of_weil
#print axioms Projective.VerifiedAlgorithm.coefficientBound_of_weil
#check Projective.VerifiedAlgorithm.coefficientPrecision
#print axioms Projective.VerifiedAlgorithm.coefficientPrecision
#check Projective.VerifiedAlgorithm.coefficientPrecision_search
#print axioms Projective.VerifiedAlgorithm.coefficientPrecision_search
#check Projective.VerifiedAlgorithm.coefficientPrecision_valid
#print axioms Projective.VerifiedAlgorithm.coefficientPrecision_valid
#check Projective.VerifiedAlgorithm.coefficientPrecision_minimal
#print axioms Projective.VerifiedAlgorithm.coefficientPrecision_minimal
#check Projective.VerifiedAlgorithm.uniformCoefficientPrecision
#print axioms Projective.VerifiedAlgorithm.uniformCoefficientPrecision
#check Projective.VerifiedAlgorithm.uniformCoefficientPrecision_empty
#print axioms Projective.VerifiedAlgorithm.uniformCoefficientPrecision_empty
#check Projective.VerifiedAlgorithm.coefficientPrecision_le_uniform
#print axioms Projective.VerifiedAlgorithm.coefficientPrecision_le_uniform
#check Projective.VerifiedAlgorithm.allCoefficientBudget
#print axioms Projective.VerifiedAlgorithm.allCoefficientBudget
#check Projective.VerifiedAlgorithm.allCoefficientBudget_rank_zero
#print axioms Projective.VerifiedAlgorithm.allCoefficientBudget_rank_zero
#check Projective.VerifiedAlgorithm.uniformCoefficientPrecision_weighted
#print axioms Projective.VerifiedAlgorithm.uniformCoefficientPrecision_weighted
#check Projective.VerifiedAlgorithm.uniformCoefficientPrecision_coeff_congr
#print axioms Projective.VerifiedAlgorithm.uniformCoefficientPrecision_coeff_congr
#check Projective.VerifiedAlgorithm.allCoefficientBudget_valid
#print axioms Projective.VerifiedAlgorithm.allCoefficientBudget_valid
#check Projective.VerifiedAlgorithm.allCoefficientBudget_constant
#print axioms Projective.VerifiedAlgorithm.allCoefficientBudget_constant
#check Projective.VerifiedAlgorithm.computedAllCoefficientBudget
#print axioms Projective.VerifiedAlgorithm.computedAllCoefficientBudget
#check Projective.VerifiedAlgorithm.computedGriffithsWeight_add_pole
#print axioms Projective.VerifiedAlgorithm.computedGriffithsWeight_add_pole
#check Projective.VerifiedAlgorithm.computedAllCoefficientBudget_valid
#print axioms Projective.VerifiedAlgorithm.computedAllCoefficientBudget_valid

#check Projective.VerifiedAlgorithm.columnCutoff
#print axioms Projective.VerifiedAlgorithm.columnCutoff
#check Projective.VerifiedAlgorithm.columnCutoff_search
#print axioms Projective.VerifiedAlgorithm.columnCutoff_search
#check Projective.VerifiedAlgorithm.columnCutoff_spec
#print axioms Projective.VerifiedAlgorithm.columnCutoff_spec
#check Projective.VerifiedAlgorithm.columnCutoff_minimal
#print axioms Projective.VerifiedAlgorithm.columnCutoff_minimal
#check Projective.VerifiedAlgorithm.columnCutoff_tail
#print axioms Projective.VerifiedAlgorithm.columnCutoff_tail
#check Projective.VerifiedAlgorithm.workingBudget
#print axioms Projective.VerifiedAlgorithm.workingBudget
#check Projective.VerifiedAlgorithm.workingBudget_eq_max
#print axioms Projective.VerifiedAlgorithm.workingBudget_eq_max
#check Projective.VerifiedAlgorithm.workingBudget_valid
#print axioms Projective.VerifiedAlgorithm.workingBudget_valid
#check Projective.VerifiedAlgorithm.workingBudget_pos
#print axioms Projective.VerifiedAlgorithm.workingBudget_pos
#check Projective.VerifiedAlgorithm.columnBudget
#print axioms Projective.VerifiedAlgorithm.columnBudget
#check Projective.VerifiedAlgorithm.computedColumnBudget
#print axioms Projective.VerifiedAlgorithm.computedColumnBudget
#check Projective.VerifiedAlgorithm.computedColumnBudget_relative_le
#print axioms Projective.VerifiedAlgorithm.computedColumnBudget_relative_le
#check Projective.VerifiedAlgorithm.computedColumnBudget_relative_of_pos
#print axioms Projective.VerifiedAlgorithm.computedColumnBudget_relative_of_pos
#check Projective.VerifiedAlgorithm.computedColumnBudget_pos
#print axioms Projective.VerifiedAlgorithm.computedColumnBudget_pos
#check Projective.VerifiedAlgorithm.computedColumnBudget_rank_zero
#print axioms Projective.VerifiedAlgorithm.computedColumnBudget_rank_zero
#check Projective.VerifiedAlgorithm.projectiveColumns_rank_zero
#print axioms Projective.VerifiedAlgorithm.projectiveColumns_rank_zero

#check Projective.VerifiedAlgorithm.finiteFrobeniusProduct
#print axioms Projective.VerifiedAlgorithm.finiteFrobeniusProduct
#check Projective.VerifiedAlgorithm.finiteFrobeniusProduct_zero
#print axioms Projective.VerifiedAlgorithm.finiteFrobeniusProduct_zero
#check Projective.VerifiedAlgorithm.finiteFrobeniusProduct_one
#print axioms Projective.VerifiedAlgorithm.finiteFrobeniusProduct_one
#check Projective.VerifiedAlgorithm.finiteFrobeniusProduct_succ
#print axioms Projective.VerifiedAlgorithm.finiteFrobeniusProduct_succ
#check Projective.VerifiedAlgorithm.finiteFrobeniusProduct_map
#print axioms Projective.VerifiedAlgorithm.finiteFrobeniusProduct_map
#check Projective.VerifiedAlgorithm.finiteFrobeniusProduct_column_divisible
#print axioms Projective.VerifiedAlgorithm.finiteFrobeniusProduct_column_divisible
#check Projective.VerifiedAlgorithm.finiteFrobeniusProduct_precision_truncated
#print axioms Projective.VerifiedAlgorithm.finiteFrobeniusProduct_precision_truncated
#check Projective.VerifiedAlgorithm.finiteFrobeniusProduct_precision
#print axioms Projective.VerifiedAlgorithm.finiteFrobeniusProduct_precision

#check Projective.VerifiedAlgorithm.homogeneousRankCheck
#print axioms Projective.VerifiedAlgorithm.homogeneousRankCheck
#check Projective.VerifiedAlgorithm.homogeneousRankCheck_iff
#print axioms Projective.VerifiedAlgorithm.homogeneousRankCheck_iff
#check Projective.VerifiedAlgorithm.homogeneous_mem_ideal_of_degree_mem
#print axioms Projective.VerifiedAlgorithm.homogeneous_mem_ideal_of_degree_mem
#check Projective.VerifiedAlgorithm.homogeneousRankCheck_decompositions
#print axioms Projective.VerifiedAlgorithm.homogeneousRankCheck_decompositions
#check Projective.VerifiedAlgorithm.controlledRankCheck
#print axioms Projective.VerifiedAlgorithm.controlledRankCheck
#check Projective.VerifiedAlgorithm.controlledRankCheck_smooth
#print axioms Projective.VerifiedAlgorithm.controlledRankCheck_smooth
#check Projective.VerifiedAlgorithm.controlledRankCheck_of_smooth
#print axioms Projective.VerifiedAlgorithm.controlledRankCheck_of_smooth
#check Projective.VerifiedAlgorithm.controlledRankCheck_univ_of_smooth
#print axioms Projective.VerifiedAlgorithm.controlledRankCheck_univ_of_smooth
#check Projective.VerifiedAlgorithm.controlledRankCheck_decompositions
#print axioms Projective.VerifiedAlgorithm.controlledRankCheck_decompositions
#check Projective.VerifiedAlgorithm.controlledSeed_residue_mem_of_macaulay
#print axioms Projective.VerifiedAlgorithm.controlledSeed_residue_mem_of_macaulay
#check Projective.VerifiedAlgorithm.projectiveColumnRankCheck
#print axioms Projective.VerifiedAlgorithm.projectiveColumnRankCheck
#check Projective.VerifiedAlgorithm.projectiveColumnsOfRank
#print axioms Projective.VerifiedAlgorithm.projectiveColumnsOfRank
#check Projective.VerifiedAlgorithm.projectiveColumnsOfRank_precision
#print axioms Projective.VerifiedAlgorithm.projectiveColumnsOfRank_precision
#check Projective.VerifiedAlgorithm.projectiveColumns_eq_none_iff
#print axioms Projective.VerifiedAlgorithm.projectiveColumns_eq_none_iff
#check Projective.VerifiedAlgorithm.projectiveColumns_some_check
#print axioms Projective.VerifiedAlgorithm.projectiveColumns_some_check
#check Projective.VerifiedAlgorithm.projectiveColumns_isSome_of_smooth
#print axioms Projective.VerifiedAlgorithm.projectiveColumns_isSome_of_smooth
#check Projective.VerifiedAlgorithm.projectiveColumns_decompositions
#print axioms Projective.VerifiedAlgorithm.projectiveColumns_decompositions

run_cmd do
  let checked := #[
    ``Projective.VerifiedAlgorithm.projectiveAlgorithm,
    ``Projective.VerifiedAlgorithm.projectiveAlgorithm_correct,
    ``Projective.VerifiedAlgorithm.projectiveAlgorithm_zeta,
    ``Projective.VerifiedAlgorithm.projectiveAlgorithm_empty,
    ``Projective.VerifiedAlgorithm.ProjectiveColumnInput.mk,
    ``Projective.VerifiedAlgorithm.controlledSeed_residue_mem,
    ``Projective.VerifiedAlgorithm.finiteProjectiveReductionMap_spec,
    ``Projective.VerifiedAlgorithm.scheduleMonomialLower_spec,
    ``Projective.VerifiedAlgorithm.projectiveSchedule_spec,
    ``Projective.VerifiedAlgorithm.projectiveSchedule_total,
    ``Projective.VerifiedAlgorithm.scheduleMonomialLower_exact,
    ``Projective.VerifiedAlgorithm.projectiveLower_exact,
    ``Projective.VerifiedAlgorithm.projectiveSchedule_factorial,
    ``Projective.VerifiedAlgorithm.exactProjectiveReduction_factorial,
    ``Projective.VerifiedAlgorithm.projectiveReduction_exact,
    ``Projective.VerifiedAlgorithm.projectiveCarried_blocks_exact,
    ``Projective.VerifiedAlgorithm.projectiveCarried_exact,
    ``Projective.VerifiedAlgorithm.finiteProjectiveCarried_source_congr,
    ``Projective.VerifiedAlgorithm.projectiveFactorial_mem,
    ``Projective.VerifiedAlgorithm.projectiveSourceError_carried,
    ``Projective.VerifiedAlgorithm.finiteProjectiveCarried_congr,
    ``Projective.VerifiedAlgorithm.projectiveCarried_rounding,
    ``Projective.VerifiedAlgorithm.projectiveCarried_precision,
    ``Projective.VerifiedAlgorithm.projectiveCarriedLift_divisible,
    ``Projective.VerifiedAlgorithm.projectiveCarried_divisible,
    ``Projective.VerifiedAlgorithm.normalizedProjectiveColumn_spec,
    ``Projective.VerifiedAlgorithm.projectiveFiniteColumn,
    ``Projective.VerifiedAlgorithm.projectiveColumns,
    ``Projective.VerifiedAlgorithm.projectiveColumnsOfRank_precision,
    ``Projective.VerifiedAlgorithm.projectiveColumns_precision,
    ``Projective.VerifiedAlgorithm.projectiveColumns_isSome_of_univ,
    ``Projective.VerifiedAlgorithm.projectiveColumns_decompositions
  ]
  for name in checked do
    let info ← getConstInfo name
    if (info.type.find? (·.isConstOf ``Projective.DifferentialForms.MacaulayCutoff)).isSome then
      throwError "{name} requires the cited Macaulay cutoff"

#check Projective.VerifiedAlgorithm.homogeneousRankCheck_iff_rank
#print axioms Projective.VerifiedAlgorithm.homogeneousRankCheck_iff_rank

#check Projective.VerifiedAlgorithm.projectiveColumnsOfRank_representative
#print axioms Projective.VerifiedAlgorithm.projectiveColumnsOfRank_representative

#check Projective.VerifiedAlgorithm.projectiveColumns_isSome_of_univ
#print axioms Projective.VerifiedAlgorithm.projectiveColumns_isSome_of_univ

#check Projective.VerifiedAlgorithm.finiteCharpolyRev
#print axioms Projective.VerifiedAlgorithm.finiteCharpolyRev
#check Projective.VerifiedAlgorithm.finiteCharpolyRev_map
#print axioms Projective.VerifiedAlgorithm.finiteCharpolyRev_map
#check Projective.VerifiedAlgorithm.finiteCharpolyRev_transition
#print axioms Projective.VerifiedAlgorithm.finiteCharpolyRev_transition
#check Projective.VerifiedAlgorithm.finiteCharpolyRev_natDegree_le
#print axioms Projective.VerifiedAlgorithm.finiteCharpolyRev_natDegree_le
#check Projective.VerifiedAlgorithm.finiteCharpolyRev_coeff_zero
#print axioms Projective.VerifiedAlgorithm.finiteCharpolyRev_coeff_zero
#check Projective.VerifiedAlgorithm.finiteCharpolyRev_isEmpty
#print axioms Projective.VerifiedAlgorithm.finiteCharpolyRev_isEmpty
#check Projective.VerifiedAlgorithm.finiteCharpolyRev_precision
#print axioms Projective.VerifiedAlgorithm.finiteCharpolyRev_precision

#check Projective.VerifiedAlgorithm.finiteCharpolyRev_quotient
#print axioms Projective.VerifiedAlgorithm.finiteCharpolyRev_quotient

#check Projective.VerifiedAlgorithm.decodeIntegerResidue
#print axioms Projective.VerifiedAlgorithm.decodeIntegerResidue
#check Projective.VerifiedAlgorithm.decodeIntegerResidue_search
#print axioms Projective.VerifiedAlgorithm.decodeIntegerResidue_search
#check Projective.VerifiedAlgorithm.decodeIntegerResidue_spec
#print axioms Projective.VerifiedAlgorithm.decodeIntegerResidue_spec
#check Projective.VerifiedAlgorithm.decodeIntegerResidue_eq_emod
#print axioms Projective.VerifiedAlgorithm.decodeIntegerResidue_eq_emod
#check Projective.VerifiedAlgorithm.decodeIntegerResidue_default
#print axioms Projective.VerifiedAlgorithm.decodeIntegerResidue_default
#check Projective.VerifiedAlgorithm.decodeIntegerResidue_zero_precision
#print axioms Projective.VerifiedAlgorithm.decodeIntegerResidue_zero_precision
#check Projective.VerifiedAlgorithm.decodeIntegerResidue_coeff
#print axioms Projective.VerifiedAlgorithm.decodeIntegerResidue_coeff

#check Projective.VerifiedAlgorithm.reconstructCoefficients
#print axioms Projective.VerifiedAlgorithm.reconstructCoefficients
#check Projective.VerifiedAlgorithm.reconstructCoefficients_coeff
#print axioms Projective.VerifiedAlgorithm.reconstructCoefficients_coeff
#check Projective.VerifiedAlgorithm.reconstructCoefficients_coeff_eq
#print axioms Projective.VerifiedAlgorithm.reconstructCoefficients_coeff_eq
#check Projective.VerifiedAlgorithm.reconstructAllCoefficients
#print axioms Projective.VerifiedAlgorithm.reconstructAllCoefficients
#check Projective.VerifiedAlgorithm.reconstructAllCoefficients_eq
#print axioms Projective.VerifiedAlgorithm.reconstructAllCoefficients_eq
#check Projective.VerifiedAlgorithm.reconstructAllCoefficients_zero
#print axioms Projective.VerifiedAlgorithm.reconstructAllCoefficients_zero

#check Projective.VerifiedAlgorithm.projectiveAlgorithm
#check (Projective.VerifiedAlgorithm.projectiveAlgorithm :
  (C : Projective.VerifiedAlgorithm.CoefficientInput) →
    Projective.VerifiedAlgorithm.ProjectiveInput C → Option (Polynomial Int))
#print axioms Projective.VerifiedAlgorithm.projectiveAlgorithm
#check Projective.VerifiedAlgorithm.projectiveAlgorithm_eq_none_iff
#print axioms Projective.VerifiedAlgorithm.projectiveAlgorithm_eq_none_iff
#check Projective.VerifiedAlgorithm.projectiveAlgorithm_some_check
#print axioms Projective.VerifiedAlgorithm.projectiveAlgorithm_some_check
#check Projective.VerifiedAlgorithm.projectiveAlgorithm_complete
#print axioms Projective.VerifiedAlgorithm.projectiveAlgorithm_complete
#check Projective.VerifiedAlgorithm.projectiveAlgorithm_correct
#print axioms Projective.VerifiedAlgorithm.projectiveAlgorithm_correct
#check Projective.VerifiedAlgorithm.projectiveAlgorithm_zeta
#print axioms Projective.VerifiedAlgorithm.projectiveAlgorithm_zeta
#check Projective.VerifiedAlgorithm.projectiveAlgorithm_empty
#print axioms Projective.VerifiedAlgorithm.projectiveAlgorithm_empty

run_cmd do
  let env ← getEnv
  let roots := #[
    ``Projective.VerifiedAlgorithm.projectiveAlgorithm_correct,
    ``Projective.VerifiedAlgorithm.projectiveAlgorithm_zeta
  ]
  let forbidden := ``Projective.DifferentialForms.MacaulayCutoff
  let found ← liftIO do
    let mut pending := roots
    let mut seen : NameSet := {}
    let mut found := false
    while !pending.isEmpty && !found do
      let name := pending.back!
      pending := pending.pop
      if seen.contains name then continue
      seen := seen.insert name
      if name == forbidden then
        found := true
      else if let some info := env.checked.get.find? name then
        pending := pending ++ info.type.getUsedConstants
        if let some value := info.value? (allowOpaque := true) then
          pending := pending ++ value.getUsedConstants
    pure found
  if found then
    throwError "Projective correctness depends on the cited Macaulay cutoff"

#check Projective.VerifiedAlgorithm.projectiveAlgorithmRank
#print axioms Projective.VerifiedAlgorithm.projectiveAlgorithmRank
#check Projective.VerifiedAlgorithm.projectiveCoordinateSets
#print axioms Projective.VerifiedAlgorithm.projectiveCoordinateSets
#check Projective.VerifiedAlgorithm.mem_projectiveCoordinateSets
#print axioms Projective.VerifiedAlgorithm.mem_projectiveCoordinateSets
#check Projective.VerifiedAlgorithm.projectiveCoordinateCheck
#print axioms Projective.VerifiedAlgorithm.projectiveCoordinateCheck
#check Projective.VerifiedAlgorithm.projectiveSelectedCoordinates
#print axioms Projective.VerifiedAlgorithm.projectiveSelectedCoordinates
#check Projective.VerifiedAlgorithm.ProjectiveAlgorithmScope
#print axioms Projective.VerifiedAlgorithm.ProjectiveAlgorithmScope
#check Projective.VerifiedAlgorithm.projectiveAlgorithmScope_of_degree_gt
#print axioms Projective.VerifiedAlgorithm.projectiveAlgorithmScope_of_degree_gt
#check Projective.VerifiedAlgorithm.projectiveSelectedCoordinates_valid
#print axioms Projective.VerifiedAlgorithm.projectiveSelectedCoordinates_valid
#check Projective.VerifiedAlgorithm.projectiveSelectedInput
#print axioms Projective.VerifiedAlgorithm.projectiveSelectedInput
#check Projective.VerifiedAlgorithm.projectiveAlgorithmRelative
#print axioms Projective.VerifiedAlgorithm.projectiveAlgorithmRelative
#check Projective.VerifiedAlgorithm.projectiveAlgorithmStorage
#print axioms Projective.VerifiedAlgorithm.projectiveAlgorithmStorage
#check Projective.VerifiedAlgorithm.projectiveAlgorithmMatrix
#print axioms Projective.VerifiedAlgorithm.projectiveAlgorithmMatrix
#check Projective.VerifiedAlgorithm.projectiveAlgorithmResidue
#print axioms Projective.VerifiedAlgorithm.projectiveAlgorithmResidue
#check Projective.VerifiedAlgorithm.ProjectiveAlgorithmCohomology
#print axioms Projective.VerifiedAlgorithm.ProjectiveAlgorithmCohomology
#check Projective.VerifiedAlgorithm.projectiveExactMatrix
#print axioms Projective.VerifiedAlgorithm.projectiveExactMatrix
#check Projective.VerifiedAlgorithm.ProjectiveFrobeniusComparison.mk
#print axioms Projective.VerifiedAlgorithm.ProjectiveFrobeniusComparison.mk
#check Projective.VerifiedAlgorithm.projectiveTarget
#print axioms Projective.VerifiedAlgorithm.projectiveTarget
#check Projective.VerifiedAlgorithm.ProjectiveAlgorithmPoint
#print axioms Projective.VerifiedAlgorithm.ProjectiveAlgorithmPoint
#check Projective.VerifiedAlgorithm.projectiveAlgorithmPoint_finite
#print axioms Projective.VerifiedAlgorithm.projectiveAlgorithmPoint_finite
#check Projective.VerifiedAlgorithm.ProjectiveAlgorithmZetaFunction
#print axioms Projective.VerifiedAlgorithm.ProjectiveAlgorithmZetaFunction
#check Projective.VerifiedAlgorithm.projectiveTateDenominator
#print axioms Projective.VerifiedAlgorithm.projectiveTateDenominator

#check Projective.VerifiedAlgorithm.ProjectiveIntegralWeilBound
#print axioms Projective.VerifiedAlgorithm.ProjectiveIntegralWeilBound

