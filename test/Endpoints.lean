import PoleReduction.Algorithm.VerifiedToricAlgorithm
import PoleReduction.Algorithm.ToricZetaFactors
import PoleReduction.Algorithm.VerifiedToricPolynomial
import PoleReduction.Algorithm.SelectedToricMatrix
import PoleReduction.Algorithm.ToricAlgorithmBudget
import PoleReduction.Algorithm.CompactStableCoordinates
import PoleReduction.Algorithm.CompactLatticeExtraction
import PoleReduction.Algorithm.CompactResidueComparison
import PoleReduction.Algorithm.VerifiedToricColumns
import PoleReduction.Algorithm.FiniteToricSparseSum
import PoleReduction.Algorithm.ToricFrobeniusSeries
import PoleReduction.Algorithm.ToricReductionInterpretation
import PoleReduction.Algorithm.ToricReductionSchedule
import PoleReduction.Algorithm.ComputedToricBasis
import PoleReduction.Algorithm.ToricRankCheck
import PoleReduction.Algorithm.ToricKoszulTransfer
import PoleReduction.Algorithm.LaurentFrobeniusExpansion
import PoleReduction.Algorithm.FiniteToricReductionMaps
import PoleReduction.Algorithm.ToricMonomialDecomposition
import PoleReduction.Algorithm.VerifiedProjectiveAlgorithm
import PoleReduction.Algorithm.AllCoefficientReconstruction
import PoleReduction.Algorithm.IntegerResidueDecoding
import PoleReduction.Algorithm.FiniteDeterminant
import PoleReduction.Algorithm.FiniteFrobeniusProduct
import PoleReduction.Algorithm.FiniteCutoffs
import PoleReduction.Algorithm.AllCoefficientBudget
import PoleReduction.Algorithm.ToricOpenPresentation
import PoleReduction.Algorithm.ToricOutputContract
import PoleReduction.Algorithm.ComputedToricComplements
import PoleReduction.Algorithm.ToricKoszulComplex
import PoleReduction.Algorithm.LaurentCoefficientMatrices
import PoleReduction.Algorithm.LaurentEnumeration
import PoleReduction.Algorithm.ToricLiftSpecialization
import PoleReduction.Algorithm.ToricInput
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
  let info ← getConstInfo ``Projective.VerifiedAlgorithm.ToricZetaFan.mk
  let dependencies := info.type.getUsedConstants
  if dependencies.contains ``Projective.VerifiedAlgorithm.ToricFanValidity then
    throwError "The toric zeta fan constructor requires lattice-wide validity proofs"
  for name in #[``Projective.VerifiedAlgorithm.ToricFanCertificate,
    ``Projective.VerifiedAlgorithm.toricFanCertificateCheck] do
    unless dependencies.contains name do
      throwError "The toric zeta fan constructor omits its finite certificate check: {name}"

run_cmd do
  let compact := #[``Projective.VerifiedAlgorithm.ToricOutputContract,
    ``Projective.VerifiedAlgorithm.CompactPResidueComparison,
    ``Projective.VerifiedAlgorithm.ToricCompactComparison,
    ``Projective.VerifiedAlgorithm.ToricZetaFan,
    ``Projective.VerifiedAlgorithm.ToricFanCohomology]
  let completeness := #[``Projective.VerifiedAlgorithm.ToricKoszulExactness,
    ``Projective.VerifiedAlgorithm.ToricMacaulayVanishing]
  for name in #[``Projective.VerifiedAlgorithm.LaurentInteriorFrobeniusComparison.mk,
    ``Projective.VerifiedAlgorithm.checkedToricAlgorithm,
    ``Projective.VerifiedAlgorithm.checkedToricAlgorithm_correct,
    ``Projective.VerifiedAlgorithm.checkedToricAlgorithm_complete] do
    let info ← getConstInfo name
    for dependency in info.type.getUsedConstants.toList do
      if compact.contains dependency then
        throwError "The intrinsic toric API requires a compact comparison: {name}"
      if name != ``Projective.VerifiedAlgorithm.checkedToricAlgorithm_complete &&
          completeness.contains dependency then
        throwError "The checked toric computation requires completeness: {name}"

run_cmd do
  let env ← getEnv
  let forbidden := #[``Fintype.equivFin, ``Trunc.out, ``Quot.out]
  let mut pending := [
    ``Projective.VerifiedAlgorithm.checkedToricAlgorithm,
    ``Projective.VerifiedAlgorithm.toricRemainingFactors,
    ``Projective.VerifiedAlgorithm.toricAlgorithm,
    ``Projective.VerifiedAlgorithm.selectedToricMatrix,
    ``Projective.VerifiedAlgorithm.toricCoefficientBudget,
    ``Projective.VerifiedAlgorithm.toricRelativeBudget,
    ``Projective.VerifiedAlgorithm.toricAlgorithmBudget,
    ``Projective.VerifiedAlgorithm.compactCoefficientFrobenius,
    ``Projective.VerifiedAlgorithm.compactCoordinates,
    ``Projective.VerifiedAlgorithm.compactCoordinateEquiv,
    ``Projective.VerifiedAlgorithm.compactCohomologyBasis,
    ``Projective.VerifiedAlgorithm.compactSourceCoordinates,
    ``Projective.VerifiedAlgorithm.compactSourcePole,
    ``Projective.VerifiedAlgorithm.compactSourceNumerator,
    ``Projective.VerifiedAlgorithm.compactNormalizedMatrix,
    ``Projective.VerifiedAlgorithm.compactRank,
    ``Projective.VerifiedAlgorithm.compactMinorPrecision,
    ``Projective.VerifiedAlgorithm.compactMinorIndices,
    ``Projective.VerifiedAlgorithm.compactExtractionMatrix,
    ``Projective.VerifiedAlgorithm.compactFiniteExtractionMatrix,
    ``Projective.VerifiedAlgorithm.compactExtraction,
    ``Projective.VerifiedAlgorithm.compactInteriorMatrix,
    ``Projective.VerifiedAlgorithm.toricOpenColumns,
    ``Projective.VerifiedAlgorithm.finiteLaurentFrobeniusLift,
    ``Projective.VerifiedAlgorithm.finiteToricSparseNumerator,
    ``Projective.VerifiedAlgorithm.finiteToricSparseSupported,
    ``Projective.VerifiedAlgorithm.finiteToricSparseLift,
    ``Projective.VerifiedAlgorithm.toricRankCheck,
    ``Projective.VerifiedAlgorithm.toricSchedule,
    ``Projective.VerifiedAlgorithm.toricReduction,
    ``Projective.VerifiedAlgorithm.finiteToricCarried]
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if seen.contains name then continue
    seen := seen.insert name
    if forbidden.contains name then
      throwError "The toric computation depends on coordinate choice: {name}"
    if let some (.defnInfo info) := env.find? name then
      pending := info.value.getUsedConstants.toList ++ pending

run_cmd do
  let endpoints := #[
    ``Projective.VerifiedAlgorithm.compactLaurentComparison,
    ``Projective.VerifiedAlgorithm.interiorOpenLattice_stable,
    ``Projective.VerifiedAlgorithm.interiorLattice_stable,
    ``Projective.VerifiedAlgorithm.interiorNormalizedPFrobenius_semilinear,
    ``Projective.VerifiedAlgorithm.interiorNormalizedMatrix,
    ``Projective.VerifiedAlgorithm.interiorNormalizedMatrix_action,
    ``Projective.VerifiedAlgorithm.interiorNormalizedMatrix_integral,
    ``Projective.VerifiedAlgorithm.interiorScaling_coeff,
    ``Projective.VerifiedAlgorithm.interiorNormalization_loss,
    ``Projective.VerifiedAlgorithm.interiorToricMatrix,
    ``Projective.VerifiedAlgorithm.interiorToricMatrix_precision,
    ``Projective.VerifiedAlgorithm.interiorToricMatrix_column_precision,
    ``Projective.VerifiedAlgorithm.interiorToricProduct_precision,
    ``Projective.VerifiedAlgorithm.interiorToricProduct_determinant,
    ``Projective.VerifiedAlgorithm.toricInteriorAlgorithmBudget_loss,
    ``Projective.VerifiedAlgorithm.interiorToricPolynomial,
    ``Projective.VerifiedAlgorithm.interiorToricPolynomial_degree,
    ``Projective.VerifiedAlgorithm.interiorToricPolynomial_correct,
    ``Projective.VerifiedAlgorithm.checkedToricAlgorithm_comparison_independent,
    ``Projective.VerifiedAlgorithm.checkedToricAlgorithm_some_check,
    ``Projective.VerifiedAlgorithm.checkedToricAlgorithm_some_eq,
    ``Projective.VerifiedAlgorithm.LaurentInteriorFrobeniusComparison,
    ``Projective.VerifiedAlgorithm.interiorNormalizedPFrobenius,
    ``Projective.VerifiedAlgorithm.checkedToricAlgorithm,
    ``Projective.VerifiedAlgorithm.checkedToricAlgorithm_eq_none_iff,
    ``Projective.VerifiedAlgorithm.checkedToricAlgorithm_correct,
    ``Projective.VerifiedAlgorithm.checkedToricAlgorithm_complete,
    ``Projective.VerifiedAlgorithm.checkedToricAlgorithm_zeta,
    ``Projective.VerifiedAlgorithm.toricAlgorithm_zeta,
    ``Projective.VerifiedAlgorithm.toricAlgorithm_endToEnd,
    ``Projective.VerifiedAlgorithm.ToricZetaFan,
    ``Projective.VerifiedAlgorithm.toricFanCertificateCheck,
    ``Projective.VerifiedAlgorithm.toricFanCertificateCheck_inter,
    ``Projective.VerifiedAlgorithm.toricFanCertificateCheck_complete,
    ``Projective.VerifiedAlgorithm.toricFanCertificateCheck_normal_cones,
    ``Projective.VerifiedAlgorithm.toricFanCertificateCheck_sound,
    ``Projective.VerifiedAlgorithm.toricFanFaces,
    ``Projective.VerifiedAlgorithm.toricFanHPolynomial,
    ``Projective.VerifiedAlgorithm.toricFanBetti,
    ``Projective.VerifiedAlgorithm.toricInheritedRank,
    ``Projective.VerifiedAlgorithm.ToricFanCohomology,
    ``Projective.VerifiedAlgorithm.toricInheritedRank_spec,
    ``Projective.VerifiedAlgorithm.toricRemainingFactors,
    ``Projective.VerifiedAlgorithm.toricRemainingFactors_spec,
    ``Projective.VerifiedAlgorithm.toricAlgorithm,
    ``Projective.VerifiedAlgorithm.toricAlgorithm_correct,
    ``Projective.VerifiedAlgorithm.toricAlgorithm_degree,
    ``Projective.VerifiedAlgorithm.wittFactor_unit,
    ``Projective.VerifiedAlgorithm.selectedToricMatrix,
    ``Projective.VerifiedAlgorithm.selectedToricMatrix_precision,
    ``Projective.VerifiedAlgorithm.selectedToricMatrix_column_precision,
    ``Projective.VerifiedAlgorithm.selectedToricProduct_precision,
    ``Projective.VerifiedAlgorithm.selectedToricProduct_determinant,
    ``Projective.VerifiedAlgorithm.toricCoefficientBudget,
    ``Projective.VerifiedAlgorithm.toricRelativeBudget,
    ``Projective.VerifiedAlgorithm.toricAlgorithmBudget,
    ``Projective.VerifiedAlgorithm.toricCoefficientBound,
    ``Projective.VerifiedAlgorithm.toricAlgorithmBudget_loss,
    ``Projective.VerifiedAlgorithm.toricAlgorithmBudget_valid,
    ``Projective.VerifiedAlgorithm.compactCoefficientFrobenius,
    ``Projective.VerifiedAlgorithm.compactCoefficientFrobenius_map,
    ``Projective.VerifiedAlgorithm.compactCoordinates,
    ``Projective.VerifiedAlgorithm.compactCoordinates_synthesis,
    ``Projective.VerifiedAlgorithm.compactSynthesis_coordinates,
    ``Projective.VerifiedAlgorithm.compactCoordinateEquiv,
    ``Projective.VerifiedAlgorithm.compactCohomologyBasis,
    ``Projective.VerifiedAlgorithm.compactCohomologyBasis_apply,
    ``Projective.VerifiedAlgorithm.compactCoordinates_basis,
    ``Projective.VerifiedAlgorithm.compactSynthesis_sum,
    ``Projective.VerifiedAlgorithm.compactSourceCoordinates,
    ``Projective.VerifiedAlgorithm.compactSourceExponent,
    ``Projective.VerifiedAlgorithm.compactSourcePole,
    ``Projective.VerifiedAlgorithm.compactSourceNumerator,
    ``Projective.VerifiedAlgorithm.compactSourcePole_bound,
    ``Projective.VerifiedAlgorithm.compactSourceCoordinates_spec,
    ``Projective.VerifiedAlgorithm.compactSourceCoordinates_bound,
    ``Projective.VerifiedAlgorithm.compactSourceCoordinates_frobenius_bound,
    ``Projective.VerifiedAlgorithm.compactCoordinates_integral_iff,
    ``Projective.VerifiedAlgorithm.compactCohomologyBasis_mem,
    ``Projective.VerifiedAlgorithm.compactOpenLattice_stable,
    ``Projective.VerifiedAlgorithm.compactLattice_stable,
    ``Projective.VerifiedAlgorithm.compactNormalizedPFrobenius_semilinear,
    ``Projective.VerifiedAlgorithm.compactNormalizedMatrix,
    ``Projective.VerifiedAlgorithm.compactNormalizedMatrix_spec,
    ``Projective.VerifiedAlgorithm.compactNormalizedMatrix_action,
    ``Projective.VerifiedAlgorithm.compactColumnWeight,
    ``Projective.VerifiedAlgorithm.compactNormalizedMatrix_integral,
    ``Projective.VerifiedAlgorithm.compactScalingExponent,
    ``Projective.VerifiedAlgorithm.compactScaling_coeff,
    ``Projective.VerifiedAlgorithm.compactNormalization_loss,
    ``Projective.VerifiedAlgorithm.compactResidueExtraction_bound,
    ``Projective.VerifiedAlgorithm.CompactInteriorIndex,
    ``Projective.VerifiedAlgorithm.compactInteriorColumns,
    ``Projective.VerifiedAlgorithm.compactInteriorColumns_map,
    ``Projective.VerifiedAlgorithm.compactRank,
    ``Projective.VerifiedAlgorithm.CompactInteriorComparison,
    ``Projective.VerifiedAlgorithm.compactMinorPrecision,
    ``Projective.VerifiedAlgorithm.compactMinorIndices,
    ``Projective.VerifiedAlgorithm.compactMinorExponent,
    ``Projective.VerifiedAlgorithm.compactMinor_certificate,
    ``Projective.VerifiedAlgorithm.compactExtractionMatrix,
    ``Projective.VerifiedAlgorithm.compactExtractionMatrix_rows,
    ``Projective.VerifiedAlgorithm.compactExtractionMatrix_integral,
    ``Projective.VerifiedAlgorithm.compactFiniteExtractionMatrix,
    ``Projective.VerifiedAlgorithm.compactFiniteExtractionMatrix_spec,
    ``Projective.VerifiedAlgorithm.compactExtraction,
    ``Projective.VerifiedAlgorithm.compactExtraction_identity,
    ``Projective.VerifiedAlgorithm.compactSynthesis,
    ``Projective.VerifiedAlgorithm.compactIntegralSynthesis,
    ``Projective.VerifiedAlgorithm.compactLattice,
    ``Projective.VerifiedAlgorithm.compactLattice_eq_intersection,
    ``Projective.VerifiedAlgorithm.compactExtractionExponent,
    ``Projective.VerifiedAlgorithm.compactExtraction_bound,
    ``Projective.VerifiedAlgorithm.compactLatticeComparison,
    ``Projective.VerifiedAlgorithm.compactLattice_clears,
    ``Projective.VerifiedAlgorithm.compactExtraction_error,
    ``Projective.VerifiedAlgorithm.compactResidueLattice,
    ``Projective.VerifiedAlgorithm.compactResidueExtraction,
    ``Projective.VerifiedAlgorithm.compactResidueExtraction_identity,
    ``Projective.VerifiedAlgorithm.compactInteriorCharZero,
    ``Projective.VerifiedAlgorithm.compactInteriorWittModule,
    ``Projective.VerifiedAlgorithm.compactInteriorScalarTower,
    ``Projective.VerifiedAlgorithm.compactInteriorForms,
    ``Projective.VerifiedAlgorithm.compactInteriorClass,
    ``Projective.VerifiedAlgorithm.compactInteriorSpace,
    ``Projective.VerifiedAlgorithm.compactInteriorSpace_eq,
    ``Projective.VerifiedAlgorithm.compactInteriorRelations,
    ``Projective.VerifiedAlgorithm.compactInteriorClass_ker,
    ``Projective.VerifiedAlgorithm.CompactInteriorQuotient,
    ``Projective.VerifiedAlgorithm.compactInteriorQuotientEquiv,
    ``Projective.VerifiedAlgorithm.compactInteriorQuotientEquiv_mk,
    ``Projective.VerifiedAlgorithm.compactInterior_boundary,
    ``Projective.VerifiedAlgorithm.compactInteriorPoleMap,
    ``Projective.VerifiedAlgorithm.compactInteriorPoleMap_apply,
    ``Projective.VerifiedAlgorithm.compactInteriorPoleMap_mem,
    ``Projective.VerifiedAlgorithm.compactInteriorSpace_span,
    ``Projective.VerifiedAlgorithm.compactInteriorNumerator,
    ``Projective.VerifiedAlgorithm.compactInteriorMatrix,
    ``Projective.VerifiedAlgorithm.compactInteriorMatrix_eq_toMatrix,
    ``Projective.VerifiedAlgorithm.compactInteriorMatrix_spec,
    ``Projective.VerifiedAlgorithm.compactInteriorMatrix_kernel,
    ``Projective.VerifiedAlgorithm.CompactPrimitiveCohomology,
    ``Projective.VerifiedAlgorithm.compactPrimitiveFrobenius,
    ``Projective.VerifiedAlgorithm.compactResidueEquiv,
    ``Projective.VerifiedAlgorithm.compactResidue_kernel,
    ``Projective.VerifiedAlgorithm.compactResidue_surjective,
    ``Projective.VerifiedAlgorithm.compactQuotientResidueEquiv,
    ``Projective.VerifiedAlgorithm.compactResiduePoleMap,
    ``Projective.VerifiedAlgorithm.compactResiduePoleMap_kernel,
    ``Projective.VerifiedAlgorithm.compactResidueMatrix,
    ``Projective.VerifiedAlgorithm.compactResidueMatrix_spec,
    ``Projective.VerifiedAlgorithm.compactResidueEquiv_residue,
    ``Projective.VerifiedAlgorithm.compactResidue_qFrobenius,
    ``Projective.VerifiedAlgorithm.CompactPResidueComparison,
    ``Projective.VerifiedAlgorithm.compactResidue_frobenius_class,
    ``Projective.VerifiedAlgorithm.compactNormalizedPFrobenius_mem,
    ``Projective.VerifiedAlgorithm.compactNormalizedPFrobenius,
    ``Projective.VerifiedAlgorithm.compactResidue_frobenius,
    ``Projective.VerifiedAlgorithm.toricDenominator,
    ``Projective.VerifiedAlgorithm.toricTerminalFactorial_isUnit,
    ``Projective.VerifiedAlgorithm.toricDenominator_mul,
    ``Projective.VerifiedAlgorithm.toricDenominator_valuation,
    ``Projective.VerifiedAlgorithm.toricIntegralTerminalCoordinates,
    ``Projective.VerifiedAlgorithm.toricIntegralTerminalCoordinates_map,
    ``Projective.VerifiedAlgorithm.toricIntegralCoordinateClass,
    ``Projective.VerifiedAlgorithm.toricIntegralTerminalCoordinates_spec,
    ``Projective.VerifiedAlgorithm.toricFiniteTerminalMatrix,
    ``Projective.VerifiedAlgorithm.toricColumnSource,
    ``Projective.VerifiedAlgorithm.toricFiniteColumnSource,
    ``Projective.VerifiedAlgorithm.toricFiniteColumnSource_volume,
    ``Projective.VerifiedAlgorithm.toricColumnBlocks,
    ``Projective.VerifiedAlgorithm.toricColumnCarriedLift,
    ``Projective.VerifiedAlgorithm.toricColumnCarriedVector,
    ``Projective.VerifiedAlgorithm.toricColumnCarriedVector_truncate,
    ``Projective.VerifiedAlgorithm.toricColumnCarriedLift_spec,
    ``Projective.VerifiedAlgorithm.toricColumnCarried_rounding,
    ``Projective.VerifiedAlgorithm.toricColumnSource_regroup,
    ``Projective.VerifiedAlgorithm.toricColumnCarried_precision,
    ``Projective.VerifiedAlgorithm.toricColumnCarried_normalization,
    ``Projective.VerifiedAlgorithm.toricColumnCarriedLift_divisible,
    ``Projective.VerifiedAlgorithm.toricColumnCarried_divisible,
    ``Projective.VerifiedAlgorithm.toricFiniteColumn,
    ``Projective.VerifiedAlgorithm.toricFiniteColumn_precision,
    ``Projective.VerifiedAlgorithm.ToricColumnBudget,
    ``Projective.VerifiedAlgorithm.ToricPositiveIndex,
    ``Projective.VerifiedAlgorithm.toricBasisColumnSource,
    ``Projective.VerifiedAlgorithm.ToricOpenColumnData,
    ``Projective.VerifiedAlgorithm.toricOpenColumns,
    ``Projective.VerifiedAlgorithm.toricOpenColumns_precision,
    ``Projective.VerifiedAlgorithm.toricOpenColumns_ambient,
    ``Projective.VerifiedAlgorithm.toricOpenColumns_ambient_spec,
    ``Projective.VerifiedAlgorithm.toricOpenColumns_frobenius_independent,
    ``Projective.VerifiedAlgorithm.finiteLaurentFrobeniusLift,
    ``Projective.VerifiedAlgorithm.finiteLaurentFrobeniusLift_truncate,
    ``Projective.VerifiedAlgorithm.finiteToricSparseNumerator,
    ``Projective.VerifiedAlgorithm.finiteToricSparseNumerator_spec,
    ``Projective.VerifiedAlgorithm.finiteToricSparseSupported,
    ``Projective.VerifiedAlgorithm.finiteToricSparseLift,
    ``Projective.VerifiedAlgorithm.finiteToricSparseNumerator_sub_divisible,
    ``Projective.VerifiedAlgorithm.finiteToricSparseNumerator_congr,
    ``Projective.VerifiedAlgorithm.finiteToricSparse_support,
    ``Projective.VerifiedAlgorithm.toricSourceLattice_top,
    ``Projective.VerifiedAlgorithm.toricSourceLattice_clears,
    ``Projective.VerifiedAlgorithm.toricFrobeniusTerm,
    ``Projective.VerifiedAlgorithm.toricFrobeniusTerm_mem,
    ``Projective.VerifiedAlgorithm.LaurentDworkComparison,
    ``Projective.VerifiedAlgorithm.toricFrobeniusSeries,
    ``Projective.VerifiedAlgorithm.toricFrobenius_expansion,
    ``Projective.VerifiedAlgorithm.toricFrobenius_divisible,
    ``Projective.VerifiedAlgorithm.toricFrobenius_tail,
    ``Projective.VerifiedAlgorithm.toricFrobenius_ambient,
    ``Projective.VerifiedAlgorithm.exactToricReduction,
    ``Projective.VerifiedAlgorithm.exactToricReduction_pole,
    ``Projective.VerifiedAlgorithm.toricScheduleMultiplier_factorial,
    ``Projective.VerifiedAlgorithm.toricReduction,
    ``Projective.VerifiedAlgorithm.toricReduction_exact,
    ``Projective.VerifiedAlgorithm.toricReduction_coordinates,
    ``Projective.VerifiedAlgorithm.toricMoveOutputWith_rounding,
    ``Projective.VerifiedAlgorithm.toricSchedule_rounding,
    ``Projective.VerifiedAlgorithm.finiteToricCarried,
    ``Projective.VerifiedAlgorithm.toricCarriedBlockClass,
    ``Projective.VerifiedAlgorithm.toricCarriedClass,
    ``Projective.VerifiedAlgorithm.finiteToricCarried_pole,
    ``Projective.VerifiedAlgorithm.finiteToricCarried_truncate,
    ``Projective.VerifiedAlgorithm.toricNumerator_sub_divisible,
    ``Projective.VerifiedAlgorithm.toricNumerator_congr,
    ``Projective.VerifiedAlgorithm.toricSchedule_rounding_class,
    ``Projective.VerifiedAlgorithm.toricTerminal_divisor_isUnit,
    ``Projective.VerifiedAlgorithm.toricTerminal_division_congr,
    ``Projective.VerifiedAlgorithm.toricCarriedMultiplier_cast,
    ``Projective.VerifiedAlgorithm.toricCarried_weight,
    ``Projective.VerifiedAlgorithm.toricReductionMultiplier_mem,
    ``Projective.VerifiedAlgorithm.toricSourceLattice,
    ``Projective.VerifiedAlgorithm.toricSourceLattice_congr,
    ``Projective.VerifiedAlgorithm.toricSourceError_carried,
    ``Projective.VerifiedAlgorithm.toricCarried_blocks_exact,
    ``Projective.VerifiedAlgorithm.finiteToricCarried_source_congr,
    ``Projective.VerifiedAlgorithm.finiteToricCarried_congr,
    ``Projective.VerifiedAlgorithm.finiteToricCarried_lift_independent,
    ``Projective.VerifiedAlgorithm.toricCoordinateClass,
    ``Projective.VerifiedAlgorithm.toricRemainderVector,
    ``Projective.VerifiedAlgorithm.toricRemainderVector_spec,
    ``Projective.VerifiedAlgorithm.toricTerminalDerivative,
    ``Projective.VerifiedAlgorithm.toricTerminalCoordinates,
    ``Projective.VerifiedAlgorithm.toricTerminalCoordinates_spec,
    ``Projective.VerifiedAlgorithm.toricTerminalCoordinates_pole,
    ``Projective.VerifiedAlgorithm.toricCoordinateClass_coordinates,
    ``Projective.VerifiedAlgorithm.toricMoveFactors,
    ``Projective.VerifiedAlgorithm.toricMoveFactors_spec,
    ``Projective.VerifiedAlgorithm.ToricReductionMatrices,
    ``Projective.VerifiedAlgorithm.toricMoveSeed,
    ``Projective.VerifiedAlgorithm.toricMoveOutputWith,
    ``Projective.VerifiedAlgorithm.toricMonomialLowerWith,
    ``Projective.VerifiedAlgorithm.toricLowerWith,
    ``Projective.VerifiedAlgorithm.exactToricMatrices,
    ``Projective.VerifiedAlgorithm.toricMoveOutput,
    ``Projective.VerifiedAlgorithm.toricMonomialLower,
    ``Projective.VerifiedAlgorithm.toricLower,
    ``Projective.VerifiedAlgorithm.toricMonomialLower_spec,
    ``Projective.VerifiedAlgorithm.toricLower_spec,
    ``Projective.VerifiedAlgorithm.ToricTransition,
    ``Projective.VerifiedAlgorithm.toricScheduleWith,
    ``Projective.VerifiedAlgorithm.toricScheduleTerminal,
    ``Projective.VerifiedAlgorithm.IsToricSchedule,
    ``Projective.VerifiedAlgorithm.toricScheduleWith_chain,
    ``Projective.VerifiedAlgorithm.toricScheduleWith_length,
    ``Projective.VerifiedAlgorithm.IsToricSchedule_terminal,
    ``Projective.VerifiedAlgorithm.ToricTransitionAdmissible,
    ``Projective.VerifiedAlgorithm.IsToricSchedule_admissible,
    ``Projective.VerifiedAlgorithm.mapToricNumerator,
    ``Projective.VerifiedAlgorithm.mapToricNumerator_synthesis,
    ``Projective.VerifiedAlgorithm.toricMoveOutputWith_map,
    ``Projective.VerifiedAlgorithm.toricLowerWith_map,
    ``Projective.VerifiedAlgorithm.toricSchedule,
    ``Projective.VerifiedAlgorithm.exactToricSchedule,
    ``Projective.VerifiedAlgorithm.truncateToricTerminal,
    ``Projective.VerifiedAlgorithm.toricSchedule_truncate,
    ``Projective.VerifiedAlgorithm.toricScheduleMultiplier,
    ``Projective.VerifiedAlgorithm.IsToricSchedule_class,
    ``Projective.VerifiedAlgorithm.toricNumeratorRepresentative,
    ``Projective.VerifiedAlgorithm.toricNumeratorRepresentative_spec,
    ``Projective.VerifiedAlgorithm.ToricScheduleSpec,
    ``Projective.VerifiedAlgorithm.toricSchedule_spec,
    ``Projective.VerifiedAlgorithm.toricTopNumerator,
    ``Projective.VerifiedAlgorithm.toricTopNumerator_equation,
    ``Projective.VerifiedAlgorithm.toricTopNumerator_supported,
    ``Projective.VerifiedAlgorithm.toricTopNumerator_class,
    ``Projective.VerifiedAlgorithm.ComputedToricIndex,
    ``Projective.VerifiedAlgorithm.computedToricPole,
    ``Projective.VerifiedAlgorithm.computedToricComplementEquiv,
    ``Projective.VerifiedAlgorithm.computedToricComplementBasis,
    ``Projective.VerifiedAlgorithm.computedToricComplementBasis_numerator,
    ``Projective.VerifiedAlgorithm.computedToricNumerator,
    ``Projective.VerifiedAlgorithm.computedToricPresentationBasis,
    ``Projective.VerifiedAlgorithm.computedToricComplementBasis_coordinates,
    ``Projective.VerifiedAlgorithm.computedToricSplitCoordinates,
    ``Projective.VerifiedAlgorithm.computedToricSplitCoordinates_pole,
    ``Projective.VerifiedAlgorithm.computedToricSplitCoordinates_sum,
    ``Projective.VerifiedAlgorithm.computedToricNumerator_supported,
    ``Projective.VerifiedAlgorithm.computedToricPole_le,
    ``Projective.VerifiedAlgorithm.computedToricSplit,
    ``Projective.VerifiedAlgorithm.computedToricCohomologyBasis,
    ``Projective.VerifiedAlgorithm.computedToricCohomologyBasis_represents,
    ``Projective.VerifiedAlgorithm.computedToricBasis,
    ``Projective.VerifiedAlgorithm.computedToricBasis_ambient_coordinates,
    ``Projective.VerifiedAlgorithm.computedToricBasis_spec,
    ``Projective.VerifiedAlgorithm.toricOpenLattice,
    ``Projective.VerifiedAlgorithm.toricOpenLattice_eq_boundedPole,
    ``Projective.VerifiedAlgorithm.computedToricCoordinates,
    ``Projective.VerifiedAlgorithm.laurentFrobeniusLift,
    ``Projective.VerifiedAlgorithm.laurentFrobeniusLift_single,
    ``Projective.VerifiedAlgorithm.laurentFrobeniusCorrection,
    ``Projective.VerifiedAlgorithm.laurentFrobeniusCorrection_coeff,
    ``Projective.VerifiedAlgorithm.laurentFrobeniusCorrection_mul,
    ``Projective.VerifiedAlgorithm.laurentFrobeniusLift_supported,
    ``Projective.VerifiedAlgorithm.laurentFrobeniusCorrection_spec,
    ``Projective.VerifiedAlgorithm.laurentFrobeniusTermNumerator,
    ``Projective.VerifiedAlgorithm.laurentFrobeniusSparseNumerator,
    ``Projective.VerifiedAlgorithm.laurentFrobeniusTermNumerator_supported,
    ``Projective.VerifiedAlgorithm.laurentFrobeniusSparseNumerator_supported,
    ``Projective.VerifiedAlgorithm.laurentFrobeniusTermNumerator_divisible,
    ``Projective.VerifiedAlgorithm.laurentFrobenius_regroup,

    ``Projective.VerifiedAlgorithm.laurentReductionClass_integral,
    ``Projective.VerifiedAlgorithm.ToricWindow,
    ``Projective.VerifiedAlgorithm.toricWindowIndex,
    ``Projective.VerifiedAlgorithm.toricWindowIndex_val,
    ``Projective.VerifiedAlgorithm.toricSplittingComponent,
    ``Projective.VerifiedAlgorithm.exactToricSplittingComponent,
    ``Projective.VerifiedAlgorithm.finiteToricSplittingComponent,
    ``Projective.VerifiedAlgorithm.exactToricSplittingComponent_spec,
    ``Projective.VerifiedAlgorithm.exactToricReductionMap,
    ``Projective.VerifiedAlgorithm.finiteToricReductionMap,
    ``Projective.VerifiedAlgorithm.toricSplittingComponent_map,
    ``Projective.VerifiedAlgorithm.finiteToricSplittingComponent_truncate,
    ``Projective.VerifiedAlgorithm.finiteToricSplittingComponent_spec,
    ``Projective.VerifiedAlgorithm.finiteToricReductionMap_truncate,
    ``Projective.VerifiedAlgorithm.exactToricReductionMap_apply,
    ``Projective.VerifiedAlgorithm.finiteToricReductionMap_apply,
    ``Projective.VerifiedAlgorithm.toricStoredNumerator_supported,
    ``Projective.VerifiedAlgorithm.exactToricReductionMap_numerator,
    ``Projective.VerifiedAlgorithm.toricReductionTranslated,
    ``Projective.VerifiedAlgorithm.laurentReductionClass,
    ``Projective.VerifiedAlgorithm.laurentReductionClass_presentation,
    ``Projective.VerifiedAlgorithm.finiteToricReductionMap_spec,
    ``Projective.VerifiedAlgorithm.laurentMonomials_search_bound,
    ``Projective.VerifiedAlgorithm.laurentMonomials_add,
    ``Projective.VerifiedAlgorithm.laurentMonomials_sum,
    ``Projective.VerifiedAlgorithm.normalMonomialPeel_exists,
    ``Projective.VerifiedAlgorithm.normalMonomialPeel,
    ``Projective.VerifiedAlgorithm.normalMonomialPeel_spec,
    ``Projective.VerifiedAlgorithm.normalMonomialDecomposition,
    ``Projective.VerifiedAlgorithm.normalMonomialDecomposition_spec,
    ``Projective.VerifiedAlgorithm.normalMonomialDecomposition_fits,
    ``Projective.VerifiedAlgorithm.normalMonomialDecomposition_translate,
    ``Projective.VerifiedAlgorithm.normalMonomialDecomposition_progress,
    ``Projective.VerifiedAlgorithm.normalMonomialDecomposition_dilations,
    ``Projective.VerifiedAlgorithm.normalMonomialDecomposition_lowPole,
    ``Projective.VerifiedAlgorithm.normalMonomialDecomposition_degree_one,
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

    ``Projective.VerifiedAlgorithm.toricComplementSymbol_bijective,
    ``Projective.VerifiedAlgorithm.toricComplementSymbol,
    ``Projective.VerifiedAlgorithm.toricComplementClass_symbol_injective,
    ``Projective.VerifiedAlgorithm.ToricFilteredComparison,
    ``Projective.VerifiedAlgorithm.toricPoleRelations,
    ``Projective.VerifiedAlgorithm.toricPoleFiltration,
    ``Projective.VerifiedAlgorithm.toricSupportedClass,
    ``Projective.VerifiedAlgorithm.toricNumeratorClass,
    ``Projective.VerifiedAlgorithm.toricNumeratorClass_one,
    ``Projective.VerifiedAlgorithm.toricNumeratorClass_mul_equation,
    ``Projective.VerifiedAlgorithm.toricNumeratorClass_logarithmicReduction,
    ``Projective.VerifiedAlgorithm.toricComplementClass,
    ``Projective.VerifiedAlgorithm.toricComplementClass_tmul,
    ``Projective.VerifiedAlgorithm.ToricOpenPresentationSpace,
    ``Projective.VerifiedAlgorithm.toricOpenPresentation_ambient,
    ``Projective.VerifiedAlgorithm.toricOpenPresentation_complement,
    ``Projective.VerifiedAlgorithm.toricNumeratorClass_degree_one,
    ``Projective.VerifiedAlgorithm.toricNumeratorClass_higher_degree,
    ``Projective.VerifiedAlgorithm.toricOpenPresentation_lowPole,
    ``Projective.VerifiedAlgorithm.toricOpenPresentation,
    ``Projective.VerifiedAlgorithm.toricOpenPresentation_bijective,
    ``Projective.VerifiedAlgorithm.toricWittFrobenius_iterate,
    ``Projective.VerifiedAlgorithm.toricQSubstitution,
    ``Projective.VerifiedAlgorithm.toricDworkTerm,
    ``Projective.VerifiedAlgorithm.toricPoleLattice,
    ``Projective.VerifiedAlgorithm.ToricDworkComparison,
    ``Projective.VerifiedAlgorithm.toricDworkComparison_pole_unique,
    ``Projective.VerifiedAlgorithm.toricDworkComparison_interior_unique,
    ``Projective.VerifiedAlgorithm.toricProjectiveMonomialMap,
    ``Projective.VerifiedAlgorithm.ToricCompactPoint,
    ``Projective.VerifiedAlgorithm.toricCompactPoint_finite,
    ``Projective.VerifiedAlgorithm.toricCompactPointCount,
    ``Projective.VerifiedAlgorithm.ToricZetaFunction,
    ``Projective.VerifiedAlgorithm.toricTopEquation,
    ``Projective.VerifiedAlgorithm.ToricOpenCohomology,
    ``Projective.VerifiedAlgorithm.toricReciprocalDeterminant_toMatrix,
    ``Projective.VerifiedAlgorithm.toricInteriorSpace,
    ``Projective.VerifiedAlgorithm.toricInteriorClass_mem,
    ``Projective.VerifiedAlgorithm.toricNormalizedFrobenius,
    ``Projective.VerifiedAlgorithm.toricReciprocalDeterminant,
    ``Projective.VerifiedAlgorithm.toricCompactInheritedFactor,
    ``Projective.VerifiedAlgorithm.ToricCompactComparison,
    ``Projective.VerifiedAlgorithm.ToricOutputContract,
    ``Projective.VerifiedAlgorithm.toricTarget_bound,
    ``Projective.VerifiedAlgorithm.toricRelationMatrix_map,
    ``Projective.VerifiedAlgorithm.ToricKoszulIndex,
    ``Projective.VerifiedAlgorithm.toricKoszulIndexFintype,
    ``Projective.VerifiedAlgorithm.toricKoszulDifferential,
    ``Projective.VerifiedAlgorithm.toricKoszulDifferential_mul,
    ``Projective.VerifiedAlgorithm.toricKoszulDifferential_mul_toricLift,
    ``Projective.VerifiedAlgorithm.ToricKoszulExactness,
    ``Projective.VerifiedAlgorithm.wittMatrix_rank_residue_le_fraction,
    ``Projective.VerifiedAlgorithm.matrix_exact_iff_rank_add,
    ``Projective.VerifiedAlgorithm.wittMatrix_exact_fraction_of_residue,
    ``Projective.VerifiedAlgorithm.toricKoszulDifferential_map,
    ``Projective.VerifiedAlgorithm.toricKoszulExactness_transfer,
    ``Projective.VerifiedAlgorithm.toricExteriorFaces,
    ``Projective.VerifiedAlgorithm.toricExteriorEnumeration,
    ``Projective.VerifiedAlgorithm.toricKoszulEnumeration,
    ``Projective.VerifiedAlgorithm.orderedMatrixRank,
    ``Projective.VerifiedAlgorithm.orderedMatrixRank_eq_rank,
    ``Projective.VerifiedAlgorithm.toricRankCheck,
    ``Projective.VerifiedAlgorithm.toricRankCheck_iff,
    ``Projective.VerifiedAlgorithm.toricRankCheck_exact,
    ``Projective.VerifiedAlgorithm.toricRankCheck_exact_fraction,
    ``Projective.VerifiedAlgorithm.checkedToricSplitting,
    ``Projective.VerifiedAlgorithm.checkedToricSplitting_eq_some_iff,
    ``Projective.VerifiedAlgorithm.checkedToricSplitting_isSome_iff,
    ``Projective.VerifiedAlgorithm.checkedToricSplitting_eq_none_iff,
    ``Projective.VerifiedAlgorithm.toricRankCheck_complete,
    ``Projective.VerifiedAlgorithm.checkedToricSplitting_complete,
    ``Projective.VerifiedAlgorithm.toricKoszul_hilbert,
    ``Projective.VerifiedAlgorithm.toricRelationQuotient_field_finrank,
    ``Projective.VerifiedAlgorithm.toricRelationQuotient_free_finrank,
    ``Projective.VerifiedAlgorithm.toricRelationSpace,
    ``Projective.VerifiedAlgorithm.mem_toricRelationSpace_iff,
    ``Projective.VerifiedAlgorithm.computedToricComplement_finite,
    ``Projective.VerifiedAlgorithm.computedToricComplements_higher_degree,
    ``Projective.VerifiedAlgorithm.toricSupportedQuotient_free_finrank,
    ``Projective.VerifiedAlgorithm.computedToricComplements_spec,
    ``Projective.VerifiedAlgorithm.ToricMacaulayVanishing,
    ``Projective.VerifiedAlgorithm.computedToricTerminalRemainder_zero,
    ``Projective.VerifiedAlgorithm.computedToricDecomposition_degree_one,
    ``Projective.VerifiedAlgorithm.computedToricComplements_degree_one,
    ``Projective.VerifiedAlgorithm.computedToricSplitting_identities,
    ``Projective.VerifiedAlgorithm.computedToricSplitting_transition,
    ``Projective.VerifiedAlgorithm.toricGeneratorColumnIndex,
    ``Projective.VerifiedAlgorithm.toricRelationMatrix,
    ``Projective.VerifiedAlgorithm.toricRelationMatrix_apply,
    ``Projective.VerifiedAlgorithm.ToricComplementRows,
    ``Projective.VerifiedAlgorithm.computedToricComplements,
    ``Projective.VerifiedAlgorithm.computedToricComplementColumns,
    ``Projective.VerifiedAlgorithm.computedToricRemainderCoordinates,
    ``Projective.VerifiedAlgorithm.computedToricRemainder,
    ``Projective.VerifiedAlgorithm.computedToricDivisionCoefficients,
    ``Projective.VerifiedAlgorithm.computedToricDivisionCoefficients_supported,
    ``Projective.VerifiedAlgorithm.computedToricDecomposition,
    ``Projective.VerifiedAlgorithm.computedToricComplement_free,
    ``Projective.VerifiedAlgorithm.computedToricSplitting,
    ``Projective.VerifiedAlgorithm.computedToricSplitting_eq_truncate,

    ``Projective.VerifiedAlgorithm.logDeriv_eq_logarithmicDerivative,
    ``Projective.VerifiedAlgorithm.laurentGenerator,
    ``Projective.VerifiedAlgorithm.laurentGeneratorMatrix,
    ``Projective.VerifiedAlgorithm.laurentGeneratorNumerator,
    ``Projective.VerifiedAlgorithm.laurentGeneratorNumerator_supported,
    ``Projective.VerifiedAlgorithm.laurentGeneratorMatrix_spec,
    ``Projective.VerifiedAlgorithm.laurentGeneratorMatrix_degree_one,
    ``Projective.VerifiedAlgorithm.laurentGeneratorMatrix_higher_degree,
    ``Projective.VerifiedAlgorithm.laurentGeneratorMatrix_map,
    ``Projective.VerifiedAlgorithm.laurentGeneratorMatrix_mulVec_map,
    ``Projective.VerifiedAlgorithm.laurentGeneratorMatrix_truncate,
    ``Projective.VerifiedAlgorithm.laurentGeneratorMatrix_witt_truncate,
    ``Projective.VerifiedAlgorithm.laurentGeneratorMatrix_transition,

    ``Projective.VerifiedAlgorithm.laurentBox,
    ``Projective.VerifiedAlgorithm.laurentInequalities,
    ``Projective.VerifiedAlgorithm.laurentMonomials,
    ``Projective.VerifiedAlgorithm.laurentMonomials_nodup,
    ``Projective.VerifiedAlgorithm.laurentMonomials_ordered,
    ``Projective.VerifiedAlgorithm.laurentDilation_inequalities,
    ``Projective.VerifiedAlgorithm.laurentBox_complete,
    ``Projective.VerifiedAlgorithm.laurentMonomials_complete,
    ``Projective.VerifiedAlgorithm.interiorInequalities,
    ``Projective.VerifiedAlgorithm.interiorMonomials,
    ``Projective.VerifiedAlgorithm.interiorMonomials_nodup,
    ``Projective.VerifiedAlgorithm.interiorMonomials_ordered,
    ``Projective.VerifiedAlgorithm.interiorMonomials_complete,
    ``Projective.VerifiedAlgorithm.laurentMonomials_zero,
    ``Projective.VerifiedAlgorithm.supportedNumeratorSpace,
    ``Projective.VerifiedAlgorithm.mem_supportedNumeratorSpace,
    ``Projective.VerifiedAlgorithm.one_mem_supportedNumeratorSpace,
    ``Projective.VerifiedAlgorithm.supportedSynthesis,
    ``Projective.VerifiedAlgorithm.supportedSynthesis_coeff,
    ``Projective.VerifiedAlgorithm.supportedCoordinates,
    ``Projective.VerifiedAlgorithm.supportedCoordinates_coeff,
    ``Projective.VerifiedAlgorithm.supportedCoordinates_symm_apply,

    ``Projective.VerifiedAlgorithm.ToricInput,
    ``Projective.VerifiedAlgorithm.toricLift,
    ``Projective.VerifiedAlgorithm.toricLift_residue,
    ``Projective.VerifiedAlgorithm.toricLift_support,
    ``Projective.VerifiedAlgorithm.toricLift_newton,
    ``Projective.VerifiedAlgorithm.toricLift_initialForm_residue,
    ``Projective.VerifiedAlgorithm.toricLift_logDeriv_residue,
    ``Projective.VerifiedAlgorithm.toricLift_specialFiber,
    ``Projective.VerifiedAlgorithm.toricLift_faceNondegenerate_of_genericFiber,
    ``Projective.VerifiedAlgorithm.toricLift_faceNondegenerate,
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
  let endpoints := endpoints ++ #[
    `Projective.VerifiedAlgorithm.orderedFunctions,
    `Projective.VerifiedAlgorithm.mem_orderedFunctions,
    `Projective.VerifiedAlgorithm.finiteMatrixRank,
    `Projective.VerifiedAlgorithm.CompactGenericField,
    `Projective.VerifiedAlgorithm.compactGenericEquation,
    `Projective.VerifiedAlgorithm.minorList,
    `Projective.VerifiedAlgorithm.minorSearch,
    `Projective.VerifiedAlgorithm.minorSearch_none,
    `Projective.VerifiedAlgorithm.exists_minor,
    `Projective.VerifiedAlgorithm.minorSearch_exists,
    `Projective.VerifiedAlgorithm.minorPrecision,
    `Projective.VerifiedAlgorithm.selectedMinor,
    `Projective.VerifiedAlgorithm.selectedMinor_spec,
    `Projective.VerifiedAlgorithm.wittRatio_integral,
    `Projective.VerifiedAlgorithm.truncatedMultiple,
    `Projective.VerifiedAlgorithm.finiteDetRatio,
    `Projective.VerifiedAlgorithm.finiteDetRatio_spec,
    `Projective.VerifiedAlgorithm.saturatedMatrix,
    `Projective.VerifiedAlgorithm.saturatedMatrix_eq,
    `Projective.VerifiedAlgorithm.minor_map_det,
    `Projective.VerifiedAlgorithm.saturatedMatrix_rows,
    `Projective.VerifiedAlgorithm.saturatedMatrix_range_le,
    `Projective.VerifiedAlgorithm.saturatedMatrix_rank,
    `Projective.VerifiedAlgorithm.saturatedMatrix_range,
    `Projective.VerifiedAlgorithm.saturatedMatrix_retract,
    `Projective.VerifiedAlgorithm.saturatedMatrix_entry,
    `Projective.VerifiedAlgorithm.saturatedMatrix_integral,
    `Projective.VerifiedAlgorithm.compactRowOrder,
    `Projective.VerifiedAlgorithm.compactColumnOrder,
    `Projective.VerifiedAlgorithm.compactRowOrder_complete,
    `Projective.VerifiedAlgorithm.compactColumnOrder_complete,
    `Projective.VerifiedAlgorithm.compactCoordinates_class,
    `Projective.VerifiedAlgorithm.compactCoordinateClass_injective,
    `Projective.VerifiedAlgorithm.compactInteriorColumns_rank,
    `Projective.VerifiedAlgorithm.compactMinor_spec,
    `Projective.VerifiedAlgorithm.compactMinor_det_ne_zero,
    `Projective.VerifiedAlgorithm.compactMatrix_class_mem,
    `Projective.VerifiedAlgorithm.compactClass_mem_open,
    `Projective.VerifiedAlgorithm.compactCoordinates_integral,
    `Projective.VerifiedAlgorithm.compactExtraction_mem,
    `Projective.VerifiedAlgorithm.compactLattice_mem_open
  ].map (mkPrivateNameCore `PoleReduction.Algorithm.CompactLatticeExtraction)
  let endpoints := endpoints ++ #[
    `Projective.VerifiedAlgorithm.compactSourceDet_nonzero,
    `Projective.VerifiedAlgorithm.compactSourceDet_clears,
    `Projective.VerifiedAlgorithm.scaledFrobeniusProduct,
    `Projective.VerifiedAlgorithm.scaledCharpolyRev
  ].map (mkPrivateNameCore `PoleReduction.Algorithm.CompactStableCoordinates)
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

#check Projective.VerifiedAlgorithm.ToricInput
#print axioms Projective.VerifiedAlgorithm.ToricInput
#check Projective.VerifiedAlgorithm.toricLift
#print axioms Projective.VerifiedAlgorithm.toricLift
#check Projective.VerifiedAlgorithm.toricLift_residue
#print axioms Projective.VerifiedAlgorithm.toricLift_residue
#check Projective.VerifiedAlgorithm.toricLift_support
#print axioms Projective.VerifiedAlgorithm.toricLift_support
#check Projective.VerifiedAlgorithm.toricLift_newton
#print axioms Projective.VerifiedAlgorithm.toricLift_newton
#check Projective.VerifiedAlgorithm.toricLift_initialForm_residue
#print axioms Projective.VerifiedAlgorithm.toricLift_initialForm_residue
#check Projective.VerifiedAlgorithm.toricLift_logDeriv_residue
#print axioms Projective.VerifiedAlgorithm.toricLift_logDeriv_residue
#check Projective.VerifiedAlgorithm.toricLift_specialFiber
#print axioms Projective.VerifiedAlgorithm.toricLift_specialFiber
#check Projective.VerifiedAlgorithm.toricLift_faceNondegenerate_of_genericFiber
#print axioms Projective.VerifiedAlgorithm.toricLift_faceNondegenerate_of_genericFiber

#check Projective.VerifiedAlgorithm.laurentBox
#print axioms Projective.VerifiedAlgorithm.laurentBox
#check Projective.VerifiedAlgorithm.laurentInequalities
#print axioms Projective.VerifiedAlgorithm.laurentInequalities
#check Projective.VerifiedAlgorithm.laurentMonomials
#print axioms Projective.VerifiedAlgorithm.laurentMonomials
#check Projective.VerifiedAlgorithm.laurentMonomials_nodup
#print axioms Projective.VerifiedAlgorithm.laurentMonomials_nodup
#check Projective.VerifiedAlgorithm.laurentMonomials_ordered
#print axioms Projective.VerifiedAlgorithm.laurentMonomials_ordered
#check Projective.VerifiedAlgorithm.laurentDilation_inequalities
#print axioms Projective.VerifiedAlgorithm.laurentDilation_inequalities
#check Projective.VerifiedAlgorithm.laurentBox_complete
#print axioms Projective.VerifiedAlgorithm.laurentBox_complete
#check Projective.VerifiedAlgorithm.laurentMonomials_complete
#print axioms Projective.VerifiedAlgorithm.laurentMonomials_complete
#check Projective.VerifiedAlgorithm.interiorInequalities
#print axioms Projective.VerifiedAlgorithm.interiorInequalities
#check Projective.VerifiedAlgorithm.interiorMonomials
#print axioms Projective.VerifiedAlgorithm.interiorMonomials
#check Projective.VerifiedAlgorithm.interiorMonomials_nodup
#print axioms Projective.VerifiedAlgorithm.interiorMonomials_nodup
#check Projective.VerifiedAlgorithm.interiorMonomials_ordered
#print axioms Projective.VerifiedAlgorithm.interiorMonomials_ordered
#check Projective.VerifiedAlgorithm.interiorMonomials_complete
#print axioms Projective.VerifiedAlgorithm.interiorMonomials_complete
#check Projective.VerifiedAlgorithm.laurentMonomials_zero
#print axioms Projective.VerifiedAlgorithm.laurentMonomials_zero
#check Projective.VerifiedAlgorithm.supportedNumeratorSpace
#print axioms Projective.VerifiedAlgorithm.supportedNumeratorSpace
#check Projective.VerifiedAlgorithm.mem_supportedNumeratorSpace
#print axioms Projective.VerifiedAlgorithm.mem_supportedNumeratorSpace
#check Projective.VerifiedAlgorithm.one_mem_supportedNumeratorSpace
#print axioms Projective.VerifiedAlgorithm.one_mem_supportedNumeratorSpace
#check Projective.VerifiedAlgorithm.supportedSynthesis
#print axioms Projective.VerifiedAlgorithm.supportedSynthesis
#check Projective.VerifiedAlgorithm.supportedSynthesis_coeff
#print axioms Projective.VerifiedAlgorithm.supportedSynthesis_coeff
#check Projective.VerifiedAlgorithm.supportedCoordinates
#print axioms Projective.VerifiedAlgorithm.supportedCoordinates
#check Projective.VerifiedAlgorithm.supportedCoordinates_coeff
#print axioms Projective.VerifiedAlgorithm.supportedCoordinates_coeff
#check Projective.VerifiedAlgorithm.supportedCoordinates_symm_apply
#print axioms Projective.VerifiedAlgorithm.supportedCoordinates_symm_apply

#check Projective.VerifiedAlgorithm.logDeriv_eq_logarithmicDerivative
#print axioms Projective.VerifiedAlgorithm.logDeriv_eq_logarithmicDerivative
#check Projective.VerifiedAlgorithm.laurentGenerator
#print axioms Projective.VerifiedAlgorithm.laurentGenerator
#check Projective.VerifiedAlgorithm.laurentGeneratorMatrix
#print axioms Projective.VerifiedAlgorithm.laurentGeneratorMatrix
#check Projective.VerifiedAlgorithm.laurentGeneratorNumerator
#print axioms Projective.VerifiedAlgorithm.laurentGeneratorNumerator
#check Projective.VerifiedAlgorithm.laurentGeneratorNumerator_supported
#print axioms Projective.VerifiedAlgorithm.laurentGeneratorNumerator_supported
#check Projective.VerifiedAlgorithm.laurentGeneratorMatrix_spec
#print axioms Projective.VerifiedAlgorithm.laurentGeneratorMatrix_spec
#check Projective.VerifiedAlgorithm.laurentGeneratorMatrix_degree_one
#print axioms Projective.VerifiedAlgorithm.laurentGeneratorMatrix_degree_one
#check Projective.VerifiedAlgorithm.laurentGeneratorMatrix_higher_degree
#print axioms Projective.VerifiedAlgorithm.laurentGeneratorMatrix_higher_degree
#check Projective.VerifiedAlgorithm.laurentGeneratorMatrix_map
#print axioms Projective.VerifiedAlgorithm.laurentGeneratorMatrix_map
#check Projective.VerifiedAlgorithm.laurentGeneratorMatrix_mulVec_map
#print axioms Projective.VerifiedAlgorithm.laurentGeneratorMatrix_mulVec_map
#check Projective.VerifiedAlgorithm.laurentGeneratorMatrix_truncate
#print axioms Projective.VerifiedAlgorithm.laurentGeneratorMatrix_truncate
#check Projective.VerifiedAlgorithm.laurentGeneratorMatrix_witt_truncate
#print axioms Projective.VerifiedAlgorithm.laurentGeneratorMatrix_witt_truncate
#check Projective.VerifiedAlgorithm.laurentGeneratorMatrix_transition
#print axioms Projective.VerifiedAlgorithm.laurentGeneratorMatrix_transition

#check Projective.VerifiedAlgorithm.toricGeneratorColumnIndex
#print axioms Projective.VerifiedAlgorithm.toricGeneratorColumnIndex
#check Projective.VerifiedAlgorithm.toricRelationMatrix
#print axioms Projective.VerifiedAlgorithm.toricRelationMatrix
#check Projective.VerifiedAlgorithm.toricRelationMatrix_apply
#print axioms Projective.VerifiedAlgorithm.toricRelationMatrix_apply
#check Projective.VerifiedAlgorithm.ToricComplementRows
#print axioms Projective.VerifiedAlgorithm.ToricComplementRows
#check Projective.VerifiedAlgorithm.computedToricComplements
#print axioms Projective.VerifiedAlgorithm.computedToricComplements
#check Projective.VerifiedAlgorithm.computedToricComplementColumns
#print axioms Projective.VerifiedAlgorithm.computedToricComplementColumns
#check Projective.VerifiedAlgorithm.computedToricRemainderCoordinates
#print axioms Projective.VerifiedAlgorithm.computedToricRemainderCoordinates
#check Projective.VerifiedAlgorithm.computedToricRemainder
#print axioms Projective.VerifiedAlgorithm.computedToricRemainder
#check Projective.VerifiedAlgorithm.computedToricDivisionCoefficients
#print axioms Projective.VerifiedAlgorithm.computedToricDivisionCoefficients
#check Projective.VerifiedAlgorithm.computedToricDivisionCoefficients_supported
#print axioms Projective.VerifiedAlgorithm.computedToricDivisionCoefficients_supported
#check Projective.VerifiedAlgorithm.computedToricDecomposition
#print axioms Projective.VerifiedAlgorithm.computedToricDecomposition
#check Projective.VerifiedAlgorithm.computedToricComplement_free
#print axioms Projective.VerifiedAlgorithm.computedToricComplement_free
#check Projective.VerifiedAlgorithm.computedToricSplitting
#print axioms Projective.VerifiedAlgorithm.computedToricSplitting
#check Projective.VerifiedAlgorithm.computedToricSplitting_eq_truncate
#print axioms Projective.VerifiedAlgorithm.computedToricSplitting_eq_truncate
#check Projective.VerifiedAlgorithm.computedToricDecomposition_degree_one
#print axioms Projective.VerifiedAlgorithm.computedToricDecomposition_degree_one
#check Projective.VerifiedAlgorithm.computedToricComplements_degree_one
#print axioms Projective.VerifiedAlgorithm.computedToricComplements_degree_one
#check Projective.VerifiedAlgorithm.computedToricSplitting_identities
#print axioms Projective.VerifiedAlgorithm.computedToricSplitting_identities
#check Projective.VerifiedAlgorithm.computedToricSplitting_transition
#print axioms Projective.VerifiedAlgorithm.computedToricSplitting_transition
#check Projective.VerifiedAlgorithm.ToricMacaulayVanishing
#print axioms Projective.VerifiedAlgorithm.ToricMacaulayVanishing
#check Projective.VerifiedAlgorithm.computedToricTerminalRemainder_zero
#print axioms Projective.VerifiedAlgorithm.computedToricTerminalRemainder_zero

#check Projective.VerifiedAlgorithm.toricRelationMatrix_map
#print axioms Projective.VerifiedAlgorithm.toricRelationMatrix_map
#check Projective.VerifiedAlgorithm.ToricKoszulIndex
#print axioms Projective.VerifiedAlgorithm.ToricKoszulIndex
#check Projective.VerifiedAlgorithm.toricKoszulIndexFintype
#print axioms Projective.VerifiedAlgorithm.toricKoszulIndexFintype
#check Projective.VerifiedAlgorithm.toricKoszulDifferential
#print axioms Projective.VerifiedAlgorithm.toricKoszulDifferential
#check Projective.VerifiedAlgorithm.toricKoszulDifferential_mul
#print axioms Projective.VerifiedAlgorithm.toricKoszulDifferential_mul
#check Projective.VerifiedAlgorithm.toricKoszulDifferential_mul_toricLift
#print axioms Projective.VerifiedAlgorithm.toricKoszulDifferential_mul_toricLift
#check Projective.VerifiedAlgorithm.ToricKoszulExactness
#print axioms Projective.VerifiedAlgorithm.ToricKoszulExactness
#check Projective.VerifiedAlgorithm.toricKoszul_hilbert
#print axioms Projective.VerifiedAlgorithm.toricKoszul_hilbert
#check Projective.VerifiedAlgorithm.toricRelationQuotient_field_finrank
#print axioms Projective.VerifiedAlgorithm.toricRelationQuotient_field_finrank
#check Projective.VerifiedAlgorithm.toricRelationQuotient_free_finrank
#print axioms Projective.VerifiedAlgorithm.toricRelationQuotient_free_finrank
#check Projective.VerifiedAlgorithm.toricRelationSpace
#print axioms Projective.VerifiedAlgorithm.toricRelationSpace
#check Projective.VerifiedAlgorithm.mem_toricRelationSpace_iff
#print axioms Projective.VerifiedAlgorithm.mem_toricRelationSpace_iff
#check Projective.VerifiedAlgorithm.computedToricComplement_finite
#print axioms Projective.VerifiedAlgorithm.computedToricComplement_finite
#check Projective.VerifiedAlgorithm.computedToricComplements_higher_degree
#print axioms Projective.VerifiedAlgorithm.computedToricComplements_higher_degree
#check Projective.VerifiedAlgorithm.toricSupportedQuotient_free_finrank
#print axioms Projective.VerifiedAlgorithm.toricSupportedQuotient_free_finrank
#check Projective.VerifiedAlgorithm.computedToricComplements_spec
#print axioms Projective.VerifiedAlgorithm.computedToricComplements_spec

#check Projective.VerifiedAlgorithm.toricLift_faceNondegenerate
#print axioms Projective.VerifiedAlgorithm.toricLift_faceNondegenerate
#check Projective.ToricChart.reduction_of_weighted_sum_eq_zero
#print axioms Projective.ToricChart.reduction_of_weighted_sum_eq_zero
#check Projective.ToricChart.exists_faceSupport_refinement
#print axioms Projective.ToricChart.exists_faceSupport_refinement
#check Projective.ToricChart.reduction_of_laurent_sum_eq_zero
#print axioms Projective.ToricChart.reduction_of_laurent_sum_eq_zero

#check Projective.VerifiedAlgorithm.toricInteriorSpace
#print axioms Projective.VerifiedAlgorithm.toricInteriorSpace
#check Projective.VerifiedAlgorithm.toricInteriorClass_mem
#print axioms Projective.VerifiedAlgorithm.toricInteriorClass_mem
#check Projective.VerifiedAlgorithm.toricNormalizedFrobenius
#print axioms Projective.VerifiedAlgorithm.toricNormalizedFrobenius
#check Projective.VerifiedAlgorithm.toricReciprocalDeterminant
#print axioms Projective.VerifiedAlgorithm.toricReciprocalDeterminant
#check Projective.VerifiedAlgorithm.toricCompactInheritedFactor
#print axioms Projective.VerifiedAlgorithm.toricCompactInheritedFactor
#check Projective.VerifiedAlgorithm.ToricCompactComparison
#print axioms Projective.VerifiedAlgorithm.ToricCompactComparison
#check Projective.VerifiedAlgorithm.ToricOutputContract
#print axioms Projective.VerifiedAlgorithm.ToricOutputContract
#check Projective.VerifiedAlgorithm.toricTarget_bound
#print axioms Projective.VerifiedAlgorithm.toricTarget_bound

#check Projective.VerifiedAlgorithm.toricTopEquation
#print axioms Projective.VerifiedAlgorithm.toricTopEquation
#check Projective.VerifiedAlgorithm.ToricOpenCohomology
#print axioms Projective.VerifiedAlgorithm.ToricOpenCohomology
#check Projective.VerifiedAlgorithm.toricReciprocalDeterminant_toMatrix
#print axioms Projective.VerifiedAlgorithm.toricReciprocalDeterminant_toMatrix

#check Projective.VerifiedAlgorithm.toricWittFrobenius_iterate
#print axioms Projective.VerifiedAlgorithm.toricWittFrobenius_iterate
#check Projective.VerifiedAlgorithm.toricQSubstitution
#print axioms Projective.VerifiedAlgorithm.toricQSubstitution
#check Projective.VerifiedAlgorithm.toricDworkTerm
#print axioms Projective.VerifiedAlgorithm.toricDworkTerm
#check Projective.VerifiedAlgorithm.toricPoleLattice
#print axioms Projective.VerifiedAlgorithm.toricPoleLattice
#check Projective.VerifiedAlgorithm.ToricDworkComparison
#print axioms Projective.VerifiedAlgorithm.ToricDworkComparison
#check Projective.VerifiedAlgorithm.toricDworkComparison_pole_unique
#print axioms Projective.VerifiedAlgorithm.toricDworkComparison_pole_unique
#check Projective.VerifiedAlgorithm.toricDworkComparison_interior_unique
#print axioms Projective.VerifiedAlgorithm.toricDworkComparison_interior_unique
#check Projective.VerifiedAlgorithm.toricProjectiveMonomialMap
#print axioms Projective.VerifiedAlgorithm.toricProjectiveMonomialMap
#check Projective.VerifiedAlgorithm.ToricCompactPoint
#print axioms Projective.VerifiedAlgorithm.ToricCompactPoint
#check Projective.VerifiedAlgorithm.toricCompactPoint_finite
#print axioms Projective.VerifiedAlgorithm.toricCompactPoint_finite
#check Projective.VerifiedAlgorithm.toricCompactPointCount
#print axioms Projective.VerifiedAlgorithm.toricCompactPointCount
#check Projective.VerifiedAlgorithm.ToricZetaFunction
#print axioms Projective.VerifiedAlgorithm.ToricZetaFunction

#check Projective.VerifiedAlgorithm.toricOpenPresentation
#print axioms Projective.VerifiedAlgorithm.toricOpenPresentation

#check Projective.VerifiedAlgorithm.toricNumeratorClass
#print axioms Projective.VerifiedAlgorithm.toricNumeratorClass

#check Projective.VerifiedAlgorithm.toricNumeratorClass_one
#print axioms Projective.VerifiedAlgorithm.toricNumeratorClass_one

#check Projective.VerifiedAlgorithm.toricNumeratorClass_mul_equation
#print axioms Projective.VerifiedAlgorithm.toricNumeratorClass_mul_equation

#check Projective.VerifiedAlgorithm.toricNumeratorClass_logarithmicReduction
#print axioms Projective.VerifiedAlgorithm.toricNumeratorClass_logarithmicReduction

#check Projective.VerifiedAlgorithm.toricComplementClass
#print axioms Projective.VerifiedAlgorithm.toricComplementClass

#check Projective.VerifiedAlgorithm.toricComplementClass_tmul
#print axioms Projective.VerifiedAlgorithm.toricComplementClass_tmul

#check Projective.VerifiedAlgorithm.ToricOpenPresentationSpace
#print axioms Projective.VerifiedAlgorithm.ToricOpenPresentationSpace

#check Projective.VerifiedAlgorithm.toricOpenPresentation_ambient
#print axioms Projective.VerifiedAlgorithm.toricOpenPresentation_ambient

#check Projective.VerifiedAlgorithm.toricOpenPresentation_complement
#print axioms Projective.VerifiedAlgorithm.toricOpenPresentation_complement

#check Projective.VerifiedAlgorithm.toricNumeratorClass_degree_one
#print axioms Projective.VerifiedAlgorithm.toricNumeratorClass_degree_one

#check Projective.VerifiedAlgorithm.toricNumeratorClass_higher_degree
#print axioms Projective.VerifiedAlgorithm.toricNumeratorClass_higher_degree

#check Projective.VerifiedAlgorithm.toricOpenPresentation_lowPole
#print axioms Projective.VerifiedAlgorithm.toricOpenPresentation_lowPole

#check Projective.VerifiedAlgorithm.toricOpenPresentation_bijective
#print axioms Projective.VerifiedAlgorithm.toricOpenPresentation_bijective

#check Projective.VerifiedAlgorithm.toricSupportedClass
#print axioms Projective.VerifiedAlgorithm.toricSupportedClass

#check Projective.VerifiedAlgorithm.toricPoleFiltration
#print axioms Projective.VerifiedAlgorithm.toricPoleFiltration

#check Projective.VerifiedAlgorithm.toricPoleRelations
#print axioms Projective.VerifiedAlgorithm.toricPoleRelations

#check Projective.VerifiedAlgorithm.ToricFilteredComparison
#print axioms Projective.VerifiedAlgorithm.ToricFilteredComparison

#check Projective.VerifiedAlgorithm.toricComplementClass_symbol_injective
#print axioms Projective.VerifiedAlgorithm.toricComplementClass_symbol_injective

#check Projective.VerifiedAlgorithm.toricComplementSymbol
#print axioms Projective.VerifiedAlgorithm.toricComplementSymbol

#check Projective.VerifiedAlgorithm.toricComplementSymbol_bijective
#print axioms Projective.VerifiedAlgorithm.toricComplementSymbol_bijective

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

#check Projective.VerifiedAlgorithm.normalMonomialDecomposition
#check Projective.VerifiedAlgorithm.normalMonomialDecomposition_spec
#print axioms Projective.VerifiedAlgorithm.laurentMonomials_search_bound
#print axioms Projective.VerifiedAlgorithm.laurentMonomials_add
#print axioms Projective.VerifiedAlgorithm.laurentMonomials_sum
#print axioms Projective.VerifiedAlgorithm.normalMonomialPeel_exists
#print axioms Projective.VerifiedAlgorithm.normalMonomialPeel
#print axioms Projective.VerifiedAlgorithm.normalMonomialPeel_spec
#print axioms Projective.VerifiedAlgorithm.normalMonomialDecomposition
#print axioms Projective.VerifiedAlgorithm.normalMonomialDecomposition_spec
#print axioms Projective.VerifiedAlgorithm.normalMonomialDecomposition_fits
#print axioms Projective.VerifiedAlgorithm.normalMonomialDecomposition_translate
#print axioms Projective.VerifiedAlgorithm.normalMonomialDecomposition_progress
#print axioms Projective.VerifiedAlgorithm.normalMonomialDecomposition_dilations
#print axioms Projective.VerifiedAlgorithm.normalMonomialDecomposition_lowPole
#print axioms Projective.VerifiedAlgorithm.normalMonomialDecomposition_degree_one

#check Projective.VerifiedAlgorithm.ToricWindow
#print axioms Projective.VerifiedAlgorithm.ToricWindow
#check Projective.VerifiedAlgorithm.toricWindowIndex
#print axioms Projective.VerifiedAlgorithm.toricWindowIndex
#check Projective.VerifiedAlgorithm.toricWindowIndex_val
#print axioms Projective.VerifiedAlgorithm.toricWindowIndex_val
#check Projective.VerifiedAlgorithm.toricSplittingComponent
#print axioms Projective.VerifiedAlgorithm.toricSplittingComponent
#check Projective.VerifiedAlgorithm.exactToricSplittingComponent
#print axioms Projective.VerifiedAlgorithm.exactToricSplittingComponent
#check Projective.VerifiedAlgorithm.finiteToricSplittingComponent
#print axioms Projective.VerifiedAlgorithm.finiteToricSplittingComponent
#check Projective.VerifiedAlgorithm.exactToricSplittingComponent_spec
#print axioms Projective.VerifiedAlgorithm.exactToricSplittingComponent_spec
#check Projective.VerifiedAlgorithm.exactToricReductionMap
#print axioms Projective.VerifiedAlgorithm.exactToricReductionMap
#check Projective.VerifiedAlgorithm.finiteToricReductionMap
#print axioms Projective.VerifiedAlgorithm.finiteToricReductionMap
#check Projective.VerifiedAlgorithm.toricSplittingComponent_map
#print axioms Projective.VerifiedAlgorithm.toricSplittingComponent_map
#check Projective.VerifiedAlgorithm.finiteToricSplittingComponent_truncate
#print axioms Projective.VerifiedAlgorithm.finiteToricSplittingComponent_truncate
#check Projective.VerifiedAlgorithm.finiteToricSplittingComponent_spec
#print axioms Projective.VerifiedAlgorithm.finiteToricSplittingComponent_spec
#check Projective.VerifiedAlgorithm.finiteToricReductionMap_truncate
#print axioms Projective.VerifiedAlgorithm.finiteToricReductionMap_truncate
#check Projective.VerifiedAlgorithm.exactToricReductionMap_apply
#print axioms Projective.VerifiedAlgorithm.exactToricReductionMap_apply
#check Projective.VerifiedAlgorithm.finiteToricReductionMap_apply
#print axioms Projective.VerifiedAlgorithm.finiteToricReductionMap_apply
#check Projective.VerifiedAlgorithm.toricStoredNumerator_supported
#print axioms Projective.VerifiedAlgorithm.toricStoredNumerator_supported
#check Projective.VerifiedAlgorithm.exactToricReductionMap_numerator
#print axioms Projective.VerifiedAlgorithm.exactToricReductionMap_numerator
#check Projective.VerifiedAlgorithm.toricReductionTranslated
#print axioms Projective.VerifiedAlgorithm.toricReductionTranslated
#check Projective.VerifiedAlgorithm.laurentReductionClass
#print axioms Projective.VerifiedAlgorithm.laurentReductionClass
#check Projective.VerifiedAlgorithm.laurentReductionClass_presentation
#print axioms Projective.VerifiedAlgorithm.laurentReductionClass_presentation
#check Projective.VerifiedAlgorithm.finiteToricReductionMap_spec
#print axioms Projective.VerifiedAlgorithm.finiteToricReductionMap_spec

#check Projective.VerifiedAlgorithm.laurentReductionClass_integral
#print axioms Projective.VerifiedAlgorithm.laurentReductionClass_integral

#check Projective.VerifiedAlgorithm.laurentFrobeniusLift
#print axioms Projective.VerifiedAlgorithm.laurentFrobeniusLift
#check Projective.VerifiedAlgorithm.laurentFrobeniusLift_single
#print axioms Projective.VerifiedAlgorithm.laurentFrobeniusLift_single
#check Projective.VerifiedAlgorithm.laurentFrobeniusCorrection
#print axioms Projective.VerifiedAlgorithm.laurentFrobeniusCorrection
#check Projective.VerifiedAlgorithm.laurentFrobeniusCorrection_coeff
#print axioms Projective.VerifiedAlgorithm.laurentFrobeniusCorrection_coeff
#check Projective.VerifiedAlgorithm.laurentFrobeniusCorrection_mul
#print axioms Projective.VerifiedAlgorithm.laurentFrobeniusCorrection_mul
#check Projective.VerifiedAlgorithm.laurentFrobeniusLift_supported
#print axioms Projective.VerifiedAlgorithm.laurentFrobeniusLift_supported
#check Projective.VerifiedAlgorithm.laurentFrobeniusCorrection_spec
#print axioms Projective.VerifiedAlgorithm.laurentFrobeniusCorrection_spec
#check Projective.VerifiedAlgorithm.laurentFrobeniusTermNumerator
#print axioms Projective.VerifiedAlgorithm.laurentFrobeniusTermNumerator
#check Projective.VerifiedAlgorithm.laurentFrobeniusSparseNumerator
#print axioms Projective.VerifiedAlgorithm.laurentFrobeniusSparseNumerator
#check Projective.VerifiedAlgorithm.laurentFrobeniusTermNumerator_supported
#print axioms Projective.VerifiedAlgorithm.laurentFrobeniusTermNumerator_supported
#check Projective.VerifiedAlgorithm.laurentFrobeniusSparseNumerator_supported
#print axioms Projective.VerifiedAlgorithm.laurentFrobeniusSparseNumerator_supported
#check Projective.VerifiedAlgorithm.laurentFrobeniusTermNumerator_divisible
#print axioms Projective.VerifiedAlgorithm.laurentFrobeniusTermNumerator_divisible
#check Projective.VerifiedAlgorithm.laurentFrobenius_regroup
#print axioms Projective.VerifiedAlgorithm.laurentFrobenius_regroup

#check Projective.VerifiedAlgorithm.wittMatrix_rank_residue_le_fraction
#print axioms Projective.VerifiedAlgorithm.wittMatrix_rank_residue_le_fraction
#check Projective.VerifiedAlgorithm.matrix_exact_iff_rank_add
#print axioms Projective.VerifiedAlgorithm.matrix_exact_iff_rank_add
#check Projective.VerifiedAlgorithm.wittMatrix_exact_fraction_of_residue
#print axioms Projective.VerifiedAlgorithm.wittMatrix_exact_fraction_of_residue
#check Projective.VerifiedAlgorithm.toricKoszulDifferential_map
#print axioms Projective.VerifiedAlgorithm.toricKoszulDifferential_map
#check Projective.VerifiedAlgorithm.toricKoszulExactness_transfer
#print axioms Projective.VerifiedAlgorithm.toricKoszulExactness_transfer
#check Projective.VerifiedAlgorithm.toricExteriorFaces
#print axioms Projective.VerifiedAlgorithm.toricExteriorFaces
#check Projective.VerifiedAlgorithm.toricExteriorEnumeration
#print axioms Projective.VerifiedAlgorithm.toricExteriorEnumeration
#check Projective.VerifiedAlgorithm.toricKoszulEnumeration
#print axioms Projective.VerifiedAlgorithm.toricKoszulEnumeration
#check Projective.VerifiedAlgorithm.orderedMatrixRank
#print axioms Projective.VerifiedAlgorithm.orderedMatrixRank
#check Projective.VerifiedAlgorithm.orderedMatrixRank_eq_rank
#print axioms Projective.VerifiedAlgorithm.orderedMatrixRank_eq_rank
#check Projective.VerifiedAlgorithm.toricRankCheck
#print axioms Projective.VerifiedAlgorithm.toricRankCheck
#check Projective.VerifiedAlgorithm.toricRankCheck_iff
#print axioms Projective.VerifiedAlgorithm.toricRankCheck_iff
#check Projective.VerifiedAlgorithm.toricRankCheck_exact
#print axioms Projective.VerifiedAlgorithm.toricRankCheck_exact
#check Projective.VerifiedAlgorithm.toricRankCheck_exact_fraction
#print axioms Projective.VerifiedAlgorithm.toricRankCheck_exact_fraction
#check Projective.VerifiedAlgorithm.checkedToricSplitting
#print axioms Projective.VerifiedAlgorithm.checkedToricSplitting
#check Projective.VerifiedAlgorithm.checkedToricSplitting_eq_some_iff
#print axioms Projective.VerifiedAlgorithm.checkedToricSplitting_eq_some_iff
#check Projective.VerifiedAlgorithm.checkedToricSplitting_isSome_iff
#print axioms Projective.VerifiedAlgorithm.checkedToricSplitting_isSome_iff
#check Projective.VerifiedAlgorithm.checkedToricSplitting_eq_none_iff
#print axioms Projective.VerifiedAlgorithm.checkedToricSplitting_eq_none_iff
#check Projective.VerifiedAlgorithm.toricRankCheck_complete
#print axioms Projective.VerifiedAlgorithm.toricRankCheck_complete
#check Projective.VerifiedAlgorithm.checkedToricSplitting_complete
#print axioms Projective.VerifiedAlgorithm.checkedToricSplitting_complete

#check Projective.VerifiedAlgorithm.toricTopNumerator
#print axioms Projective.VerifiedAlgorithm.toricTopNumerator

#check Projective.VerifiedAlgorithm.toricTopNumerator_equation
#print axioms Projective.VerifiedAlgorithm.toricTopNumerator_equation

#check Projective.VerifiedAlgorithm.toricTopNumerator_supported
#print axioms Projective.VerifiedAlgorithm.toricTopNumerator_supported

#check Projective.VerifiedAlgorithm.toricTopNumerator_class
#print axioms Projective.VerifiedAlgorithm.toricTopNumerator_class

#check Projective.VerifiedAlgorithm.ComputedToricIndex
#print axioms Projective.VerifiedAlgorithm.ComputedToricIndex

#check Projective.VerifiedAlgorithm.computedToricPole
#print axioms Projective.VerifiedAlgorithm.computedToricPole

#check Projective.VerifiedAlgorithm.computedToricComplementEquiv
#print axioms Projective.VerifiedAlgorithm.computedToricComplementEquiv

#check Projective.VerifiedAlgorithm.computedToricComplementBasis
#print axioms Projective.VerifiedAlgorithm.computedToricComplementBasis

#check Projective.VerifiedAlgorithm.computedToricComplementBasis_numerator
#print axioms Projective.VerifiedAlgorithm.computedToricComplementBasis_numerator

#check Projective.VerifiedAlgorithm.computedToricNumerator
#print axioms Projective.VerifiedAlgorithm.computedToricNumerator

#check Projective.VerifiedAlgorithm.computedToricPresentationBasis
#print axioms Projective.VerifiedAlgorithm.computedToricPresentationBasis

#check Projective.VerifiedAlgorithm.computedToricComplementBasis_coordinates
#print axioms Projective.VerifiedAlgorithm.computedToricComplementBasis_coordinates

#check Projective.VerifiedAlgorithm.computedToricSplitCoordinates
#print axioms Projective.VerifiedAlgorithm.computedToricSplitCoordinates

#check Projective.VerifiedAlgorithm.computedToricSplitCoordinates_pole
#print axioms Projective.VerifiedAlgorithm.computedToricSplitCoordinates_pole

#check Projective.VerifiedAlgorithm.computedToricSplitCoordinates_sum
#print axioms Projective.VerifiedAlgorithm.computedToricSplitCoordinates_sum

#check Projective.VerifiedAlgorithm.computedToricNumerator_supported
#print axioms Projective.VerifiedAlgorithm.computedToricNumerator_supported

#check Projective.VerifiedAlgorithm.computedToricPole_le
#print axioms Projective.VerifiedAlgorithm.computedToricPole_le

#check Projective.VerifiedAlgorithm.computedToricSplit
#print axioms Projective.VerifiedAlgorithm.computedToricSplit

#check Projective.VerifiedAlgorithm.computedToricCohomologyBasis
#print axioms Projective.VerifiedAlgorithm.computedToricCohomologyBasis

#check Projective.VerifiedAlgorithm.computedToricCohomologyBasis_represents
#print axioms Projective.VerifiedAlgorithm.computedToricCohomologyBasis_represents

#check Projective.VerifiedAlgorithm.computedToricBasis
#print axioms Projective.VerifiedAlgorithm.computedToricBasis

#check Projective.VerifiedAlgorithm.computedToricBasis_ambient_coordinates
#print axioms Projective.VerifiedAlgorithm.computedToricBasis_ambient_coordinates

#check Projective.VerifiedAlgorithm.computedToricBasis_spec
#print axioms Projective.VerifiedAlgorithm.computedToricBasis_spec

#check Projective.VerifiedAlgorithm.toricOpenLattice
#print axioms Projective.VerifiedAlgorithm.toricOpenLattice

#check Projective.VerifiedAlgorithm.toricOpenLattice_eq_boundedPole
#print axioms Projective.VerifiedAlgorithm.toricOpenLattice_eq_boundedPole

#check Projective.VerifiedAlgorithm.computedToricCoordinates
#print axioms Projective.VerifiedAlgorithm.computedToricCoordinates

#check Projective.VerifiedAlgorithm.toricCoordinateClass
#print axioms Projective.VerifiedAlgorithm.toricCoordinateClass
#check Projective.VerifiedAlgorithm.toricRemainderVector
#print axioms Projective.VerifiedAlgorithm.toricRemainderVector
#check Projective.VerifiedAlgorithm.toricRemainderVector_spec
#print axioms Projective.VerifiedAlgorithm.toricRemainderVector_spec
#check Projective.VerifiedAlgorithm.toricTerminalDerivative
#print axioms Projective.VerifiedAlgorithm.toricTerminalDerivative
#check Projective.VerifiedAlgorithm.toricTerminalCoordinates
#print axioms Projective.VerifiedAlgorithm.toricTerminalCoordinates
#check Projective.VerifiedAlgorithm.toricTerminalCoordinates_spec
#print axioms Projective.VerifiedAlgorithm.toricTerminalCoordinates_spec
#check Projective.VerifiedAlgorithm.toricTerminalCoordinates_pole
#print axioms Projective.VerifiedAlgorithm.toricTerminalCoordinates_pole
#check Projective.VerifiedAlgorithm.toricCoordinateClass_coordinates
#print axioms Projective.VerifiedAlgorithm.toricCoordinateClass_coordinates
#check Projective.VerifiedAlgorithm.toricMoveFactors
#print axioms Projective.VerifiedAlgorithm.toricMoveFactors
#check Projective.VerifiedAlgorithm.toricMoveFactors_spec
#print axioms Projective.VerifiedAlgorithm.toricMoveFactors_spec
#check Projective.VerifiedAlgorithm.ToricReductionMatrices
#print axioms Projective.VerifiedAlgorithm.ToricReductionMatrices
#check Projective.VerifiedAlgorithm.toricMoveSeed
#print axioms Projective.VerifiedAlgorithm.toricMoveSeed
#check Projective.VerifiedAlgorithm.toricMoveOutputWith
#print axioms Projective.VerifiedAlgorithm.toricMoveOutputWith
#check Projective.VerifiedAlgorithm.toricMonomialLowerWith
#print axioms Projective.VerifiedAlgorithm.toricMonomialLowerWith
#check Projective.VerifiedAlgorithm.toricLowerWith
#print axioms Projective.VerifiedAlgorithm.toricLowerWith
#check Projective.VerifiedAlgorithm.exactToricMatrices
#print axioms Projective.VerifiedAlgorithm.exactToricMatrices
#check Projective.VerifiedAlgorithm.toricMoveOutput
#print axioms Projective.VerifiedAlgorithm.toricMoveOutput
#check Projective.VerifiedAlgorithm.toricMonomialLower
#print axioms Projective.VerifiedAlgorithm.toricMonomialLower
#check Projective.VerifiedAlgorithm.toricLower
#print axioms Projective.VerifiedAlgorithm.toricLower
#check Projective.VerifiedAlgorithm.toricMonomialLower_spec
#print axioms Projective.VerifiedAlgorithm.toricMonomialLower_spec
#check Projective.VerifiedAlgorithm.toricLower_spec
#print axioms Projective.VerifiedAlgorithm.toricLower_spec
#check Projective.VerifiedAlgorithm.ToricTransition
#print axioms Projective.VerifiedAlgorithm.ToricTransition
#check Projective.VerifiedAlgorithm.toricScheduleWith
#print axioms Projective.VerifiedAlgorithm.toricScheduleWith
#check Projective.VerifiedAlgorithm.toricScheduleTerminal
#print axioms Projective.VerifiedAlgorithm.toricScheduleTerminal
#check Projective.VerifiedAlgorithm.IsToricSchedule
#print axioms Projective.VerifiedAlgorithm.IsToricSchedule
#check Projective.VerifiedAlgorithm.toricScheduleWith_chain
#print axioms Projective.VerifiedAlgorithm.toricScheduleWith_chain
#check Projective.VerifiedAlgorithm.toricScheduleWith_length
#print axioms Projective.VerifiedAlgorithm.toricScheduleWith_length
#check Projective.VerifiedAlgorithm.IsToricSchedule_terminal
#print axioms Projective.VerifiedAlgorithm.IsToricSchedule_terminal
#check Projective.VerifiedAlgorithm.ToricTransitionAdmissible
#print axioms Projective.VerifiedAlgorithm.ToricTransitionAdmissible
#check Projective.VerifiedAlgorithm.IsToricSchedule_admissible
#print axioms Projective.VerifiedAlgorithm.IsToricSchedule_admissible
#check Projective.VerifiedAlgorithm.mapToricNumerator
#print axioms Projective.VerifiedAlgorithm.mapToricNumerator
#check Projective.VerifiedAlgorithm.mapToricNumerator_synthesis
#print axioms Projective.VerifiedAlgorithm.mapToricNumerator_synthesis
#check Projective.VerifiedAlgorithm.toricMoveOutputWith_map
#print axioms Projective.VerifiedAlgorithm.toricMoveOutputWith_map
#check Projective.VerifiedAlgorithm.toricLowerWith_map
#print axioms Projective.VerifiedAlgorithm.toricLowerWith_map
#check Projective.VerifiedAlgorithm.toricSchedule
#print axioms Projective.VerifiedAlgorithm.toricSchedule
#check Projective.VerifiedAlgorithm.exactToricSchedule
#print axioms Projective.VerifiedAlgorithm.exactToricSchedule
#check Projective.VerifiedAlgorithm.truncateToricTerminal
#print axioms Projective.VerifiedAlgorithm.truncateToricTerminal
#check Projective.VerifiedAlgorithm.toricSchedule_truncate
#print axioms Projective.VerifiedAlgorithm.toricSchedule_truncate
#check Projective.VerifiedAlgorithm.toricScheduleMultiplier
#print axioms Projective.VerifiedAlgorithm.toricScheduleMultiplier
#check Projective.VerifiedAlgorithm.IsToricSchedule_class
#print axioms Projective.VerifiedAlgorithm.IsToricSchedule_class
#check Projective.VerifiedAlgorithm.toricNumeratorRepresentative
#print axioms Projective.VerifiedAlgorithm.toricNumeratorRepresentative
#check Projective.VerifiedAlgorithm.toricNumeratorRepresentative_spec
#print axioms Projective.VerifiedAlgorithm.toricNumeratorRepresentative_spec
#check Projective.VerifiedAlgorithm.ToricScheduleSpec
#print axioms Projective.VerifiedAlgorithm.ToricScheduleSpec
#check Projective.VerifiedAlgorithm.toricSchedule_spec
#print axioms Projective.VerifiedAlgorithm.toricSchedule_spec

#check Projective.VerifiedAlgorithm.exactToricReduction
#print axioms Projective.VerifiedAlgorithm.exactToricReduction
#check Projective.VerifiedAlgorithm.exactToricReduction_pole
#print axioms Projective.VerifiedAlgorithm.exactToricReduction_pole
#check Projective.VerifiedAlgorithm.toricScheduleMultiplier_factorial
#print axioms Projective.VerifiedAlgorithm.toricScheduleMultiplier_factorial
#check Projective.VerifiedAlgorithm.toricReduction
#print axioms Projective.VerifiedAlgorithm.toricReduction
#check Projective.VerifiedAlgorithm.toricReduction_exact
#print axioms Projective.VerifiedAlgorithm.toricReduction_exact
#check Projective.VerifiedAlgorithm.toricReduction_coordinates
#print axioms Projective.VerifiedAlgorithm.toricReduction_coordinates
#check Projective.VerifiedAlgorithm.toricMoveOutputWith_rounding
#print axioms Projective.VerifiedAlgorithm.toricMoveOutputWith_rounding
#check Projective.VerifiedAlgorithm.toricSchedule_rounding
#print axioms Projective.VerifiedAlgorithm.toricSchedule_rounding
#check Projective.VerifiedAlgorithm.finiteToricCarried
#print axioms Projective.VerifiedAlgorithm.finiteToricCarried
#check Projective.VerifiedAlgorithm.toricCarriedBlockClass
#print axioms Projective.VerifiedAlgorithm.toricCarriedBlockClass
#check Projective.VerifiedAlgorithm.toricCarriedClass
#print axioms Projective.VerifiedAlgorithm.toricCarriedClass
#check Projective.VerifiedAlgorithm.finiteToricCarried_pole
#print axioms Projective.VerifiedAlgorithm.finiteToricCarried_pole
#check Projective.VerifiedAlgorithm.finiteToricCarried_truncate
#print axioms Projective.VerifiedAlgorithm.finiteToricCarried_truncate
#check Projective.VerifiedAlgorithm.toricNumerator_sub_divisible
#print axioms Projective.VerifiedAlgorithm.toricNumerator_sub_divisible
#check Projective.VerifiedAlgorithm.toricNumerator_congr
#print axioms Projective.VerifiedAlgorithm.toricNumerator_congr
#check Projective.VerifiedAlgorithm.toricSchedule_rounding_class
#print axioms Projective.VerifiedAlgorithm.toricSchedule_rounding_class
#check Projective.VerifiedAlgorithm.toricTerminal_divisor_isUnit
#print axioms Projective.VerifiedAlgorithm.toricTerminal_divisor_isUnit
#check Projective.VerifiedAlgorithm.toricTerminal_division_congr
#print axioms Projective.VerifiedAlgorithm.toricTerminal_division_congr
#check Projective.VerifiedAlgorithm.toricCarriedMultiplier_cast
#print axioms Projective.VerifiedAlgorithm.toricCarriedMultiplier_cast
#check Projective.VerifiedAlgorithm.toricCarried_weight
#print axioms Projective.VerifiedAlgorithm.toricCarried_weight
#check Projective.VerifiedAlgorithm.toricReductionMultiplier_mem
#print axioms Projective.VerifiedAlgorithm.toricReductionMultiplier_mem
#check Projective.VerifiedAlgorithm.toricSourceLattice
#print axioms Projective.VerifiedAlgorithm.toricSourceLattice
#check Projective.VerifiedAlgorithm.toricSourceLattice_congr
#print axioms Projective.VerifiedAlgorithm.toricSourceLattice_congr
#check Projective.VerifiedAlgorithm.toricSourceError_carried
#print axioms Projective.VerifiedAlgorithm.toricSourceError_carried
#check Projective.VerifiedAlgorithm.toricCarried_blocks_exact
#print axioms Projective.VerifiedAlgorithm.toricCarried_blocks_exact
#check Projective.VerifiedAlgorithm.finiteToricCarried_source_congr
#print axioms Projective.VerifiedAlgorithm.finiteToricCarried_source_congr
#check Projective.VerifiedAlgorithm.finiteToricCarried_congr
#print axioms Projective.VerifiedAlgorithm.finiteToricCarried_congr
#check Projective.VerifiedAlgorithm.finiteToricCarried_lift_independent
#print axioms Projective.VerifiedAlgorithm.finiteToricCarried_lift_independent

#check Projective.VerifiedAlgorithm.toricSourceLattice_top
#print axioms Projective.VerifiedAlgorithm.toricSourceLattice_top
#check Projective.VerifiedAlgorithm.toricSourceLattice_clears
#print axioms Projective.VerifiedAlgorithm.toricSourceLattice_clears
#check Projective.VerifiedAlgorithm.toricFrobeniusTerm
#print axioms Projective.VerifiedAlgorithm.toricFrobeniusTerm
#check Projective.VerifiedAlgorithm.toricFrobeniusTerm_mem
#print axioms Projective.VerifiedAlgorithm.toricFrobeniusTerm_mem
#check Projective.VerifiedAlgorithm.LaurentDworkComparison
#print axioms Projective.VerifiedAlgorithm.LaurentDworkComparison
#check Projective.VerifiedAlgorithm.toricFrobeniusSeries
#print axioms Projective.VerifiedAlgorithm.toricFrobeniusSeries
#check Projective.VerifiedAlgorithm.toricFrobenius_expansion
#print axioms Projective.VerifiedAlgorithm.toricFrobenius_expansion
#check Projective.VerifiedAlgorithm.toricFrobenius_divisible
#print axioms Projective.VerifiedAlgorithm.toricFrobenius_divisible
#check Projective.VerifiedAlgorithm.toricFrobenius_tail
#print axioms Projective.VerifiedAlgorithm.toricFrobenius_tail
#check Projective.VerifiedAlgorithm.toricFrobenius_ambient
#print axioms Projective.VerifiedAlgorithm.toricFrobenius_ambient

#check Projective.VerifiedAlgorithm.finiteLaurentFrobeniusLift
#print axioms Projective.VerifiedAlgorithm.finiteLaurentFrobeniusLift
#check Projective.VerifiedAlgorithm.finiteLaurentFrobeniusLift_truncate
#print axioms Projective.VerifiedAlgorithm.finiteLaurentFrobeniusLift_truncate
#check Projective.VerifiedAlgorithm.finiteToricSparseNumerator
#print axioms Projective.VerifiedAlgorithm.finiteToricSparseNumerator
#check Projective.VerifiedAlgorithm.finiteToricSparseNumerator_spec
#print axioms Projective.VerifiedAlgorithm.finiteToricSparseNumerator_spec
#check Projective.VerifiedAlgorithm.finiteToricSparseSupported
#print axioms Projective.VerifiedAlgorithm.finiteToricSparseSupported
#check Projective.VerifiedAlgorithm.finiteToricSparseLift
#print axioms Projective.VerifiedAlgorithm.finiteToricSparseLift
#check Projective.VerifiedAlgorithm.finiteToricSparseNumerator_sub_divisible
#print axioms Projective.VerifiedAlgorithm.finiteToricSparseNumerator_sub_divisible
#check Projective.VerifiedAlgorithm.finiteToricSparseNumerator_congr
#print axioms Projective.VerifiedAlgorithm.finiteToricSparseNumerator_congr
#check Projective.VerifiedAlgorithm.finiteToricSparse_support
#print axioms Projective.VerifiedAlgorithm.finiteToricSparse_support

#check Projective.VerifiedAlgorithm.toricDenominator
#print axioms Projective.VerifiedAlgorithm.toricDenominator
#check Projective.VerifiedAlgorithm.toricTerminalFactorial_isUnit
#print axioms Projective.VerifiedAlgorithm.toricTerminalFactorial_isUnit
#check Projective.VerifiedAlgorithm.toricDenominator_mul
#print axioms Projective.VerifiedAlgorithm.toricDenominator_mul
#check Projective.VerifiedAlgorithm.toricDenominator_valuation
#print axioms Projective.VerifiedAlgorithm.toricDenominator_valuation
#check Projective.VerifiedAlgorithm.toricIntegralTerminalCoordinates
#print axioms Projective.VerifiedAlgorithm.toricIntegralTerminalCoordinates
#check Projective.VerifiedAlgorithm.toricIntegralTerminalCoordinates_map
#print axioms Projective.VerifiedAlgorithm.toricIntegralTerminalCoordinates_map
#check Projective.VerifiedAlgorithm.toricIntegralCoordinateClass
#print axioms Projective.VerifiedAlgorithm.toricIntegralCoordinateClass
#check Projective.VerifiedAlgorithm.toricIntegralTerminalCoordinates_spec
#print axioms Projective.VerifiedAlgorithm.toricIntegralTerminalCoordinates_spec
#check Projective.VerifiedAlgorithm.toricFiniteTerminalMatrix
#print axioms Projective.VerifiedAlgorithm.toricFiniteTerminalMatrix
#check Projective.VerifiedAlgorithm.toricColumnSource
#print axioms Projective.VerifiedAlgorithm.toricColumnSource
#check Projective.VerifiedAlgorithm.toricFiniteColumnSource
#print axioms Projective.VerifiedAlgorithm.toricFiniteColumnSource
#check Projective.VerifiedAlgorithm.toricFiniteColumnSource_volume
#print axioms Projective.VerifiedAlgorithm.toricFiniteColumnSource_volume
#check Projective.VerifiedAlgorithm.toricColumnBlocks
#print axioms Projective.VerifiedAlgorithm.toricColumnBlocks
#check Projective.VerifiedAlgorithm.toricColumnCarriedLift
#print axioms Projective.VerifiedAlgorithm.toricColumnCarriedLift
#check Projective.VerifiedAlgorithm.toricColumnCarriedVector
#print axioms Projective.VerifiedAlgorithm.toricColumnCarriedVector
#check Projective.VerifiedAlgorithm.toricColumnCarriedVector_truncate
#print axioms Projective.VerifiedAlgorithm.toricColumnCarriedVector_truncate
#check Projective.VerifiedAlgorithm.toricColumnCarriedLift_spec
#print axioms Projective.VerifiedAlgorithm.toricColumnCarriedLift_spec
#check Projective.VerifiedAlgorithm.toricColumnCarried_rounding
#print axioms Projective.VerifiedAlgorithm.toricColumnCarried_rounding
#check Projective.VerifiedAlgorithm.toricColumnSource_regroup
#print axioms Projective.VerifiedAlgorithm.toricColumnSource_regroup
#check Projective.VerifiedAlgorithm.toricColumnCarried_precision
#print axioms Projective.VerifiedAlgorithm.toricColumnCarried_precision
#check Projective.VerifiedAlgorithm.toricColumnCarried_normalization
#print axioms Projective.VerifiedAlgorithm.toricColumnCarried_normalization
#check Projective.VerifiedAlgorithm.toricColumnCarriedLift_divisible
#print axioms Projective.VerifiedAlgorithm.toricColumnCarriedLift_divisible
#check Projective.VerifiedAlgorithm.toricColumnCarried_divisible
#print axioms Projective.VerifiedAlgorithm.toricColumnCarried_divisible
#check Projective.VerifiedAlgorithm.toricFiniteColumn
#print axioms Projective.VerifiedAlgorithm.toricFiniteColumn
#check Projective.VerifiedAlgorithm.toricFiniteColumn_precision
#print axioms Projective.VerifiedAlgorithm.toricFiniteColumn_precision
#check Projective.VerifiedAlgorithm.ToricColumnBudget
#print axioms Projective.VerifiedAlgorithm.ToricColumnBudget
#check Projective.VerifiedAlgorithm.ToricPositiveIndex
#print axioms Projective.VerifiedAlgorithm.ToricPositiveIndex
#check Projective.VerifiedAlgorithm.toricBasisColumnSource
#print axioms Projective.VerifiedAlgorithm.toricBasisColumnSource
#check Projective.VerifiedAlgorithm.ToricOpenColumnData
#print axioms Projective.VerifiedAlgorithm.ToricOpenColumnData
#check Projective.VerifiedAlgorithm.toricOpenColumns
#print axioms Projective.VerifiedAlgorithm.toricOpenColumns
#check Projective.VerifiedAlgorithm.toricOpenColumns_precision
#print axioms Projective.VerifiedAlgorithm.toricOpenColumns_precision
#check Projective.VerifiedAlgorithm.toricOpenColumns_ambient
#print axioms Projective.VerifiedAlgorithm.toricOpenColumns_ambient
#check Projective.VerifiedAlgorithm.toricOpenColumns_ambient_spec
#print axioms Projective.VerifiedAlgorithm.toricOpenColumns_ambient_spec
#check Projective.VerifiedAlgorithm.toricOpenColumns_frobenius_independent
#print axioms Projective.VerifiedAlgorithm.toricOpenColumns_frobenius_independent

#check Projective.VerifiedAlgorithm.compactInteriorCharZero
#print axioms Projective.VerifiedAlgorithm.compactInteriorCharZero
#check Projective.VerifiedAlgorithm.compactInteriorWittModule
#print axioms Projective.VerifiedAlgorithm.compactInteriorWittModule
#check Projective.VerifiedAlgorithm.compactInteriorScalarTower
#print axioms Projective.VerifiedAlgorithm.compactInteriorScalarTower
#check Projective.VerifiedAlgorithm.compactInteriorForms
#print axioms Projective.VerifiedAlgorithm.compactInteriorForms
#check Projective.VerifiedAlgorithm.compactInteriorClass
#print axioms Projective.VerifiedAlgorithm.compactInteriorClass
#check Projective.VerifiedAlgorithm.compactInteriorSpace
#print axioms Projective.VerifiedAlgorithm.compactInteriorSpace
#check Projective.VerifiedAlgorithm.compactInteriorSpace_eq
#print axioms Projective.VerifiedAlgorithm.compactInteriorSpace_eq
#check Projective.VerifiedAlgorithm.compactInteriorRelations
#print axioms Projective.VerifiedAlgorithm.compactInteriorRelations
#check Projective.VerifiedAlgorithm.compactInteriorClass_ker
#print axioms Projective.VerifiedAlgorithm.compactInteriorClass_ker
#check Projective.VerifiedAlgorithm.CompactInteriorQuotient
#print axioms Projective.VerifiedAlgorithm.CompactInteriorQuotient
#check Projective.VerifiedAlgorithm.compactInteriorQuotientEquiv
#print axioms Projective.VerifiedAlgorithm.compactInteriorQuotientEquiv
#check Projective.VerifiedAlgorithm.compactInteriorQuotientEquiv_mk
#print axioms Projective.VerifiedAlgorithm.compactInteriorQuotientEquiv_mk
#check Projective.VerifiedAlgorithm.compactInterior_boundary
#print axioms Projective.VerifiedAlgorithm.compactInterior_boundary
run_cmd do
  let env <- getEnv
  for (n, _) in env.constants.toList do
    if n.toString.endsWith ".topNumerator_interior" then
      elabCommand (<- `(command| #print axioms $(mkIdent n)))
#check Projective.VerifiedAlgorithm.compactInteriorPoleMap
#print axioms Projective.VerifiedAlgorithm.compactInteriorPoleMap
#check Projective.VerifiedAlgorithm.compactInteriorPoleMap_apply
#print axioms Projective.VerifiedAlgorithm.compactInteriorPoleMap_apply
#check Projective.VerifiedAlgorithm.compactInteriorPoleMap_mem
#print axioms Projective.VerifiedAlgorithm.compactInteriorPoleMap_mem
#check Projective.VerifiedAlgorithm.compactInteriorSpace_span
#print axioms Projective.VerifiedAlgorithm.compactInteriorSpace_span
#check Projective.VerifiedAlgorithm.compactInteriorNumerator
#print axioms Projective.VerifiedAlgorithm.compactInteriorNumerator
#check Projective.VerifiedAlgorithm.compactInteriorMatrix
#print axioms Projective.VerifiedAlgorithm.compactInteriorMatrix
#check Projective.VerifiedAlgorithm.compactInteriorMatrix_eq_toMatrix
#print axioms Projective.VerifiedAlgorithm.compactInteriorMatrix_eq_toMatrix
#check Projective.VerifiedAlgorithm.compactInteriorMatrix_spec
#print axioms Projective.VerifiedAlgorithm.compactInteriorMatrix_spec
#check Projective.VerifiedAlgorithm.compactInteriorMatrix_kernel
#print axioms Projective.VerifiedAlgorithm.compactInteriorMatrix_kernel
#check Projective.VerifiedAlgorithm.CompactPrimitiveCohomology
#print axioms Projective.VerifiedAlgorithm.CompactPrimitiveCohomology
#check Projective.VerifiedAlgorithm.compactPrimitiveFrobenius
#print axioms Projective.VerifiedAlgorithm.compactPrimitiveFrobenius
#check Projective.VerifiedAlgorithm.compactResidueEquiv
#print axioms Projective.VerifiedAlgorithm.compactResidueEquiv
#check Projective.VerifiedAlgorithm.compactResidue_kernel
#print axioms Projective.VerifiedAlgorithm.compactResidue_kernel
#check Projective.VerifiedAlgorithm.compactResidue_surjective
#print axioms Projective.VerifiedAlgorithm.compactResidue_surjective
#check Projective.VerifiedAlgorithm.compactQuotientResidueEquiv
#print axioms Projective.VerifiedAlgorithm.compactQuotientResidueEquiv
#check Projective.VerifiedAlgorithm.compactResiduePoleMap
#print axioms Projective.VerifiedAlgorithm.compactResiduePoleMap
#check Projective.VerifiedAlgorithm.compactResiduePoleMap_kernel
#print axioms Projective.VerifiedAlgorithm.compactResiduePoleMap_kernel
#check Projective.VerifiedAlgorithm.compactResidueMatrix
#print axioms Projective.VerifiedAlgorithm.compactResidueMatrix
#check Projective.VerifiedAlgorithm.compactResidueMatrix_spec
#print axioms Projective.VerifiedAlgorithm.compactResidueMatrix_spec
#check Projective.VerifiedAlgorithm.compactResidueEquiv_residue
#print axioms Projective.VerifiedAlgorithm.compactResidueEquiv_residue
#check Projective.VerifiedAlgorithm.compactResidue_qFrobenius
#print axioms Projective.VerifiedAlgorithm.compactResidue_qFrobenius
#check Projective.VerifiedAlgorithm.CompactPResidueComparison
#print axioms Projective.VerifiedAlgorithm.CompactPResidueComparison
#check Projective.VerifiedAlgorithm.compactResidue_frobenius_class
#print axioms Projective.VerifiedAlgorithm.compactResidue_frobenius_class
#check Projective.VerifiedAlgorithm.compactNormalizedPFrobenius_mem
#print axioms Projective.VerifiedAlgorithm.compactNormalizedPFrobenius_mem
#check Projective.VerifiedAlgorithm.compactNormalizedPFrobenius
#print axioms Projective.VerifiedAlgorithm.compactNormalizedPFrobenius
#check Projective.VerifiedAlgorithm.compactResidue_frobenius
#print axioms Projective.VerifiedAlgorithm.compactResidue_frobenius

#check Projective.VerifiedAlgorithm.CompactInteriorIndex
#print axioms Projective.VerifiedAlgorithm.CompactInteriorIndex
#check Projective.VerifiedAlgorithm.compactInteriorColumns
#print axioms Projective.VerifiedAlgorithm.compactInteriorColumns
#check Projective.VerifiedAlgorithm.compactInteriorColumns_map
#print axioms Projective.VerifiedAlgorithm.compactInteriorColumns_map
#check Projective.VerifiedAlgorithm.compactRank
#print axioms Projective.VerifiedAlgorithm.compactRank
#check Projective.VerifiedAlgorithm.CompactInteriorComparison
#print axioms Projective.VerifiedAlgorithm.CompactInteriorComparison
#check Projective.VerifiedAlgorithm.compactMinorPrecision
#print axioms Projective.VerifiedAlgorithm.compactMinorPrecision
#check Projective.VerifiedAlgorithm.compactMinorIndices
#print axioms Projective.VerifiedAlgorithm.compactMinorIndices
#check Projective.VerifiedAlgorithm.compactMinorExponent
#print axioms Projective.VerifiedAlgorithm.compactMinorExponent
#check Projective.VerifiedAlgorithm.compactMinor_certificate
#print axioms Projective.VerifiedAlgorithm.compactMinor_certificate
#check Projective.VerifiedAlgorithm.compactExtractionMatrix
#print axioms Projective.VerifiedAlgorithm.compactExtractionMatrix
#check Projective.VerifiedAlgorithm.compactExtractionMatrix_rows
#print axioms Projective.VerifiedAlgorithm.compactExtractionMatrix_rows
#check Projective.VerifiedAlgorithm.compactExtractionMatrix_integral
#print axioms Projective.VerifiedAlgorithm.compactExtractionMatrix_integral
#check Projective.VerifiedAlgorithm.compactFiniteExtractionMatrix
#print axioms Projective.VerifiedAlgorithm.compactFiniteExtractionMatrix
#check Projective.VerifiedAlgorithm.compactFiniteExtractionMatrix_spec
#print axioms Projective.VerifiedAlgorithm.compactFiniteExtractionMatrix_spec
#check Projective.VerifiedAlgorithm.compactExtraction
#print axioms Projective.VerifiedAlgorithm.compactExtraction
#check Projective.VerifiedAlgorithm.compactExtraction_identity
#print axioms Projective.VerifiedAlgorithm.compactExtraction_identity
#check Projective.VerifiedAlgorithm.compactSynthesis
#print axioms Projective.VerifiedAlgorithm.compactSynthesis
#check Projective.VerifiedAlgorithm.compactIntegralSynthesis
#print axioms Projective.VerifiedAlgorithm.compactIntegralSynthesis
#check Projective.VerifiedAlgorithm.compactLattice
#print axioms Projective.VerifiedAlgorithm.compactLattice
#check Projective.VerifiedAlgorithm.compactLattice_eq_intersection
#print axioms Projective.VerifiedAlgorithm.compactLattice_eq_intersection
#check Projective.VerifiedAlgorithm.compactExtractionExponent
#print axioms Projective.VerifiedAlgorithm.compactExtractionExponent
#check Projective.VerifiedAlgorithm.compactExtraction_bound
#print axioms Projective.VerifiedAlgorithm.compactExtraction_bound
#check Projective.VerifiedAlgorithm.compactLatticeComparison
#print axioms Projective.VerifiedAlgorithm.compactLatticeComparison
#check Projective.VerifiedAlgorithm.compactLattice_clears
#print axioms Projective.VerifiedAlgorithm.compactLattice_clears
#check Projective.VerifiedAlgorithm.compactExtraction_error
#print axioms Projective.VerifiedAlgorithm.compactExtraction_error
#check Projective.VerifiedAlgorithm.compactResidueLattice
#print axioms Projective.VerifiedAlgorithm.compactResidueLattice
#check Projective.VerifiedAlgorithm.compactResidueExtraction
#print axioms Projective.VerifiedAlgorithm.compactResidueExtraction
#check Projective.VerifiedAlgorithm.compactResidueExtraction_identity
#print axioms Projective.VerifiedAlgorithm.compactResidueExtraction_identity
#check Projective.VerifiedAlgorithm.compactResidueExtraction_bound
#print axioms Projective.VerifiedAlgorithm.compactResidueExtraction_bound

#check Projective.VerifiedAlgorithm.wittFactor_unit
#print axioms Projective.VerifiedAlgorithm.wittFactor_unit

run_cmd do
  for name in #[
    `Projective.VerifiedAlgorithm.orderedFunctions,
    `Projective.VerifiedAlgorithm.mem_orderedFunctions,
    `Projective.VerifiedAlgorithm.finiteMatrixRank,
    `Projective.VerifiedAlgorithm.CompactGenericField,
    `Projective.VerifiedAlgorithm.compactGenericEquation,
    `Projective.VerifiedAlgorithm.minorList,
    `Projective.VerifiedAlgorithm.minorSearch,
    `Projective.VerifiedAlgorithm.minorSearch_none,
    `Projective.VerifiedAlgorithm.exists_minor,
    `Projective.VerifiedAlgorithm.minorSearch_exists,
    `Projective.VerifiedAlgorithm.minorPrecision,
    `Projective.VerifiedAlgorithm.selectedMinor,
    `Projective.VerifiedAlgorithm.selectedMinor_spec,
    `Projective.VerifiedAlgorithm.wittRatio_integral,
    `Projective.VerifiedAlgorithm.truncatedMultiple,
    `Projective.VerifiedAlgorithm.finiteDetRatio,
    `Projective.VerifiedAlgorithm.finiteDetRatio_spec,
    `Projective.VerifiedAlgorithm.saturatedMatrix,
    `Projective.VerifiedAlgorithm.saturatedMatrix_eq,
    `Projective.VerifiedAlgorithm.minor_map_det,
    `Projective.VerifiedAlgorithm.saturatedMatrix_rows,
    `Projective.VerifiedAlgorithm.saturatedMatrix_range_le,
    `Projective.VerifiedAlgorithm.saturatedMatrix_rank,
    `Projective.VerifiedAlgorithm.saturatedMatrix_range,
    `Projective.VerifiedAlgorithm.saturatedMatrix_retract,
    `Projective.VerifiedAlgorithm.saturatedMatrix_entry,
    `Projective.VerifiedAlgorithm.saturatedMatrix_integral,
    `Projective.VerifiedAlgorithm.compactRowOrder,
    `Projective.VerifiedAlgorithm.compactColumnOrder,
    `Projective.VerifiedAlgorithm.compactRowOrder_complete,
    `Projective.VerifiedAlgorithm.compactColumnOrder_complete,
    `Projective.VerifiedAlgorithm.compactCoordinates_class,
    `Projective.VerifiedAlgorithm.compactCoordinateClass_injective,
    `Projective.VerifiedAlgorithm.compactInteriorColumns_rank,
    `Projective.VerifiedAlgorithm.compactMinor_spec,
    `Projective.VerifiedAlgorithm.compactMinor_det_ne_zero,
    `Projective.VerifiedAlgorithm.compactMatrix_class_mem,
    `Projective.VerifiedAlgorithm.compactClass_mem_open,
    `Projective.VerifiedAlgorithm.compactCoordinates_integral,
    `Projective.VerifiedAlgorithm.compactExtraction_mem,
    `Projective.VerifiedAlgorithm.compactLattice_mem_open
  ].map (mkPrivateNameCore `PoleReduction.Algorithm.CompactLatticeExtraction) do
    Lean.Elab.Command.elabCommand (← `(#check $(mkIdent name)))
    Lean.Elab.Command.elabCommand (← `(#print axioms $(mkIdent name)))

#check Projective.VerifiedAlgorithm.compactCoefficientFrobenius
#print axioms Projective.VerifiedAlgorithm.compactCoefficientFrobenius
#check Projective.VerifiedAlgorithm.compactCoefficientFrobenius_map
#print axioms Projective.VerifiedAlgorithm.compactCoefficientFrobenius_map
#check Projective.VerifiedAlgorithm.compactCoordinates
#print axioms Projective.VerifiedAlgorithm.compactCoordinates
#check Projective.VerifiedAlgorithm.compactCoordinates_synthesis
#print axioms Projective.VerifiedAlgorithm.compactCoordinates_synthesis
#check Projective.VerifiedAlgorithm.compactSynthesis_coordinates
#print axioms Projective.VerifiedAlgorithm.compactSynthesis_coordinates
#check Projective.VerifiedAlgorithm.compactCoordinateEquiv
#print axioms Projective.VerifiedAlgorithm.compactCoordinateEquiv
#check Projective.VerifiedAlgorithm.compactCohomologyBasis
#print axioms Projective.VerifiedAlgorithm.compactCohomologyBasis
#check Projective.VerifiedAlgorithm.compactCohomologyBasis_apply
#print axioms Projective.VerifiedAlgorithm.compactCohomologyBasis_apply
#check Projective.VerifiedAlgorithm.compactCoordinates_basis
#print axioms Projective.VerifiedAlgorithm.compactCoordinates_basis
#check Projective.VerifiedAlgorithm.compactSynthesis_sum
#print axioms Projective.VerifiedAlgorithm.compactSynthesis_sum
#check Projective.VerifiedAlgorithm.compactSourceCoordinates
#print axioms Projective.VerifiedAlgorithm.compactSourceCoordinates
#check Projective.VerifiedAlgorithm.compactSourceExponent
#print axioms Projective.VerifiedAlgorithm.compactSourceExponent
#check Projective.VerifiedAlgorithm.compactSourcePole
#print axioms Projective.VerifiedAlgorithm.compactSourcePole
#check Projective.VerifiedAlgorithm.compactSourceNumerator
#print axioms Projective.VerifiedAlgorithm.compactSourceNumerator
#check Projective.VerifiedAlgorithm.compactSourcePole_bound
#print axioms Projective.VerifiedAlgorithm.compactSourcePole_bound
#check Projective.VerifiedAlgorithm.compactSourceCoordinates_spec
#print axioms Projective.VerifiedAlgorithm.compactSourceCoordinates_spec
#check Projective.VerifiedAlgorithm.compactSourceCoordinates_bound
#print axioms Projective.VerifiedAlgorithm.compactSourceCoordinates_bound
#check Projective.VerifiedAlgorithm.compactSourceCoordinates_frobenius_bound
#print axioms Projective.VerifiedAlgorithm.compactSourceCoordinates_frobenius_bound
#check Projective.VerifiedAlgorithm.compactCoordinates_integral_iff
#print axioms Projective.VerifiedAlgorithm.compactCoordinates_integral_iff
#check Projective.VerifiedAlgorithm.compactCohomologyBasis_mem
#print axioms Projective.VerifiedAlgorithm.compactCohomologyBasis_mem
#check Projective.VerifiedAlgorithm.compactOpenLattice_stable
#print axioms Projective.VerifiedAlgorithm.compactOpenLattice_stable
#check Projective.VerifiedAlgorithm.compactLattice_stable
#print axioms Projective.VerifiedAlgorithm.compactLattice_stable
#check Projective.VerifiedAlgorithm.compactNormalizedPFrobenius_semilinear
#print axioms Projective.VerifiedAlgorithm.compactNormalizedPFrobenius_semilinear
#check Projective.VerifiedAlgorithm.compactNormalizedMatrix
#print axioms Projective.VerifiedAlgorithm.compactNormalizedMatrix
#check Projective.VerifiedAlgorithm.compactNormalizedMatrix_spec
#print axioms Projective.VerifiedAlgorithm.compactNormalizedMatrix_spec
#check Projective.VerifiedAlgorithm.compactNormalizedMatrix_action
#print axioms Projective.VerifiedAlgorithm.compactNormalizedMatrix_action
#check Projective.VerifiedAlgorithm.compactColumnWeight
#print axioms Projective.VerifiedAlgorithm.compactColumnWeight
#check Projective.VerifiedAlgorithm.compactNormalizedMatrix_integral
#print axioms Projective.VerifiedAlgorithm.compactNormalizedMatrix_integral
#check Projective.VerifiedAlgorithm.compactScalingExponent
#print axioms Projective.VerifiedAlgorithm.compactScalingExponent
#check Projective.VerifiedAlgorithm.compactScaling_coeff
#print axioms Projective.VerifiedAlgorithm.compactScaling_coeff
#check Projective.VerifiedAlgorithm.compactNormalization_loss
#print axioms Projective.VerifiedAlgorithm.compactNormalization_loss

run_cmd do
  for name in #[
    `Projective.VerifiedAlgorithm.compactSourceDet_nonzero,
    `Projective.VerifiedAlgorithm.compactSourceDet_clears,
    `Projective.VerifiedAlgorithm.scaledFrobeniusProduct,
    `Projective.VerifiedAlgorithm.scaledCharpolyRev
  ].map (mkPrivateNameCore `PoleReduction.Algorithm.CompactStableCoordinates) do
    Lean.Elab.Command.elabCommand (← `(#check $(mkIdent name)))
    Lean.Elab.Command.elabCommand (← `(#print axioms $(mkIdent name)))

#check Projective.VerifiedAlgorithm.toricCoefficientBudget
#print axioms Projective.VerifiedAlgorithm.toricCoefficientBudget
#check Projective.VerifiedAlgorithm.toricRelativeBudget
#print axioms Projective.VerifiedAlgorithm.toricRelativeBudget
#check Projective.VerifiedAlgorithm.toricAlgorithmBudget
#print axioms Projective.VerifiedAlgorithm.toricAlgorithmBudget
#check Projective.VerifiedAlgorithm.toricCoefficientBound
#print axioms Projective.VerifiedAlgorithm.toricCoefficientBound
#check Projective.VerifiedAlgorithm.toricAlgorithmBudget_loss
#print axioms Projective.VerifiedAlgorithm.toricAlgorithmBudget_loss
#check Projective.VerifiedAlgorithm.toricAlgorithmBudget_valid
#print axioms Projective.VerifiedAlgorithm.toricAlgorithmBudget_valid

#check Projective.VerifiedAlgorithm.selectedToricMatrix
#print axioms Projective.VerifiedAlgorithm.selectedToricMatrix
#check Projective.VerifiedAlgorithm.selectedToricMatrix_precision
#print axioms Projective.VerifiedAlgorithm.selectedToricMatrix_precision
#check Projective.VerifiedAlgorithm.selectedToricMatrix_column_precision
#print axioms Projective.VerifiedAlgorithm.selectedToricMatrix_column_precision
#check Projective.VerifiedAlgorithm.selectedToricProduct_precision
#print axioms Projective.VerifiedAlgorithm.selectedToricProduct_precision
#check Projective.VerifiedAlgorithm.selectedToricProduct_determinant
#print axioms Projective.VerifiedAlgorithm.selectedToricProduct_determinant

#check Projective.VerifiedAlgorithm.toricAlgorithm
#print axioms Projective.VerifiedAlgorithm.toricAlgorithm
#check Projective.VerifiedAlgorithm.toricAlgorithm_correct
#print axioms Projective.VerifiedAlgorithm.toricAlgorithm_correct
#check Projective.VerifiedAlgorithm.toricAlgorithm_degree
#print axioms Projective.VerifiedAlgorithm.toricAlgorithm_degree

#check Projective.VerifiedAlgorithm.ToricZetaFan
#print axioms Projective.VerifiedAlgorithm.ToricZetaFan
#check Projective.VerifiedAlgorithm.toricFanFaces
#print axioms Projective.VerifiedAlgorithm.toricFanFaces
#check Projective.VerifiedAlgorithm.toricFanHPolynomial
#print axioms Projective.VerifiedAlgorithm.toricFanHPolynomial
#check Projective.VerifiedAlgorithm.toricFanBetti
#print axioms Projective.VerifiedAlgorithm.toricFanBetti
#check Projective.VerifiedAlgorithm.toricInheritedRank
#print axioms Projective.VerifiedAlgorithm.toricInheritedRank
#check Projective.VerifiedAlgorithm.ToricFanCohomology
#print axioms Projective.VerifiedAlgorithm.ToricFanCohomology
#check Projective.VerifiedAlgorithm.toricInheritedRank_spec
#print axioms Projective.VerifiedAlgorithm.toricInheritedRank_spec
#check Projective.VerifiedAlgorithm.toricRemainingFactors
#print axioms Projective.VerifiedAlgorithm.toricRemainingFactors
#check Projective.VerifiedAlgorithm.toricRemainingFactors_spec
#print axioms Projective.VerifiedAlgorithm.toricRemainingFactors_spec

#check Projective.VerifiedAlgorithm.toricAlgorithm_zeta
#print axioms Projective.VerifiedAlgorithm.toricAlgorithm_zeta
#check Projective.VerifiedAlgorithm.toricAlgorithm_endToEnd
#print axioms Projective.VerifiedAlgorithm.toricAlgorithm_endToEnd

#check Projective.VerifiedAlgorithm.LaurentInteriorFrobeniusComparison
#print axioms Projective.VerifiedAlgorithm.LaurentInteriorFrobeniusComparison
#check Projective.VerifiedAlgorithm.interiorNormalizedPFrobenius
#print axioms Projective.VerifiedAlgorithm.interiorNormalizedPFrobenius
#check Projective.VerifiedAlgorithm.checkedToricAlgorithm
#print axioms Projective.VerifiedAlgorithm.checkedToricAlgorithm
#check Projective.VerifiedAlgorithm.checkedToricAlgorithm_eq_none_iff
#print axioms Projective.VerifiedAlgorithm.checkedToricAlgorithm_eq_none_iff
#check Projective.VerifiedAlgorithm.checkedToricAlgorithm_correct
#print axioms Projective.VerifiedAlgorithm.checkedToricAlgorithm_correct
#check Projective.VerifiedAlgorithm.checkedToricAlgorithm_complete
#print axioms Projective.VerifiedAlgorithm.checkedToricAlgorithm_complete
#check Projective.VerifiedAlgorithm.checkedToricAlgorithm_zeta
#print axioms Projective.VerifiedAlgorithm.checkedToricAlgorithm_zeta

#check Projective.VerifiedAlgorithm.compactLaurentComparison
#print axioms Projective.VerifiedAlgorithm.compactLaurentComparison
#check Projective.VerifiedAlgorithm.interiorOpenLattice_stable
#print axioms Projective.VerifiedAlgorithm.interiorOpenLattice_stable
#check Projective.VerifiedAlgorithm.interiorLattice_stable
#print axioms Projective.VerifiedAlgorithm.interiorLattice_stable
#check Projective.VerifiedAlgorithm.interiorNormalizedPFrobenius_semilinear
#print axioms Projective.VerifiedAlgorithm.interiorNormalizedPFrobenius_semilinear
#check Projective.VerifiedAlgorithm.interiorNormalizedMatrix
#print axioms Projective.VerifiedAlgorithm.interiorNormalizedMatrix
#check Projective.VerifiedAlgorithm.interiorNormalizedMatrix_action
#print axioms Projective.VerifiedAlgorithm.interiorNormalizedMatrix_action
#check Projective.VerifiedAlgorithm.interiorNormalizedMatrix_integral
#print axioms Projective.VerifiedAlgorithm.interiorNormalizedMatrix_integral
#check Projective.VerifiedAlgorithm.interiorScaling_coeff
#print axioms Projective.VerifiedAlgorithm.interiorScaling_coeff
#check Projective.VerifiedAlgorithm.interiorNormalization_loss
#print axioms Projective.VerifiedAlgorithm.interiorNormalization_loss
#check Projective.VerifiedAlgorithm.interiorToricMatrix
#print axioms Projective.VerifiedAlgorithm.interiorToricMatrix
#check Projective.VerifiedAlgorithm.interiorToricMatrix_precision
#print axioms Projective.VerifiedAlgorithm.interiorToricMatrix_precision
#check Projective.VerifiedAlgorithm.interiorToricMatrix_column_precision
#print axioms Projective.VerifiedAlgorithm.interiorToricMatrix_column_precision
#check Projective.VerifiedAlgorithm.interiorToricProduct_precision
#print axioms Projective.VerifiedAlgorithm.interiorToricProduct_precision
#check Projective.VerifiedAlgorithm.interiorToricProduct_determinant
#print axioms Projective.VerifiedAlgorithm.interiorToricProduct_determinant
#check Projective.VerifiedAlgorithm.toricInteriorAlgorithmBudget_loss
#print axioms Projective.VerifiedAlgorithm.toricInteriorAlgorithmBudget_loss
#check Projective.VerifiedAlgorithm.interiorToricPolynomial
#print axioms Projective.VerifiedAlgorithm.interiorToricPolynomial
#check Projective.VerifiedAlgorithm.interiorToricPolynomial_degree
#print axioms Projective.VerifiedAlgorithm.interiorToricPolynomial_degree
#check Projective.VerifiedAlgorithm.interiorToricPolynomial_correct
#print axioms Projective.VerifiedAlgorithm.interiorToricPolynomial_correct
#check Projective.VerifiedAlgorithm.checkedToricAlgorithm_comparison_independent
#print axioms Projective.VerifiedAlgorithm.checkedToricAlgorithm_comparison_independent
#check Projective.VerifiedAlgorithm.checkedToricAlgorithm_some_check
#print axioms Projective.VerifiedAlgorithm.checkedToricAlgorithm_some_check
#check Projective.VerifiedAlgorithm.checkedToricAlgorithm_some_eq
#print axioms Projective.VerifiedAlgorithm.checkedToricAlgorithm_some_eq
#check Projective.VerifiedAlgorithm.ToricFanData
#check Projective.VerifiedAlgorithm.ToricFanCertificate
#check Projective.VerifiedAlgorithm.toricFanCertificateCheck
#print axioms Projective.VerifiedAlgorithm.toricFanCertificateCheck
#check Projective.VerifiedAlgorithm.toricFanCertificateCheck_inter
#print axioms Projective.VerifiedAlgorithm.toricFanCertificateCheck_inter
#check Projective.VerifiedAlgorithm.toricFanCertificateCheck_complete
#print axioms Projective.VerifiedAlgorithm.toricFanCertificateCheck_complete
#check Projective.VerifiedAlgorithm.toricFanCertificateCheck_normal_cones
#print axioms Projective.VerifiedAlgorithm.toricFanCertificateCheck_normal_cones
#check Projective.VerifiedAlgorithm.toricFanCertificateCheck_sound
#print axioms Projective.VerifiedAlgorithm.toricFanCertificateCheck_sound
#check Projective.VerifiedAlgorithm.toricFanCheck
#print axioms Projective.VerifiedAlgorithm.toricFanCheck
#check Projective.VerifiedAlgorithm.toricFanCheck_smooth
#print axioms Projective.VerifiedAlgorithm.toricFanCheck_smooth
#check Projective.VerifiedAlgorithm.ToricFanData.basis_apply
#print axioms Projective.VerifiedAlgorithm.ToricFanData.basis_apply
#check Projective.VerifiedAlgorithm.toricFanCheck_vertex_mem
#print axioms Projective.VerifiedAlgorithm.toricFanCheck_vertex_mem
#check Projective.VerifiedAlgorithm.toricFanCheck_vertex_le
#print axioms Projective.VerifiedAlgorithm.toricFanCheck_vertex_le
#check Projective.VerifiedAlgorithm.toricFanCheck_of_basis
#print axioms Projective.VerifiedAlgorithm.toricFanCheck_of_basis
#check Projective.VerifiedAlgorithm.ToricInput.unit_vertices
#print axioms Projective.VerifiedAlgorithm.ToricInput.unit_vertices
#check Projective.VerifiedAlgorithm.toricInterior_finite
#print axioms Projective.VerifiedAlgorithm.toricInterior_finite
#check Projective.VerifiedAlgorithm.ToricCompactComparison.interior_finite
#print axioms Projective.VerifiedAlgorithm.ToricCompactComparison.interior_finite
#check Projective.VerifiedAlgorithm.ToricOutputContract.finite
#print axioms Projective.VerifiedAlgorithm.ToricOutputContract.finite
