import PoleReduction
import Lean.Util.CollectAxioms

/-! # Trust check for the public precision theorems -/

open Lean Elab Command

run_cmd do
  let endpoints := #[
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
    ``Projective.FrobeniusPrecision.nat_pow_dvd_of_cast_dvd,
    ``Projective.FrobeniusPrecision.int_pow_dvd_of_cast_dvd,
    ``Projective.DifferentialForms.witt_int_pow_dvd_of_cast_dvd,
    ``Projective.DifferentialForms.witt_end_to_end_precision]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in endpoints do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
    logInfo m!"{name}: {axioms}"
