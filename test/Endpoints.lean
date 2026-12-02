import PoleReduction.Toric.WeightedSpecialization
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

    ``Projective.ToricChart.reduction_of_weighted_sum_eq_zero,
    ``Projective.ToricChart.exists_faceSupport_refinement,
    ``Projective.ToricChart.reduction_of_laurent_sum_eq_zero,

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

#check Projective.ToricChart.reduction_of_weighted_sum_eq_zero
#print axioms Projective.ToricChart.reduction_of_weighted_sum_eq_zero
#check Projective.ToricChart.exists_faceSupport_refinement
#print axioms Projective.ToricChart.exists_faceSupport_refinement
#check Projective.ToricChart.reduction_of_laurent_sum_eq_zero
#print axioms Projective.ToricChart.reduction_of_laurent_sum_eq_zero

run_cmd do
  let checked := #[
  ]
  for name in checked do
    let info ← getConstInfo name
    if (info.type.find? (·.isConstOf ``Projective.DifferentialForms.MacaulayCutoff)).isSome then
      throwError "{name} requires the cited Macaulay cutoff"

run_cmd do
  let env ← getEnv
  let roots := #[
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
