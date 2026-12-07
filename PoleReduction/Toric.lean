import PoleReduction.Toric.CompactLatticeTransfer
import PoleReduction.Toric.ToricFan
import PoleReduction.Toric.SmoothFanExistence
import PoleReduction.Toric.ToricChartGluing
import PoleReduction.Toric.CartierCharacterData
import PoleReduction.Toric.ToricSchemeGluing
import PoleReduction.Toric.ToricProperAtlas
import PoleReduction.Toric.ToricOriginSection
import PoleReduction.Toric.ToricLogFrames
import PoleReduction.Toric.ToricAdaptedCover
import PoleReduction.Toric.ToricFaceFibers
import PoleReduction.Toric.ToricChartTransversality
import PoleReduction.Toric.ToricFixedPointEvaluation
import PoleReduction.Toric.ToricOriginSection
import PoleReduction.Toric.TorusControlledPrecision
import PoleReduction.Toric.ToricLogarithmicDifferential
import PoleReduction.Toric.ToricAmbientCoefficient
import PoleReduction.Toric.ToricSupport
import PoleReduction.Toric.ToricSmallPole
import PoleReduction.Toric.ToricLineExample
import PoleReduction.Toric.AugmentedCech
import PoleReduction.Toric.ConvexNerve
import PoleReduction.Toric.ToricCechVanishing
import PoleReduction.Toric.ToricWeightPolytope
import PoleReduction.Toric.ToricChartSections
import PoleReduction.Toric.ToricRefinementComparison
import PoleReduction.Toric.ToricFormRows
import PoleReduction.Toric.ToricSectionComparison
import PoleReduction.Toric.ToricAmbientLift
import PoleReduction.Toric.ToricLogRepresentative
import PoleReduction.Toric.ToricPoleBound
import PoleReduction.Toric.ToricTheorem
import PoleReduction.DifferentialForms.FiniteCechCoverComparison

/-!
# Toric pole reduction: results proved so far

The general toric all-pole theorem is not formalized yet. This module collects what is.

* `Projective.ToricChart.SmoothFan.overlapEquiv`: the monomial changes of coordinates
  identify the principal-open overlap of two smooth cone charts.
* `Projective.ToricChart.SmoothFan.toricAdaptedCover_isAdapted` and
  `Projective.ToricChart.SmoothFan.toricLogChartModel`: over a domain with an injective
  coefficient map to a field, refinements of the smooth fan charts form an adapted cover.
  Every intersection has a logarithmic chart model. Face nondegeneracy makes the pieces
  cover every cone chart (`Projective.ToricChart.SmoothFan.span_pieces_eq_top`).
* `Projective.ToricChart.SmoothFan.toric_commonResidue`: the common residue theorem for
  this toric cover, under the arithmetic hypotheses of the common residue theorem.
* `Projective.ToricChart.faceNondegenerate_of_geometricFibers`: over a discrete
  valuation ring, nondegeneracy on both geometric fibers gives face nondegeneracy.
* `Projective.ToricChart.constantCoeff_chartPolynomial` and
  `Projective.ToricChart.aeval_chartPolynomial_units`: a minimizing lattice point gives
  the fixed-section coefficient and the torus evaluation of a smooth cone chart equation.
* `Projective.ToricChart.chartTransverse_of_faceNondegenerate`: for a lattice basis and
  a support point minimizing every ray, face nondegeneracy gives a transverse chart equation.
* `Projective.ToricChart.span_coverElement_eq_top`: a transverse equation gives a
  principal-open refinement of the chart.
* `Projective.ToricChart.formallySmooth_quotient_of_isUnit_pderiv` and
  `Projective.ToricChart.coverLogChartData`: a unit non-boundary partial derivative gives
  formal smoothness over the boundary polynomial ring. Over a domain, a nonzero equation
  also gives logarithmic chart data.
* `Projective.AugmentedCech`: cone contraction, Mayer-Vietoris, and relative Cech exactness.
* `Projective.ConvexNerve`: acyclicity of finite polyhedral cone covers of convex sets.
* `Projective.DifferentialForms.torus_dividedNumerator_reduction`: one controlled reduction step
  in the sense of Costa, Harvey and Kedlaya (CHK) on the open torus complement.
* `Projective.ToricFixedPoint.atOrigin_eq_of_logarithmic_boundary` and
  `Projective.ToricFixedPoint.ambientCoefficient_integral_of_logarithmic_boundary`: locally,
  evaluating logarithmic top-form coefficients at the fixed point of a principal chart
  recovers an integral ambient coefficient. The global ambient correction is not formalized.
* `Projective.Toric.supportedIn_raisePole`: Newton support of Laurent numerators.
* `Projective.Toric.smallPole_poleExponent_boundedRepresentative`: the toric statement in the
  range `m ≤ N`.
* `Projective.DifferentialForms.toricLine_allPole_identity`: the all-pole identity for
  `f = 1 - x` and `g = 1` over a field of characteristic zero.
-/
