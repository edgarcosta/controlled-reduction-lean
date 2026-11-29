import PoleReduction.Toric.ToricFixedPointEvaluation
import PoleReduction.Toric.TorusControlledPrecision
import PoleReduction.Toric.ToricLogarithmicDifferential
import PoleReduction.Toric.ToricAmbientCoefficient
import PoleReduction.Toric.ToricSupport
import PoleReduction.Toric.ToricSmallPole
import PoleReduction.Toric.ToricLineExample

/-!
# Toric pole reduction: results proved so far

The general toric all-pole theorem is not formalized yet. This module collects what is.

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
