import PoleReduction.DifferentialForms.SheafCechComparison
import PoleReduction.Toric.ToricNefVanishing

/-!
# Integral toric nef vanishing

For compatible minimizing characters over a commutative ring, inverse section maps
identify the numerator complex with the ordered Cech total of the line sheaf.
Affine intersections and quasicoherence give its acyclic-cover comparison.
Supported primitives then imply vanishing of positive sheaf cohomology.

The public constructions are `Projective.ToricChart.SmoothFan.toricNumeratorCechIso`
and `Projective.ToricChart.SmoothFan.toric_line_vanishing`.
They include the singleton zero polytope and require no nondegeneracy hypothesis.
-/
