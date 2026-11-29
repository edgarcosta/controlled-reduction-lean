import PoleReduction.Projective.GeometricPoleBounds
import PoleReduction.Projective.GriffithsCohomologyBasis
import Projective.ToricFixedPointEvaluation
import Projective.TorusCHKPrecision
import PoleReduction.Arithmetic.PoleExponentFactorial
import Projective.ToricLogarithmicDifferential
import Projective.ToricAmbientCoefficient
import Projective.ToricSupport
import Projective.ToricSmallPole
import Projective.ToricLineExample

/-!
# Projective pole denominators and toric progress

The geometric representative is `Projective.Hypersurface.wittAllPoleBoundedRepresentative`.
The coordinate bound is
`Projective.DifferentialForms.complementGeometric_leastClearingExponent_le_all_poleExponent`.

The added toric endpoints cover the actual local ambient-coefficient calculation,
Newton support, the bounded input range, and the explicit all-pole line example.
The common SNC theorem and the general toric all-pole theorem remain open;
Section 9 of `text/main.tex` lists the missing formal statements.
-/
