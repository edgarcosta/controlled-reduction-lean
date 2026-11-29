import Projective.GeometricPoleBounds
import Projective.GriffithsCohomologyBasis
import Projective.ToricFixedPointEvaluation
import Projective.TorusCHKPrecision
import Projective.PoleExponentFactorial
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
their exact missing statements are recorded in `OPEN-GAPS.txt`.
-/
