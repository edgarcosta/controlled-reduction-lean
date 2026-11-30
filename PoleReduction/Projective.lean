import PoleReduction.DifferentialForms.ControlledExactCutoff
import PoleReduction.DifferentialForms.ControlledMissingCoordinates
import PoleReduction.Projective.WittAllPolePrecision
import PoleReduction.Projective.GeometricPoleBounds
import PoleReduction.Projective.InitialNumeratorPoleBound
import PoleReduction.Projective.IntegralQuotientComplements
import PoleReduction.Projective.ThesisFactorialPrecision

/-!
# Pole reduction on smooth projective hypersurfaces

Let `D` be a smooth hypersurface of positive degree in `ℙ^N` over the Witt vectors `W(k)` of a
perfect field of characteristic `p`. Every integral top form on the complement of `D` with pole
order at most `m`, multiplied by `p ^ poleExponent p N m`, equals an integral form with pole
order at most `N` plus an exact form over the fraction field.

* `Projective.Hypersurface.wittAllPoleBoundedRepresentative`: the statement above.
* `Projective.DifferentialForms.wittAllPoleGeometricClearing` and the
  `complement*_all_poleExponent_clears` theorems: the same bound as inclusions of submodules.
* `Projective.DifferentialForms.complementGeometric_leastClearingExponent_le_all_poleExponent`
  and `complementNumerator_leastClearingExponent_le_all_poleExponent`: the least clearing
  exponent is at most `poleExponent p N m`.

The Lean statements write `n + 1` for `N`.
-/
