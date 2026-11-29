import PoleReduction.Projective.GriffithsPrecision
import PoleReduction.DifferentialForms.FrobeniusColumnPrecision

/-!
# Coordinates in a Griffiths basis

For a smooth nonzero homogeneous equation of positive degree, with `p ∤ d` and
`N ≤ p`, multiplying by `p ^ poleExponent p N m` clears every coordinate of an
integral numerator class of pole order at most `m` in the selected Griffiths basis.

* `Projective.DifferentialForms.wittGriffithsCohomologyBasis`: the basis.
* `Projective.DifferentialForms.mem_wittGriffithsNumeratorLattice_iff_coordinates`: membership
  in the numerator lattice is integrality of the coordinates.
* `Projective.DifferentialForms.griffithsPhi`: the least coordinate-clearing exponent.
* `Projective.DifferentialForms.griffithsPhi_le_poleExponent`: the all-pole precision bound.
* `Projective.DifferentialForms.griffithsPhi_le_log`: its explicit leading-digit form.
* `Projective.DifferentialForms.griffithsPhi_le_log_sum`: comparison with Costa's Proposition 1.8.
* `Projective.FrobeniusColumn.column_precision`: normalized Frobenius column precision,
  conditional on the cited expansion and integral scaled reduction maps.
-/
