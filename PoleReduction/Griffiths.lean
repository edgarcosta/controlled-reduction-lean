import PoleReduction.Projective.GriffithsPrecision
import PoleReduction.DifferentialForms.KoszulResidueDimensions
import PoleReduction.DifferentialForms.RecursiveNondegenerateReduction
import PoleReduction.DifferentialForms.FrobeniusColumnPrecision
import PoleReduction.Projective.FrobeniusColumnWitt
import PoleReduction.Projective.DworkFrobeniusSeries
import PoleReduction.Projective.DworkFrobeniusCount
import PoleReduction.DifferentialForms.ControlledProjectiveReduction
import PoleReduction.DifferentialForms.FrobeniusPrecisionSummary
import PoleReduction.Projective.FrobeniusSummaryWitt
import PoleReduction.Projective.ThesisPublicEndpoints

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
* `Projective.DifferentialForms.witt_column_precision`: the actual Witt specialization.
* `Projective.DifferentialForms.witt_controlled_reduction`: controlled reduction,
  assuming the mixed-degree Macaulay cutoff; the smooth case needs no cutoff hypothesis.
* `Projective.DifferentialForms.mem_powerLattice_wittGriffithsNumeratorLattice_iff_coordinates`:
  lattice precision is coordinate divisibility in the Witt ring.
* `Projective.FrobeniusSummary.end_to_end_precision`: column and product precision,
  followed by conditional recovery of the integral Frobenius polynomial.
* `Projective.DifferentialForms.witt_end_to_end_precision`: the same over the Witt vectors,
  where descent of divisibility to the integers is proved.
* `Projective.DifferentialForms.witt_end_to_end_precision_newton`: recovery with the precisions
  chosen as in Costa's Section 1.6, by Newton identities and Hodge numbers.
-/
