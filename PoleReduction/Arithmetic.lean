import PoleReduction.Arithmetic.DivisibilityDescent
import PoleReduction.Arithmetic.FrobeniusNewtonPrecision
import PoleReduction.Arithmetic.FrobeniusProductPrecision
import PoleReduction.Arithmetic.FrobeniusWorkingPrecision
import PoleReduction.Arithmetic.NormalizedRecoveryBudget
import PoleReduction.Arithmetic.PoleDenominators
import PoleReduction.Arithmetic.PoleExponentAttained
import PoleReduction.Arithmetic.PoleExponentDigits
import PoleReduction.Arithmetic.PoleExponentFactorial
import PoleReduction.Arithmetic.PoleExponentFrobenius
import PoleReduction.Arithmetic.ThesisPrecisionTables
import PoleReduction.Arithmetic.ThesisRecoveryTables

/-!
# The pole exponent

For a prime `p`, an ambient dimension `N` and a pole order `m`, the exponent is
`Projective.poleExponent p N m = ∑ j ∈ Finset.Ico 1 m, min (N - 1) ((m - 1) / p ^ j)`.

* `Projective.padicValNat_prod_le_poleExponent`: a product of at most `N - 1` distinct
  positive integers below `m` has `p`-adic valuation at most `poleExponent p N m`.
* `Projective.poleExponent_eq_factorial_iff`: for `N, m ≥ 1`,
  `poleExponent p N m = v_p((m - 1)!)` exactly when `m ≤ N * p`.
* `Projective.poleExponent_first_improvement`: if `1 ≤ N < p`, then at `m = N * p + 1` the
  exponent is `N - 1` while `v_p((N * p)!) = N`.
* `Projective.poleExponent_prime_mul`: multiplication by `p` shifts the exponent sum.
* `Projective.poleExponent_prime_mul_le`: if `N < p`, the Frobenius numerator pays for reduction.
* `Projective.frobeniusGap_monotone`: the guaranteed remaining precision is monotone.
* `Projective.frobeniusGap_ge_of_pow_le`: `t ≥ p ^ r` guarantees at least `r` remaining digits.
* `Projective.frobeniusGap_tendsto`: the guaranteed remaining precision tends to infinity.
* `Projective.frobenius_precision_tail`: one sufficient check controls the entire discarded tail.
* `Projective.FrobeniusPrecision.frobeniusProduct_column_precision`: propagate column precisions.
* `Projective.FrobeniusPrecision.charpolyRev_coeff_congr_weighted`: refine coefficient precisions.
* `Projective.FrobeniusPrecision.polynomial_eq_of_common_residue`: recover integral coefficients.
* `Projective.FrobeniusPrecision.frobeniusProduct_recovers_integer_polynomial`: combine the steps.
* `Projective.FrobeniusColumn.workingPrecision`: the common modulus for the column computation.
* `Projective.ThesisPrecisionTables`: arithmetic certificates for Costa's Tables 1.1-1.3.
* `Projective.FrobeniusPrecision.int_pow_dvd_of_cast_dvd`: divisibility of an integer by `p ^ s`
  descends to `ℤ` from a domain where `p` is a nonzero nonunit and integers prime to `p` are units.
* `Projective.FrobeniusPrecision.low_coeff_eq_of_powerSum_sq_le`: recover low coefficients from
  residues by Newton identities and the Weil bound on power sums.
* `Projective.FrobeniusPrecision.hodgeBudget_le`: the column precision of each coefficient from
  the Hodge numbers.
* `Projective.ThesisPrecisionTables.table12_recovery_middle` and the other `*_recovery_*`
  theorems: the relative precisions of Costa's Tables 1.1-1.5 suffice to recover the polynomial.

This module imports only Mathlib.
-/
