import PoleReduction.Arithmetic.PoleDenominators
import PoleReduction.Arithmetic.PoleExponentDigits
import PoleReduction.Arithmetic.PoleExponentFactorial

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

This module imports only Mathlib.
-/
