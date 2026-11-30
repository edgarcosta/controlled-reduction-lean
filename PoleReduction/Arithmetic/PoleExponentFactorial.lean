import PoleReduction.Arithmetic.PoleExponentDigits
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Exact comparison with the factorial denominator

The first strict improvement occurs at pole order `n * p + 1`, for every
prime and every positive dimension. If `n < p`, the two exponents there
are `n - 1` and `n`. This is an arithmetic comparison of upper bounds,
not an optimality assertion for any geometric lattice.
-/

namespace Projective

/-- Before the first capped valuation, the pole bound is the factorial bound. -/
theorem poleExponent_eq_factorial_of_le_mul {p n m : Nat}
    (hp : p.Prime) (hn : 1 <= n) (hm : 1 <= m) (hmp : m <= n * p) :
    poleExponent p n m = padicValNat p (Nat.factorial (m - 1)) := by
  let : Fact p.Prime := Fact.mk hp
  rw [padicValNat_factorial (p := p) (b := m)
    ((Nat.log_le_self p (m - 1)).trans_lt (by omega))]
  unfold poleExponent
  apply Finset.sum_congr rfl
  intro j hj
  have hj1 : 1 <= j := (Finset.mem_Ico.mp hj).1
  have hpow : p <= p ^ j := Nat.le_self_pow (by omega) p
  have hmul : n * p <= n * p ^ j := Nat.mul_le_mul_left n hpow
  have hdiv : (m - 1) / p ^ j < n := by
    apply (Nat.div_lt_iff_lt_mul (pow_pos hp.pos j)).mpr
    omega
  exact min_eq_right (by omega)

/-- Beyond the first capped valuation, the comparison is strictly better. -/
theorem poleExponent_lt_factorial_of_mul_lt {p n m : Nat}
    (hp : p.Prime) (hn : 1 <= n) (hm : 1 <= m) (hpm : n * p < m) :
    poleExponent p n m < padicValNat p (Nat.factorial (m - 1)) := by
  let : Fact p.Prime := Fact.mk hp
  rw [padicValNat_factorial (p := p) (b := m)
    ((Nat.log_le_self p (m - 1)).trans_lt (by omega))]
  unfold poleExponent
  refine Finset.sum_lt_sum (fun j _ => min_le_right (n - 1) ((m - 1) / p ^ j)) ?_
  have hnp : p <= n * p := Nat.le_mul_of_pos_left p hn
  have hp2 : 2 <= p := hp.two_le
  refine Exists.intro 1 (And.intro (Finset.mem_Ico.mpr (And.intro le_rfl (by omega))) ?_)
  rw [pow_one]
  have hdiv : n <= (m - 1) / p := by
    apply (Nat.le_div_iff_mul_le hp.pos).mpr
    omega
  exact (min_le_left _ _).trans_lt (by omega)

/-- The precise range in which the pole and factorial upper bounds agree. -/
theorem poleExponent_eq_factorial_iff {p n m : Nat}
    (hp : p.Prime) (hn : 1 <= n) (hm : 1 <= m) :
    poleExponent p n m = padicValNat p (Nat.factorial (m - 1)) <-> m <= n * p := by
  refine Iff.intro ?_ (poleExponent_eq_factorial_of_le_mul hp hn hm)
  intro heq
  by_contra h
  exact (poleExponent_lt_factorial_of_mul_lt hp hn hm (Nat.lt_of_not_ge h)).ne heq

/-- For `p > n`, the first improvement removes exactly one factor of `p`. -/
theorem poleExponent_first_improvement {p n : Nat}
    (hp : p.Prime) (hn : 1 <= n) (hnp : n < p) :
    And (poleExponent p n (n * p + 1) = n - 1)
      (padicValNat p (Nat.factorial (n * p)) = n) := by
  let : Fact p.Prime := Fact.mk hp
  have hExp := poleExponent_eq_digit_of_lt (m := n * p + 1)
    (h := 1) (b := n) (r := 0) hp hnp (by omega) hn hnp
    (by simpa using hp.pos) (by simp)
  have hzero : padicValNat p (Nat.factorial n) = 0 := by
    have h := padicValNat_factorial_mul_add (p := p) (n := n) 0 hnp
    simpa using h
  refine And.intro (by simpa using hExp) ?_
  rw [Nat.mul_comm n p, padicValNat_factorial_mul, hzero, Nat.zero_add]

end Projective
