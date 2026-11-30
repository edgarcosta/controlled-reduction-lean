import PoleReduction.Arithmetic.PoleExponentDigits
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Precision of the Frobenius expansion

The ambient projective dimension is `n`. Multiplication by `p` shifts the pole exponent
sum. When `n < p`, successive Frobenius pole orders change the exponent by zero or one,
so their numerator divisibilities pay for reduction and the remaining precision is monotone.

The cutoff `t ≥ p ^ r` guarantees at least `r` remaining digits. It is a coarse, elementary
witness for convergence; it is not intended to compete with the logarithmic cutoff in
Costa's thesis, Chapter 1, equation (1.9). The case analysis for monotonicity uses the
leading-digit formula `poleExponent_eq_digit`.
-/

namespace Projective

open scoped BigOperators

/-- Enlarging the summation interval only adds zero terms. -/
private theorem poleExponent_eq_sum_of_le {p n m M : ℕ} (hp : 1 < p)
    (hmM : m ≤ M) :
    poleExponent p n m = ∑ j ∈ Finset.Ico 1 M, min (n - 1) ((m - 1) / p ^ j) := by
  unfold poleExponent
  apply Finset.sum_subset
  · intro j hj
    obtain ⟨hj1, hjm⟩ := Finset.mem_Ico.mp hj
    exact Finset.mem_Ico.mpr ⟨hj1, hjm.trans_le hmM⟩
  · intro j hj hjm
    have hmj : m ≤ j := by
      have hj1 := (Finset.mem_Ico.mp hj).1
      by_contra h
      exact hjm (Finset.mem_Ico.mpr ⟨hj1, by omega⟩)
    have hpow : j < p ^ j := Nat.lt_pow_self hp
    have hdiv : (m - 1) / p ^ j = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv]

/-- The exponent is monotone in the pole order, for every base and dimension. -/
theorem poleExponent_monotone (p N : ℕ) : Monotone (poleExponent p N) := by
  intro a b hab
  unfold poleExponent
  calc
    (∑ j ∈ Finset.Ico 1 a, min (N - 1) ((a - 1) / p ^ j)) ≤
        ∑ j ∈ Finset.Ico 1 a, min (N - 1) ((b - 1) / p ^ j) := by
      apply Finset.sum_le_sum
      intro j _
      exact min_le_min le_rfl (Nat.div_le_div_right (by omega : a - 1 ≤ b - 1))
    _ ≤ ∑ j ∈ Finset.Ico 1 b, min (N - 1) ((b - 1) / p ^ j) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨hj1, hja⟩ := Finset.mem_Ico.mp hj
        exact Finset.mem_Ico.mpr ⟨hj1, hja.trans_le hab⟩
      · intro j _ _
        exact Nat.zero_le _

/-- Multiplication of a positive pole index by the base shifts the exponent sum.
Primality is not needed: the identity holds for every base greater than one. -/
theorem poleExponent_prime_mul {p n t : ℕ} (hp : 1 < p) (ht : 1 ≤ t) :
    poleExponent p n (p * t) = min (n - 1) (t - 1) + poleExponent p n t := by
  have hmul : 2 * t ≤ p * t := Nat.mul_le_mul_right t (by omega)
  have hpt : 1 ≤ p * t := by omega
  have htm : t ≤ p * t - 1 := by omega
  have hdiv : (p * t - 1) / p = t - 1 := by
    simpa using Nat.mul_sub_div 0 p t (by omega : 0 < p * t)
  calc
    poleExponent p n (p * t) =
        ∑ j ∈ Finset.Ico 0 (p * t - 1),
          min (n - 1) ((p * t - 1) / p ^ (j + 1)) := by
      unfold poleExponent
      symm
      simpa [Nat.sub_add_cancel hpt] using
        Finset.sum_Ico_add' (fun j => min (n - 1) ((p * t - 1) / p ^ j))
          0 (p * t - 1) 1
    _ = ∑ j ∈ Finset.Ico 0 (p * t - 1), min (n - 1) ((t - 1) / p ^ j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
    _ = min (n - 1) (t - 1) +
        ∑ j ∈ Finset.Ico 1 (p * t - 1), min (n - 1) ((t - 1) / p ^ j) := by
      rw [← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 1)
        (by omega : 1 ≤ p * t - 1)]
      simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, pow_zero, Nat.div_one]
    _ = min (n - 1) (t - 1) + poleExponent p n t := by
      rw [poleExponent_eq_sum_of_le hp htm]

/-- The pole exponent increases by at most one when the pole order increases by one. -/
private theorem poleExponent_succ_step {p n k : ℕ} (hp : 1 < p) (hnp : n < p) :
    poleExponent p n k ≤ poleExponent p n (k + 1) ∧
      poleExponent p n (k + 1) ≤ poleExponent p n k + 1 := by
  by_cases hk : k ≤ p
  · have hkzero := poleExponent_eq_zero_of_le (n := n) hp hk
    rw [hkzero, Nat.zero_add]
    refine ⟨Nat.zero_le _, ?_⟩
    by_cases hkp : k + 1 ≤ p
    · rw [poleExponent_eq_zero_of_le hp hkp]
      omega
    · have hkp_eq : k = p := by omega
      subst k
      have hformula := poleExponent_eq_digit (p := p) (n := n) (m := p + 1)
        (h := 1) (b := 1) (r := 0) hp (by omega) (by omega) (by omega) hp
        (by simpa using (show 0 < p by omega)) (by simp)
      rw [hformula]
      simp
  · have hpk : p < k := by omega
    let h := Nat.log p (k - 1)
    let b := (k - 1) / p ^ h
    let r := (k - 1) % p ^ h
    have hdecomp := exists_digit_decomposition hp hpk
    change 1 ≤ h ∧ 1 ≤ b ∧ b < p ∧ r < p ^ h ∧
      k - 1 = b * p ^ h + r at hdecomp
    obtain ⟨hh, hb, hbp, hr, hdec⟩ := hdecomp
    have hformula := poleExponent_eq_digit hp (show n - 1 ≤ p by omega)
      hh hb hbp hr hdec
    by_cases hrlow : r + 1 < p ^ h
    · -- No carry: the leading digit, and hence the exponent, stays unchanged.
      have hformula' := poleExponent_eq_digit (p := p) (n := n) (m := k + 1)
        (h := h) (b := b) (r := r + 1) hp (by omega) hh hb hbp hrlow (by omega)
      rw [hformula, hformula']
      exact ⟨le_rfl, Nat.le_succ _⟩
    · have hr_eq : r + 1 = p ^ h := by omega
      by_cases hblow : b + 1 < p
      · -- A carry increments only the leading digit.
        have hdec' : (k + 1) - 1 = (b + 1) * p ^ h + 0 := by
          simp only [Nat.add_sub_cancel, add_mul, one_mul, add_zero]
          omega
        have hformula' := poleExponent_eq_digit (p := p) (n := n) (m := k + 1)
          (h := h) (b := b + 1) (r := 0) hp (by omega) hh (by omega) hblow
          (pow_pos (by omega : 0 < p) _) hdec'
        rw [hformula, hformula']
        constructor <;> omega
      · -- Full carry: the old leading digit is p - 1 and is already capped.
        have hb_eq : b + 1 = p := by omega
        have hk_eq : k = (b + 1) * p ^ h := by
          rw [add_mul, one_mul]
          omega
        have hdec' : (k + 1) - 1 = 1 * p ^ (h + 1) + 0 := by
          simp only [Nat.add_sub_cancel, one_mul, add_zero, pow_succ]
          calc
            k = (b + 1) * p ^ h := hk_eq
            _ = p ^ h * p := by rw [hb_eq, mul_comm]
        have hformula' := poleExponent_eq_digit (p := p) (n := n) (m := k + 1)
          (h := h + 1) (b := 1) (r := 0) hp (by omega) (by omega) (by omega) hp
          (pow_pos (by omega : 0 < p) _) hdec'
        have hbcap : n - 1 ≤ b := by omega
        have hmul : (h - 1) * (n - 1) + (n - 1) = h * (n - 1) := by
          calc
            (h - 1) * (n - 1) + (n - 1) = (h - 1 + 1) * (n - 1) := by ring
            _ = h * (n - 1) := by rw [Nat.sub_add_cancel hh]
        rw [hformula, hformula', min_eq_left hbcap, hmul]
        simp only [Nat.add_sub_cancel]
        have hmin : min (n - 1) 1 ≤ 1 := min_le_right _ _
        constructor <;> omega

/-- Multiplying successive positive pole orders by `p` changes the exponent by at most one. -/
private theorem poleExponent_prime_mul_step {p n t : ℕ} (hp : 1 < p)
    (hnp : n < p) (ht : 1 ≤ t) :
    poleExponent p n (p * t) ≤ poleExponent p n (p * (t + 1)) ∧
      poleExponent p n (p * (t + 1)) ≤ poleExponent p n (p * t) + 1 := by
  rw [poleExponent_prime_mul hp ht, poleExponent_prime_mul hp (by omega : 1 ≤ t + 1)]
  have hstep := poleExponent_succ_step (k := t) hp hnp
  by_cases htn : t < n
  · have htzero := poleExponent_eq_zero_of_le (n := n) hp (show t ≤ p by omega)
    have htszero := poleExponent_eq_zero_of_le (n := n) hp (show t + 1 ≤ p by omega)
    rw [htzero, htszero]
    constructor <;> omega
  · have hcap : min (n - 1) (t - 1) = n - 1 := min_eq_left (by omega)
    have hcap' : min (n - 1) ((t + 1) - 1) = n - 1 := min_eq_left (by omega)
    rw [hcap, hcap']
    constructor <;> omega

/-- In the range `n < p`, the Frobenius numerator pays for all pole reduction losses. -/
theorem poleExponent_prime_mul_le {p n t : ℕ} (hp : p.Prime) (hnp : n < p)
    (ht : 1 ≤ t) : poleExponent p n (p * t) ≤ t - 1 := by
  have h : ∀ k : ℕ, poleExponent p n (p * (k + 1)) ≤ k := by
    intro k
    induction k with
    | zero =>
      simpa using (poleExponent_eq_zero_of_le (p := p) (n := n)
        (m := p) hp.one_lt le_rfl).le
    | succ k ih =>
      have hstep := (poleExponent_prime_mul_step (t := k + 1) hp.one_lt hnp
        (by omega)).2
      simpa only [Nat.succ_eq_add_one] using
        hstep.trans (Nat.add_le_add_right ih 1)
  cases t with
  | zero => omega
  | succ k => simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using h k

/-- Guaranteed digits remaining after reducing the term of Frobenius pole order `p * t`. -/
def frobeniusGap (p n t : ℕ) : ℕ := (t - 1) - poleExponent p n (p * t)

/-- Each step of the guaranteed Frobenius precision gains either zero or one digit. -/
theorem frobeniusGap_succ {p n : ℕ} (hp : p.Prime) (hnp : n < p) (t : ℕ) :
    frobeniusGap p n (t + 1) = frobeniusGap p n t ∨
      frobeniusGap p n (t + 1) = frobeniusGap p n t + 1 := by
  by_cases ht : t = 0
  · subst t
    simp [frobeniusGap]
  · have htpos : 1 ≤ t := by omega
    have hstep := poleExponent_prime_mul_step hp.one_lt hnp htpos
    have hle := poleExponent_prime_mul_le hp hnp htpos
    have hle' := poleExponent_prime_mul_le hp hnp (show 1 ≤ t + 1 by omega)
    unfold frobeniusGap
    omega

/-- The guaranteed Frobenius precision is monotone when the ambient dimension is below `p`. -/
theorem frobeniusGap_monotone {p n : ℕ} (hp : p.Prime) (hnp : n < p) :
    Monotone (frobeniusGap p n) := by
  apply monotone_nat_of_le_succ
  intro t
  rcases frobeniusGap_succ hp hnp t with h | h <;> omega

/-- Iterated multiplication by the base adds at most `n - 1` to the exponent each time. -/
private theorem poleExponent_pow_succ_le {p n : ℕ} (hp : 1 < p) (r : ℕ) :
    poleExponent p n (p ^ (r + 1)) ≤ r * (n - 1) := by
  induction r with
  | zero =>
    simpa using (poleExponent_eq_zero_of_le (p := p) (n := n) (m := p) hp le_rfl).le
  | succ r ih =>
    have hp0 : 0 < p := by omega
    calc
      poleExponent p n (p ^ ((r + 1) + 1)) =
          min (n - 1) (p ^ (r + 1) - 1) + poleExponent p n (p ^ (r + 1)) := by
        rw [pow_succ', poleExponent_prime_mul hp (pow_pos hp0 _)]
      _ ≤ (n - 1) + r * (n - 1) := Nat.add_le_add (min_le_left _ _) ih
      _ = (r + 1) * (n - 1) := by ring

/-- An elementary Bernoulli bound in the form needed for the guaranteed precision. -/
private theorem frobenius_linear_le_pow {p n : ℕ} (hp : p.Prime) (hnp : n < p)
    (r : ℕ) : 1 + r + r * (n - 1) ≤ p ^ r := by
  have hcap : n - 1 + 2 ≤ p := by have := hp.two_le; omega
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      1 + (r + 1) + (r + 1) * (n - 1) =
          (1 + r + r * (n - 1)) + (n - 1 + 1) := by ring
      _ ≤ p ^ r + (n - 1 + 1) := Nat.add_le_add_right ih _
      _ ≤ p ^ r + p ^ r * (n - 1 + 1) :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (pow_pos hp.pos r)) _
      _ = p ^ r * (n - 1 + 2) := by ring
      _ ≤ p ^ r * p := Nat.mul_le_mul_left _ hcap
      _ = p ^ (r + 1) := (pow_succ p r).symm

/-- The explicit threshold `p ^ r` guarantees at least `r` digits after Frobenius reduction. -/
theorem frobeniusGap_ge_of_pow_le {p n r t : ℕ} (hp : p.Prime) (hnp : n < p)
    (ht : p ^ r ≤ t) : r ≤ frobeniusGap p n t := by
  have hexp := poleExponent_pow_succ_le (n := n) hp.one_lt r
  have hpower := frobenius_linear_le_pow hp hnp r
  have hgap : r ≤ frobeniusGap p n (p ^ r) := by
    unfold frobeniusGap
    rw [← pow_succ']
    omega
  exact hgap.trans (frobeniusGap_monotone hp hnp ht)

/-- Every required precision holds uniformly beyond an explicit finite threshold. -/
theorem frobeniusGap_eventually_ge {p n : ℕ} (hp : p.Prime) (hnp : n < p) (r : ℕ) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → r ≤ frobeniusGap p n t := by
  exact ⟨p ^ r, fun _ ht => frobeniusGap_ge_of_pow_le hp hnp ht⟩

/-- The guaranteed Frobenius precision tends to infinity. -/
theorem frobeniusGap_tendsto {p n : ℕ} (hp : p.Prime) (hnp : n < p) :
    Filter.Tendsto (frobeniusGap p n) Filter.atTop Filter.atTop := by
  exact Filter.tendsto_atTop_atTop.mpr (frobeniusGap_eventually_ge hp hnp)

/-- A single sufficient precision check controls every later term of the Frobenius expansion.
The test uses the upper bound `poleExponent`, so any reduction loss bounded by it also satisfies
Costa's condition (1.8). -/
theorem frobenius_precision_tail {p n m r k : ℕ} (hp : p.Prime) (hnp : n < p)
    (hm : 1 ≤ m) (hk : r ≤ frobeniusGap p n (m + k)) :
    ∀ i : ℕ, k ≤ i → r ≤ m - 1 + i - poleExponent p n (p * (m + i)) := by
  intro i hi
  have hgap := hk.trans (frobeniusGap_monotone hp hnp (Nat.add_le_add_left hi m))
  have hsub : m + i - 1 = m - 1 + i := by omega
  simpa only [frobeniusGap, hsub] using hgap

end Projective
