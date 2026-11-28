import Projective.PoleDenominators
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Zero range and leading-digit formula for the pole exponent

The exponent `poleExponent p n m` vanishes exactly when `m ≤ p` or `n ≤ 1`.
For `m > p` write `m - 1 = b * p ^ h + r` with `1 ≤ b < p` and `r < p ^ h`.
When `n - 1 ≤ p`, in particular when `p > n`, the exponent equals
`(h - 1) * (n - 1) + min (n - 1) b`. This is the comparison paragraph after
Example A.4 in `appendix-pole-denominators.tex`.
-/

namespace Projective

open scoped BigOperators

/-- The exponent vanishes in the zero range `m ≤ p`. -/
theorem poleExponent_eq_zero_of_le {p n m : ℕ} (hp : 1 < p) (hm : m ≤ p) :
    poleExponent p n m = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have hj1 : j ≠ 0 := by simp at hj; omega
  have : (m - 1) / p ^ j = 0 :=
    Nat.div_eq_of_lt ((show m - 1 < p by omega).trans_le (Nat.le_self_pow hj1 p))
  simp [this]

/-- The exponent vanishes in projective dimension at most one. -/
theorem poleExponent_eq_zero_of_dim_le_one {p n m : ℕ} (hn : n ≤ 1) :
    poleExponent p n m = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  simp [show n - 1 = 0 by omega]

/-- Above the zero range the exponent is positive when `n ≥ 2`. -/
theorem poleExponent_pos {p n m : ℕ} (hp : 1 < p) (hn : 2 ≤ n) (hm : p < m) :
    0 < poleExponent p n m := by
  have h1 : 1 ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hdiv : 1 ≤ (m - 1) / p ^ 1 := by
    rw [pow_one, Nat.le_div_iff_mul_le (by omega)]; omega
  calc
    0 < min (n - 1) ((m - 1) / p ^ 1) := lt_min (by omega) hdiv
    _ ≤ poleExponent p n m :=
      Finset.single_le_sum (f := fun j => min (n - 1) ((m - 1) / p ^ j))
        (fun _ _ => Nat.zero_le _) h1

/-- The exact zero range of the exponent. -/
theorem poleExponent_eq_zero_iff {p n m : ℕ} (hp : 1 < p) :
    poleExponent p n m = 0 ↔ m ≤ p ∨ n ≤ 1 := by
  constructor
  · intro h
    by_contra hc
    exact (poleExponent_pos hp (by omega) (by omega)).ne' h
  · rintro (hm | hn)
    · exact poleExponent_eq_zero_of_le hp hm
    · exact poleExponent_eq_zero_of_dim_le_one hn

/-- The leading-digit formula. Write `m - 1 = b * p ^ h + r` with `1 ≤ b < p`,
`r < p ^ h` and `h ≥ 1` (equivalently `m > p`). If `n - 1 ≤ p`, the levels
`j < h` each contribute `n - 1`, level `h` contributes `min (n - 1) b`, and
higher levels contribute nothing. -/
theorem poleExponent_eq_digit {p n m h b r : ℕ} (hp : 1 < p) (hnp : n - 1 ≤ p)
    (hh : 1 ≤ h) (hb : 1 ≤ b) (hbp : b < p) (hr : r < p ^ h)
    (hm : m - 1 = b * p ^ h + r) :
    poleExponent p n m = (h - 1) * (n - 1) + min (n - 1) b := by
  have hp0 : 0 < p := by omega
  have hph : 0 < p ^ h := pow_pos hp0 h
  have hhp : h < p ^ h := Nat.lt_pow_self hp
  have hbph : p ^ h ≤ b * p ^ h := Nat.le_mul_of_pos_left _ hb
  have hhm : h + 1 ≤ m := by omega
  have htop : m - 1 < p ^ (h + 1) := by
    calc m - 1 < b * p ^ h + p ^ h := by omega
      _ = (b + 1) * p ^ h := by ring
      _ ≤ p * p ^ h := Nat.mul_le_mul_right _ hbp
      _ = p ^ (h + 1) := by ring
  unfold poleExponent
  rw [← Finset.sum_Ico_consecutive _ hh (by omega : h ≤ m),
    ← Finset.sum_Ico_consecutive _ (Nat.le_succ h) hhm, Nat.Ico_succ_singleton,
    Finset.sum_singleton]
  have hlow : ∀ j ∈ Finset.Ico 1 h, min (n - 1) ((m - 1) / p ^ j) = n - 1 := by
    intro j hj
    obtain ⟨_, hjh⟩ := Finset.mem_Ico.mp hj
    apply min_eq_left
    rw [Nat.le_div_iff_mul_le (pow_pos hp0 j)]
    have hsplit : p ^ h = p ^ j * p ^ (h - j) := by
      rw [← pow_add]; congr 1; omega
    have hpow : p ≤ p ^ (h - j) := Nat.le_self_pow (by omega) p
    calc (n - 1) * p ^ j ≤ p ^ (h - j) * p ^ j := Nat.mul_le_mul_right _ (hnp.trans hpow)
      _ = p ^ h := by rw [hsplit, mul_comm]
      _ ≤ m - 1 := by omega
  have hmid : (m - 1) / p ^ h = b := by
    rw [hm, add_comm, Nat.add_mul_div_right _ _ hph, Nat.div_eq_of_lt hr, zero_add]
  have hhigh : ∀ j ∈ Finset.Ico (h + 1) m, min (n - 1) ((m - 1) / p ^ j) = 0 := by
    intro j hj
    obtain ⟨hj, _⟩ := Finset.mem_Ico.mp hj
    rw [Nat.div_eq_of_lt (htop.trans_le (Nat.pow_le_pow_right hp0 hj)), min_zero]
  rw [Finset.sum_congr rfl hlow, Finset.sum_congr rfl hhigh, hmid, Finset.sum_const,
    Nat.card_Ico, smul_eq_mul, Finset.sum_const_zero, add_zero]

/-- The leading-digit formula in the printed range `p > n`, for a prime `p`. -/
theorem poleExponent_eq_digit_of_lt {p n m h b r : ℕ} (hp : p.Prime) (hnp : n < p)
    (hh : 1 ≤ h) (hb : 1 ≤ b) (hbp : b < p) (hr : r < p ^ h)
    (hm : m - 1 = b * p ^ h + r) :
    poleExponent p n m = (h - 1) * (n - 1) + min (n - 1) b :=
  poleExponent_eq_digit hp.one_lt (by omega) hh hb hbp hr hm

/-- The leading-digit decomposition exists for every `m > p`: take
`h = Nat.log p (m - 1)`, `b` the leading base-`p` digit of `m - 1` and `r` the rest. -/
theorem exists_digit_decomposition {p m : ℕ} (hp : 1 < p) (hm : p < m) :
    let h := Nat.log p (m - 1)
    1 ≤ h ∧ 1 ≤ (m - 1) / p ^ h ∧ (m - 1) / p ^ h < p ∧ (m - 1) % p ^ h < p ^ h ∧
      m - 1 = (m - 1) / p ^ h * p ^ h + (m - 1) % p ^ h := by
  intro h
  have hm1 : m - 1 ≠ 0 := by omega
  have hph : 0 < p ^ h := pow_pos (by omega) h
  refine ⟨Nat.log_pos hp (by omega), ?_, ?_, Nat.mod_lt _ hph, ?_⟩
  · exact (Nat.one_le_div_iff hph).mpr (Nat.pow_log_le_self p hm1)
  · rw [Nat.div_lt_iff_lt_mul hph, ← pow_succ']
    exact Nat.lt_pow_succ_log_self hp _
  · exact (Nat.div_add_mod' _ _).symm

/-- The leading-digit formula with `h = Nat.log p (m - 1)`, for `m > p`. -/
theorem poleExponent_eq_log {p n m : ℕ} (hp : 1 < p) (hnp : n - 1 ≤ p) (hm : p < m) :
    poleExponent p n m =
      (Nat.log p (m - 1) - 1) * (n - 1) + min (n - 1) ((m - 1) / p ^ Nat.log p (m - 1)) := by
  obtain ⟨hh, hb, hbp, hr, hdec⟩ := exists_digit_decomposition hp hm
  exact poleExponent_eq_digit hp hnp hh hb hbp hr hdec

end Projective
