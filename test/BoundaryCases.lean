import PoleReduction.Arithmetic

/-! # Boundary cases, the quartic example, and Frobenius precision -/

open Projective

example (p m : Nat) : poleExponent p 1 m = 0 :=
  poleExponent_eq_zero_of_dim_le_one (by omega)

example (p n : Nat) : poleExponent p n 1 = 0 := by
  simp [poleExponent]

example {p n : Nat} (hp : p.Prime) (hn : 1 <= n) (hnp : n < p) :
    And (poleExponent p n (n * p + 1) = n - 1)
      (padicValNat p (Nat.factorial (n * p)) = n) :=
  poleExponent_first_improvement hp hn hnp

example : And (poleExponent 5 3 16 = 2)
    (padicValNat 5 (Nat.factorial 15) = 3) := by
  simpa using poleExponent_first_improvement (p := 5) (n := 3)
    (by decide) (by decide) (by decide)

example {t : ℕ} (ht : 1 ≤ t) :
    poleExponent 5 3 (5 * t) = min 2 (t - 1) + poleExponent 5 3 t := by
  simpa using poleExponent_prime_mul (p := 5) (n := 3) (by decide) ht

example {t : ℕ} (ht : 1 ≤ t) : poleExponent 5 3 (5 * t) ≤ t - 1 :=
  poleExponent_prime_mul_le (by decide) (by decide) ht

example : frobeniusGap 5 3 3 = 0 ∧ frobeniusGap 5 3 4 = 1 := by decide

example : frobeniusGap 5 3 5 = frobeniusGap 5 3 6 ∧
    frobeniusGap 5 3 7 = frobeniusGap 5 3 6 + 1 := by decide

example {s t : ℕ} (hst : s ≤ t) : frobeniusGap 5 3 s ≤ frobeniusGap 5 3 t :=
  frobeniusGap_monotone (by decide) (by decide) hst

example {r t : ℕ} (ht : 5 ^ r ≤ t) : r ≤ frobeniusGap 5 3 t :=
  frobeniusGap_ge_of_pow_le (by decide) (by decide) ht

example (p t : ℕ) : frobeniusGap p 0 t = t - 1 := by
  rw [frobeniusGap, poleExponent_eq_zero_of_dim_le_one (by omega), Nat.sub_zero]

example {i : ℕ} (hi : 6 ≤ i) : 5 ≤ 3 - 1 + i - poleExponent 5 3 (5 * (3 + i)) := by
  exact frobenius_precision_tail (p := 5) (n := 3) (m := 3) (k := 6)
    (by decide) (by decide) (by decide) (by decide) i hi
