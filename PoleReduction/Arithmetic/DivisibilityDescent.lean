import Mathlib.Data.Nat.PadicValNat

/-!
# Descent of divisibility by powers of `p` to the integers

Let `R` be a domain in which `p` is nonzero and not a unit, and in which every integer
prime to `p` is a unit. Then `p ^ s` divides an integer `z` in `R` only if it divides
`z` in `ℤ`: write `z = p ^ v * u` with `u` prime to `p`, and note that `p ^ s ∣ p ^ v`
in `R` forces `s ≤ v`, since otherwise `p` would divide the unit `u`.
The Witt vectors of a field of characteristic `p` satisfy these hypotheses.
-/

namespace Projective.FrobeniusPrecision

variable {R : Type*} [CommRing R] [IsDomain R]

/-- If `p ^ s` divides the image of a natural number `z` in `R`, it divides `z`. -/
theorem nat_pow_dvd_of_cast_dvd {p : ℕ} (hp : 1 < p) (hp0 : (p : R) ≠ 0)
    (hpunit : ¬IsUnit (p : R)) (hunit : ∀ n : ℕ, ¬p ∣ n → IsUnit (n : R))
    {s z : ℕ} (h : (p : R) ^ s ∣ (z : R)) : p ^ s ∣ z := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact dvd_zero _
  have hfac := Nat.pow_padicValNat_mul_divMaxPow p z
  by_cases hsv : s ≤ padicValNat p z
  · rw [← hfac]
    exact (Nat.pow_dvd_pow p hsv).mul_right _
  · exfalso
    obtain ⟨u, hu⟩ := hunit _ (Nat.not_dvd_divMaxPow hp hz)
    obtain ⟨c, hc⟩ := h
    have hcast : (z : R) = (p : R) ^ padicValNat p z * (z.divMaxPow p : R) := by
      rw [← Nat.cast_pow, ← Nat.cast_mul, hfac]
    have hsplit : (p : R) ^ s =
        (p : R) ^ padicValNat p z * (p : R) ^ (s - padicValNat p z) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hcast, hsplit, mul_assoc] at hc
    have hcancel := mul_left_cancel₀ (pow_ne_zero _ hp0) hc
    apply hpunit
    apply isUnit_of_dvd_unit _ u.isUnit
    rw [hu, hcancel]
    exact (dvd_pow_self _ (by omega)).mul_right _

/-- If `p ^ s` divides the image of an integer `z` in `R`, it divides `z` in `ℤ`.
Together with integrality, this is what recovering an integer from a residue in `R` needs. -/
theorem int_pow_dvd_of_cast_dvd {p : ℕ} (hp : 1 < p) (hp0 : (p : R) ≠ 0)
    (hpunit : ¬IsUnit (p : R)) (hunit : ∀ n : ℕ, ¬p ∣ n → IsUnit (n : R))
    {s : ℕ} {z : ℤ} (h : (p : R) ^ s ∣ (z : R)) : (p : ℤ) ^ s ∣ z := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · have hn : (p : R) ^ s ∣ (n : R) := by exact_mod_cast h
    exact_mod_cast nat_pow_dvd_of_cast_dvd hp hp0 hpunit hunit hn
  · have hn : (p : R) ^ s ∣ (n : R) := by
      rwa [Int.cast_neg, dvd_neg, Int.cast_natCast] at h
    rw [Int.dvd_neg]
    exact_mod_cast nat_pow_dvd_of_cast_dvd hp hp0 hpunit hunit hn

end Projective.FrobeniusPrecision
