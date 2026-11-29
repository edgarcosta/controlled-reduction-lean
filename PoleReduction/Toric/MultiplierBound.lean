import PoleReduction.DifferentialForms.ControlledRow
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # The guaranteed precision of a stored controlled row

Over a discrete valuation ring, `a_v` in Theorem 6.1 is the least normalized valuation
among the pole index `k` and the shifted exponents `v_i + w_i`, with `v(0) = ⊤`.
It is a natural number because `k ≠ 0`. The power `π ^ a_v` divides every stored
entry of row `v`, so an input error in `π ^ N` gives an error in `π ^ (N + a_v)`
before the division by `k`.
-/

namespace CHK

open scoped BigOperators

open IsDiscreteValuationRing

noncomputable section

variable {ι R : Type*} [Fintype ι] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The least valuation among `k` and the multipliers, in `ℕ∞`. -/
def multMinE (k : R) (m : ι → R) : ℕ∞ :=
  addVal R k ⊓ Finset.univ.inf fun i ↦ addVal R (m i)

/-- The guaranteed row precision `a_v` as a natural number. -/
def multMin (k : R) (m : ι → R) : ℕ := (multMinE k m).toNat

variable {k : R} (m : ι → R)

theorem multMinE_le_k : multMinE k m ≤ addVal R k := inf_le_left

theorem multMinE_le_shift (i : ι) : multMinE k m ≤ addVal R (m i) :=
  inf_le_right.trans (Finset.inf_le (Finset.mem_univ i))

theorem multMin_coe (hk : k ≠ 0) : (multMin k m : ℕ∞) = multMinE k m :=
  ENat.natCast_toNat (ne_top_of_le_ne_top ((addVal_eq_top_iff).not.mpr hk) (multMinE_le_k m))

theorem multMin_le_k (hk : k ≠ 0) : (multMin k m : ℕ∞) ≤ addVal R k :=
  (multMin_coe m hk).trans_le (multMinE_le_k m)

theorem multMin_le_shift (hk : k ≠ 0) (i : ι) : (multMin k m : ℕ∞) ≤ addVal R (m i) :=
  (multMin_coe m hk).trans_le (multMinE_le_shift m i)

/-- The minimum is attained by `k` or by one multiplier. -/
theorem multMin_attained (hk : k ≠ 0) :
    (multMin k m : ℕ∞) = addVal R k ∨ ∃ i, (multMin k m : ℕ∞) = addVal R (m i) := by
  rw [multMin_coe m hk, multMinE]
  rcases isEmpty_or_nonempty ι with hι | hι
  · left; simp [Finset.univ_eq_empty]
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf Finset.univ Finset.univ_nonempty
      (fun i ↦ addVal R (m i))
    rcases min_choice (addVal R k) (Finset.univ.inf fun i ↦ addVal R (m i)) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨i, h.trans hi⟩

/-- Divisibility by a power of a uniformizer is a lower bound on `addVal`. -/
theorem pow_dvd_iff_le_addVal {π : R} (hπ : Irreducible π) (n : ℕ) (x : R) :
    π ^ n ∣ x ↔ (n : ℕ∞) ≤ addVal R x := by
  rw [← addVal_le_iff_dvd, addVal_pow, addVal_uniformizer hπ, nsmul_eq_mul, mul_one]

/-- `a_v` is the largest exponent whose power divides `k` and every multiplier. -/
theorem pow_dvd_all_iff {π : R} (hπ : Irreducible π) (hk : k ≠ 0) (n : ℕ) :
    (π ^ n ∣ k ∧ ∀ i, π ^ n ∣ m i) ↔ n ≤ multMin k m := by
  simp only [pow_dvd_iff_le_addVal hπ]
  rw [← Nat.cast_le (α := ℕ∞), multMin_coe m hk, multMinE, le_inf_iff, Finset.le_inf_iff]
  simp

theorem pow_multMin_dvd_k {π : R} (hπ : Irreducible π) (hk : k ≠ 0) : π ^ multMin k m ∣ k :=
  ((pow_dvd_all_iff m hπ hk _).mpr le_rfl).1

theorem pow_multMin_dvd_shift {π : R} (hπ : Irreducible π) (hk : k ≠ 0) (i : ι) :
    π ^ multMin k m ∣ m i :=
  ((pow_dvd_all_iff m hπ hk _).mpr le_rfl).2 i

/-- All digits are kept when `π ^ s` divides every multiplier, `s = v(k)`. -/
theorem multMin_eq_of_dvd {π : R} (hπ : Irreducible π) (hk : k ≠ 0) (s : ℕ)
    (hs : (s : ℕ∞) = addVal R k) (h : ∀ i, π ^ s ∣ m i) : multMin k m = s := by
  apply le_antisymm
  · exact_mod_cast (multMin_le_k m hk).trans hs.ge
  · exact (pow_dvd_all_iff m hπ hk s).mp ⟨(pow_dvd_iff_le_addVal hπ s k).mpr hs.le, h⟩

/-- Conversely, `a_v = v(k)` forces `π ^ v(k)` to divide every multiplier. -/
theorem dvd_of_multMin_eq {π : R} (hπ : Irreducible π) (hk : k ≠ 0) (s : ℕ)
    (h : multMin k m = s) (i : ι) : π ^ s ∣ m i :=
  h ▸ pow_multMin_dvd_shift m hπ hk i

section Row

variable {s t : Finset (ι → ℤ)} (k : R) (w ν : ι → ℤ) (fits : ∀ v ∈ s, v + ν ∈ t)
  (A₀ : (t → R) →ₗ[R] (s → R)) (A : ι → (t → R) →ₗ[R] (s → R))

/-- The actual multipliers `v_i + w_i` of row `v`. -/
def shifts (v : s) : ι → R := fun i ↦ ((v.val i + w i : ℤ) : R)

theorem pow_dvd_storedRow {π : R} (hπ : Irreducible π) (hk : k ≠ 0) (v : s) (g : s → R) :
    π ^ multMin k (shifts w v) ∣ storedRow k w ν fits A₀ A v g :=
  dvd_storedRow k w ν fits A₀ A v g _ (pow_multMin_dvd_k _ hπ hk)
    (pow_multMin_dvd_shift (shifts w v) hπ hk)

/-- Every stored numerator entry of row `v` is divisible by `π ^ a_v`. -/
theorem pow_dvd_entry {π : R} (hπ : Irreducible π) (hk : k ≠ 0) (v : s) (u : s) :
    π ^ multMin k (shifts w v) ∣ entry (storedRow k w ν fits A₀ A v) u :=
  pow_dvd_storedRow k w ν fits A₀ A hπ hk v _

/-- An input error in `π ^ N` gives a numerator error in `π ^ (N + a_v)`. -/
theorem pow_dvd_storedRow_sub {π : R} (hπ : Irreducible π) (hk : k ≠ 0) (v : s) (N : ℕ)
    (g g' : s → R) (hg : ∀ u, π ^ N ∣ g u - g' u) :
    π ^ (N + multMin k (shifts w v)) ∣
      storedRow k w ν fits A₀ A v g - storedRow k w ν fits A₀ A v g' := by
  rw [← map_sub, row_as_sum]
  refine Finset.dvd_sum fun u _ ↦ ?_
  rw [pow_add, mul_comm (π ^ N)]
  exact mul_dvd_mul (pow_dvd_entry k w ν fits A₀ A hπ hk v u) (by simpa using hg u)

/-- With `v + w ∈ π ^ s`, `s = v(k)`, the numerator error lies in `π ^ (N + s)`. -/
theorem storedRow_full_digits {π : R} (hπ : Irreducible π) (hk : k ≠ 0) (v : s) (N n : ℕ)
    (hs : (n : ℕ∞) = addVal R k) (hv : ∀ i, π ^ n ∣ shifts w v i)
    (g g' : s → R) (hg : ∀ u, π ^ N ∣ g u - g' u) :
    π ^ (N + n) ∣
      storedRow k w ν fits A₀ A v g - storedRow k w ν fits A₀ A v g' := by
  simpa [multMin_eq_of_dvd _ hπ hk n hs hv] using
    pow_dvd_storedRow_sub k w ν fits A₀ A hπ hk v N g g' hg

end Row

end

end CHK

#print axioms CHK.multMin_attained
#print axioms CHK.pow_dvd_all_iff
#print axioms CHK.multMin_eq_of_dvd
#print axioms CHK.pow_dvd_entry
#print axioms CHK.pow_dvd_storedRow_sub
#print axioms CHK.storedRow_full_digits
