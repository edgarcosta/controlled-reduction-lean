import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-! Exact images of finite integral rows after division by a scalar. -/

namespace CHK

open scoped BigOperators

variable {ι R K : Type*}

section Ring
variable [Fintype ι] [CommRing R]

/-- Evaluation of a finite coefficient row. -/
def rowValue (m x : ι → R) : R := ∑ i, m i * x i

/-- A common divisor bounds every row evaluation. -/
theorem dvd_rowValue (m : ι → R) (a : R) (ha : ∀ i, a ∣ m i) (x : ι → R) :
    a ∣ rowValue m x :=
  Finset.dvd_sum (fun i _ ↦ dvd_mul_of_dvd_left (ha i) _)

/-- If a common row divisor is attained up to a unit, it generates the exact image. -/
theorem range_rowValue (m : ι → R) (a : R) (ha : ∀ i, a ∣ m i)
    (hatt : ∃ i, ∃ u : Rˣ, m i = ↑u * a) :
    Set.range (rowValue m) = Set.range (fun r : R ↦ a * r) := by
  classical
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨r, hr⟩ := dvd_rowValue m a ha x
    exact ⟨r, hr.symm⟩
  · rintro ⟨r, rfl⟩
    obtain ⟨i, u, hu⟩ := hatt
    refine ⟨Pi.single i (↑u⁻¹ * r), ?_⟩
    simp only [rowValue]
    rw [Finset.sum_eq_single i]
    · simp [hu, mul_assoc, mul_left_comm]
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp

end Ring

section Field
variable [Fintype ι] [CommRing R] [Field K] [Algebra R K]

/-- The scalar image of the integral coefficient ring, allowing negative exponents. -/
def fractionalPower (π : R) (h : ℤ) : Set K :=
  Set.range (fun r : R ↦ (algebraMap R K π) ^ h * algebraMap R K r)

/-- All divided row errors caused by integral inputs scaled by `π ^ N`. -/
def rowError (π : R) (m : ι → R) (k : R) (N : ℕ) : Set K :=
  Set.range (fun x : ι → R ↦ algebraMap R K (π ^ N * rowValue m x) / algebraMap R K k)

/-- Every actual input error is in the set of possible row errors. -/
theorem explicit_rowError_mem (π : R) (m : ι → R) (k : R) (N : ℕ) (x : ι → R) :
    algebraMap R K (π ^ N * rowValue m x) / algebraMap R K k ∈
      rowError (K := K) π m k N :=
  ⟨x, rfl⟩

/-- A zero row has exactly zero error, independently of the scalar denominator. -/
theorem rowError_zero (π : R) (k : R) (N : ℕ) :
    rowError (K := K) π (0 : ι → R) k N = {0} := by
  ext y
  simp [rowError, rowValue]

/-- Normalize a divided scalar using the unit part of its denominator. -/
theorem divided_power_eq (π k : R) (N a s : ℕ) (u : Rˣ)
    (hπ : algebraMap R K π ≠ 0) (hk : k = ↑u * π ^ s) (r : R) :
    algebraMap R K (π ^ N * (π ^ a * r)) / algebraMap R K k =
      (algebraMap R K π) ^ ((N : ℤ) + a - s) * algebraMap R K (↑u⁻¹ * r) := by
  rw [hk, zpow_sub₀ hπ, zpow_add₀ hπ]
  simp only [map_mul, map_pow, zpow_natCast, div_eq_mul_inv, mul_inv_rev]
  have hu : algebraMap R K (↑u : R) * algebraMap R K (↑u⁻¹ : R) = 1 := by
    rw [← map_mul]
    simp
  have hui : algebraMap R K (↑u⁻¹ : R) = (algebraMap R K (↑u : R))⁻¹ := by
    exact eq_inv_of_mul_eq_one_right hu
  rw [hui]
  ring

/-- Common entrywise divisibility gives a guaranteed output precision. -/
theorem rowError_subset_fractionalPower_of_factorization
    (π : R) (m : ι → R) (k : R) (N a s : ℕ) (u : Rˣ)
    (hπ : algebraMap R K π ≠ 0) (hk : k = ↑u * π ^ s)
    (ha : ∀ i, π ^ a ∣ m i) :
    rowError (K := K) π m k N ⊆ fractionalPower π ((N : ℤ) + a - s) := by
  rintro y ⟨x, rfl⟩
  obtain ⟨r, hr⟩ := dvd_rowValue m (π ^ a) ha x
  dsimp only at *
  rw [hr, divided_power_eq π k N a s u hπ hk]
  exact ⟨↑u⁻¹ * r, rfl⟩

/-- An attained common divisor gives the exact divided row image. -/
theorem rowError_eq_fractionalPower_of_factorization
    (π : R) (m : ι → R) (k : R) (N b s : ℕ) (u : Rˣ)
    (hπ : algebraMap R K π ≠ 0) (hk : k = ↑u * π ^ s)
    (hb : ∀ i, π ^ b ∣ m i) (hatt : ∃ i, ∃ v : Rˣ, m i = ↑v * π ^ b) :
    rowError (K := K) π m k N = fractionalPower π ((N : ℤ) + b - s) := by
  apply Set.Subset.antisymm
  · exact rowError_subset_fractionalPower_of_factorization π m k N b s u hπ hk hb
  · rintro y ⟨r, rfl⟩
    have hex : π ^ b * (↑u * r) ∈ Set.range (rowValue m) := by
      rw [range_rowValue m (π ^ b) hb hatt]
      exact ⟨↑u * r, rfl⟩
    obtain ⟨x, hx⟩ := hex
    refine ⟨x, ?_⟩
    dsimp only
    rw [hx, divided_power_eq π k N b s u hπ hk]
    simp

end Field

section DVR
variable [Fintype ι] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

omit [Fintype ι] in
/-- A nonzero finite row has a finite least additive valuation, attained on a basis entry. -/
theorem exists_rowOrder [Finite ι] (m : ι → R) (hm : ∃ i, m i ≠ 0) :
    ∃ b : ℕ, (∀ i, (b : ℕ∞) ≤ IsDiscreteValuationRing.addVal R (m i)) ∧
      ∃ i, IsDiscreteValuationRing.addVal R (m i) = b := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let S := Finset.univ.image (fun i ↦ IsDiscreteValuationRing.addVal R (m i))
  obtain ⟨j, hj⟩ := hm
  have hjS : IsDiscreteValuationRing.addVal R (m j) ∈ S := Finset.mem_image.mpr ⟨j, by simp, rfl⟩
  have hS : S.Nonempty := ⟨_, hjS⟩
  have hmin := Finset.min'_mem S hS
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmin
  have hfinite : S.min' hS ≠ ⊤ := by
    intro h
    have hle := Finset.min'_le S _ hjS
    rw [h, top_le_iff, IsDiscreteValuationRing.addVal_eq_top_iff] at hle
    exact hj hle
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp hfinite
  refine ⟨b, ?_, i, hi.trans hb.symm⟩
  intro t
  rw [hb]
  exact Finset.min'_le S _ (Finset.mem_image.mpr ⟨t, by simp, rfl⟩)

omit [Fintype ι] in
/-- Minimum valuation gives both divisibility and an attaining unit multiple. -/
theorem rowOrder_factorization (π : R) (hπ : Irreducible π) (m : ι → R) (b : ℕ)
    (hmin : ∀ i, (b : ℕ∞) ≤ IsDiscreteValuationRing.addVal R (m i))
    (hatt : ∃ i, IsDiscreteValuationRing.addVal R (m i) = b) :
    (∀ i, π ^ b ∣ m i) ∧ ∃ i, ∃ u : Rˣ, m i = ↑u * π ^ b := by
  constructor
  · intro i
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, hπ.addVal_pow]
    exact hmin i
  · obtain ⟨i, hi⟩ := hatt
    have hn : m i ≠ 0 := by
      intro hz
      simp [hz] at hi
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn hπ
    have he : n = b := by
      rw [hu, IsDiscreteValuationRing.addVal_def' u hπ] at hi
      exact ENat.natCast_inj.mp hi
    exact ⟨i, u, he ▸ hu⟩

omit [Fintype ι] in
/-- A nonzero denominator has a finite additive valuation. -/
theorem exists_denominatorOrder (k : R) (hk : k ≠ 0) :
    ∃ s : ℕ, IsDiscreteValuationRing.addVal R k = s := by
  obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp
    (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp hk)
  exact ⟨s, hs.symm⟩

/-- A nonzero scalar of prescribed valuation has the expected unit-times-power form. -/
theorem factorization_of_addVal (π : R) (hπ : Irreducible π) (k : R) (s : ℕ)
    (hk : IsDiscreteValuationRing.addVal R k = s) :
    ∃ u : Rˣ, k = ↑u * π ^ s := by
  have hn : k ≠ 0 := by
    intro hz
    simp [hz] at hk
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn hπ
  have he : n = s := by
    rw [hu, IsDiscreteValuationRing.addVal_def' u hπ] at hk
    exact ENat.natCast_inj.mp hk
  exact ⟨u, he ▸ hu⟩

omit [Fintype ι] in
/-- Any common power divisor is bounded above by the attained minimum row order. -/
theorem rowOrder_ge_of_dvd (π : R) (hπ : Irreducible π) (m : ι → R) (b a : ℕ)
    (hatt : ∃ i, IsDiscreteValuationRing.addVal R (m i) = b)
    (ha : ∀ i, π ^ a ∣ m i) : a ≤ b := by
  obtain ⟨i, hi⟩ := hatt
  have h := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr (ha i)
  rw [hπ.addVal_pow, hi] at h
  exact ENat.natCast_le_natCast.mp h

variable [Field K] [Algebra R K] [IsFractionRing R K]

/-- A common row divisor gives guaranteed precision after division by a scalar. -/
theorem rowError_subset_fractionalPower (π : R) (hπ : Irreducible π) (m : ι → R)
    (k : R) (N a s : ℕ) (ha : ∀ i, π ^ a ∣ m i)
    (hk : IsDiscreteValuationRing.addVal R k = s) :
    rowError (K := K) π m k N ⊆ fractionalPower π ((N : ℤ) + a - s) := by
  obtain ⟨u, hu⟩ := factorization_of_addVal π hπ k s hk
  exact rowError_subset_fractionalPower_of_factorization π m k N a s u
    ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hπ.ne_zero) hu ha

/-- The precise row error image, including negative output precision exponents. -/
theorem rowError_eq_fractionalPower (π : R) (hπ : Irreducible π) (m : ι → R)
    (k : R) (N b s : ℕ)
    (hmin : ∀ i, (b : ℕ∞) ≤ IsDiscreteValuationRing.addVal R (m i))
    (hatt : ∃ i, IsDiscreteValuationRing.addVal R (m i) = b)
    (hk : IsDiscreteValuationRing.addVal R k = s) :
    rowError (K := K) π m k N = fractionalPower π ((N : ℤ) + b - s) := by
  obtain ⟨u, hu⟩ := factorization_of_addVal π hπ k s hk
  obtain ⟨hb, hunit⟩ := rowOrder_factorization π hπ m b hmin hatt
  exact rowError_eq_fractionalPower_of_factorization π m k N b s u
    ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hπ.ne_zero) hu hb hunit

/-- Every nonzero finite row has an exact, attained precision order. -/
theorem exists_exact_rowOrder (π : R) (hπ : Irreducible π) (m : ι → R)
    (hm : ∃ i, m i ≠ 0) (k : R) (s : ℕ)
    (hk : IsDiscreteValuationRing.addVal R k = s) :
    ∃ b : ℕ, (∀ i, (b : ℕ∞) ≤ IsDiscreteValuationRing.addVal R (m i)) ∧
      (∃ i, IsDiscreteValuationRing.addVal R (m i) = b) ∧
      ∀ N : ℕ, rowError (K := K) π m k N = fractionalPower π ((N : ℤ) + b - s) := by
  obtain ⟨b, hmin, hatt⟩ := exists_rowOrder m hm
  exact ⟨b, hmin, hatt, fun N ↦ rowError_eq_fractionalPower π hπ m k N b s hmin hatt hk⟩

/-- An individual scaled input error satisfies every guaranteed common-divisor bound. -/
theorem explicit_rowError_mem_fractionalPower (π : R) (hπ : Irreducible π)
    (m : ι → R) (k : R) (N a s : ℕ) (ha : ∀ i, π ^ a ∣ m i)
    (hk : IsDiscreteValuationRing.addVal R k = s) (x : ι → R) :
    algebraMap R K (π ^ N * rowValue m x) / algebraMap R K k ∈
      fractionalPower π ((N : ℤ) + a - s) :=
  rowError_subset_fractionalPower π hπ m k N a s ha hk (explicit_rowError_mem π m k N x)

/-- The exact image theorem with only nonzero-row and nonzero-denominator hypotheses. -/
theorem exact_rowError (π : R) (hπ : Irreducible π) (m : ι → R)
    (hm : ∃ i, m i ≠ 0) (k : R) (hk : k ≠ 0) :
    ∃ b s : ℕ, (∀ i, (b : ℕ∞) ≤ IsDiscreteValuationRing.addVal R (m i)) ∧
      (∃ i, IsDiscreteValuationRing.addVal R (m i) = b) ∧
      IsDiscreteValuationRing.addVal R k = s ∧
      ∀ N : ℕ, rowError (K := K) π m k N = fractionalPower π ((N : ℤ) + b - s) := by
  obtain ⟨s, hs⟩ := exists_denominatorOrder k hk
  obtain ⟨b, hmin, hatt, heq⟩ := exists_exact_rowOrder (K := K) π hπ m hm k s hs
  exact ⟨b, s, hmin, hatt, hs, heq⟩

end DVR

end CHK
