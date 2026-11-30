import PoleReduction.Toric.MultiplierBound
import PoleReduction.Toric.RowIdeal

/-! # Precision of a stored numerator

The perturbations of a stored input range over the entire scalar multiple of its
coefficient module. Evaluating the linear row on those perturbations realizes its
error ideal, independently of the unperturbed input.
-/

namespace CHK

variable {σ R K : Type*}
  [CommRing R] [Field K] [Algebra R K]

/-- Possible coefficient errors after applying the integral row and dividing by `k`. -/
def storedErrors (π : R) (L : (σ → R) →ₗ[R] R) (k : R) (N : ℕ) : Set K :=
  Set.range fun x : σ → R ↦ algebraMap R K (L (π ^ N • x)) / algebraMap R K k

/-- Every starting array has exactly the error set computed from the zero array. -/
theorem perturbation_range (π : R) (L : (σ → R) →ₗ[R] R) (k : R) (N : ℕ) (g : σ → R) :
    (Set.range fun x : σ → R ↦ algebraMap R K (L (g + π ^ N • x)) / algebraMap R K k -
      algebraMap R K (L g) / algebraMap R K k) = storedErrors π L k N := by
  simp [storedErrors, add_div]

theorem storedErrors_eq_rowError [Fintype σ] [DecidableEq σ]
    (π : R) (L : (σ → R) →ₗ[R] R) (k : R) (N : ℕ) :
    storedErrors (K := K) π L k N = rowError π (entry L) k N := by
  unfold storedErrors rowError
  congr 1
  funext x
  rw [map_smul, smul_eq_mul, row_as_sum L x]
  rfl

theorem storedErrors_zero [Finite σ] [DecidableEq σ] (π : R) (L : (σ → R) →ₗ[R] R) (k : R) (N : ℕ)
    (hz : ∀ t, entry L t = 0) :
    storedErrors (K := K) π L k N = {0} := by
  let _ := Fintype.ofFinite σ
  rw [storedErrors_eq_rowError, show entry L = 0 from funext hz, rowError_zero]

section DVR

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

/-- The nonzero entries determine an attained finite minimum and the exact error set. -/
theorem storedErrors_exact [Finite σ] [DecidableEq σ] (π : R) (hπ : Irreducible π)
    (L : (σ → R) →ₗ[R] R)
    (k : R) (N s : ℕ) (hk : IsDiscreteValuationRing.addVal R k = s)
    (hm : ∃ t, entry L t ≠ 0) :
    ∃ b : ℕ, (∀ t, (b : ℕ∞) ≤ IsDiscreteValuationRing.addVal R (entry L t)) ∧
      (∃ t, IsDiscreteValuationRing.addVal R (entry L t) = b) ∧
      storedErrors (K := K) π L k N = fractionalPower π ((N : ℤ) + b - s) := by
  let _ := Fintype.ofFinite σ
  obtain ⟨b, hmin, hatt⟩ := exists_rowOrder (entry L) hm
  refine ⟨b, hmin, hatt, ?_⟩
  rw [storedErrors_eq_rowError]
  exact rowError_eq_fractionalPower π hπ _ k N b s hmin hatt hk

variable {ι : Type*} [Fintype ι] {S T : Finset (ι → ℤ)}
  (π : R) (hπ : Irreducible π) (k : R) (w ν : ι → ℤ) (fits : ∀ v ∈ S, v + ν ∈ T)
  (A₀ : (T → R) →ₗ[R] (S → R)) (A : ι → (T → R) →ₗ[R] (S → R))
  (v : S) (s : ℕ) (hk : k ≠ 0) (hs : IsDiscreteValuationRing.addVal R k = s)

include hπ hk hs

/-- The precision guaranteed by the pole index and the shifted row exponent. -/
theorem controlled_precision (N : ℕ) :
    storedErrors (K := K) π (storedRow k w ν fits A₀ A v) k N ⊆
      fractionalPower π ((N : ℤ) + multMin k (shifts w v) - s) := by
  rw [storedErrors_eq_rowError]
  exact rowError_subset_fractionalPower π hπ _ k N _ s
    (pow_dvd_entry k w ν fits A₀ A hπ hk v) hs

/-- For a nonzero CHK row, its attained order dominates the multiplier bound;
the same order gives the entire error ideal for every input precision. -/
theorem controlled_exact
    (hm : ∃ u, entry (storedRow k w ν fits A₀ A v) u ≠ 0) :
    ∃ b : ℕ, multMin k (shifts w v) ≤ b ∧
      (∀ u, (b : ℕ∞) ≤ IsDiscreteValuationRing.addVal R (entry (storedRow k w ν fits A₀ A v) u)) ∧
      (∃ u, IsDiscreteValuationRing.addVal R (entry (storedRow k w ν fits A₀ A v) u) = b) ∧
      ∀ N : ℕ, storedErrors (K := K) π (storedRow k w ν fits A₀ A v) k N =
        fractionalPower π ((N : ℤ) + b - s) := by
  obtain ⟨b, hmin, hatt, herrors⟩ := exists_exact_rowOrder (K := K) π hπ _ hm k s hs
  refine ⟨b, rowOrder_ge_of_dvd π hπ _ b _ hatt
    (pow_dvd_entry k w ν fits A₀ A hπ hk v), hmin, hatt, ?_⟩
  intro N
  rw [storedErrors_eq_rowError, herrors]

end DVR

end CHK
