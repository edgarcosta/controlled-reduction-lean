import Mathlib.Algebra.Module.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! One numerator row of a toric controlled reduction, in Laurent coefficients. -/

namespace CHKToricRow

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- Euler differentiation with an integral monomial shift, on finite coefficient arrays. -/
noncomputable def weighted (i : ι) (shift : ι → ℤ) (g : (ι → ℤ) →₀ R) :
    (ι → ℤ) →₀ R :=
  Finsupp.onFinset g.support (fun u ↦ ((u i + shift i : ℤ) : R) * g u) (by
    intro u hu
    exact Finsupp.mem_support_iff.mpr (fun h ↦ hu (by simp [h])))

/-- The controlled numerator before its single scalar division. -/
theorem row_coeff (k : R) (shift : ι → ℤ) (g₀ : (ι → ℤ) →₀ R)
    (g : ι → (ι → ℤ) →₀ R) (u : ι → ℤ) :
    (k • g₀ + ∑ i, weighted i shift (g i)) u =
      k * g₀ u + ∑ i, ((u i + shift i : ℤ) : R) * g i u := by
  classical
  simp [weighted, smul_eq_mul]

/-- Any divisor of the pole index and all shifted exponents divides the numerator row. -/
theorem dvd_row (k c : R) (shift : ι → ℤ) (g₀ : (ι → ℤ) →₀ R)
    (g : ι → (ι → ℤ) →₀ R) (u : ι → ℤ) (hk : c ∣ k)
    (hu : ∀ i, c ∣ ((u i + shift i : ℤ) : R)) :
    c ∣ (k • g₀ + ∑ i, weighted i shift (g i)) u := by
  rw [row_coeff]
  exact dvd_add (dvd_mul_of_dvd_left hk _) (Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_left (hu i) _)

end CHKToricRow

#print axioms CHKToricRow.row_coeff
#print axioms CHKToricRow.dvd_row
