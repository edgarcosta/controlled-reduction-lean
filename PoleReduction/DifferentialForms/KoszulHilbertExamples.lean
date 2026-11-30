import PoleReduction.DifferentialForms.KoszulQuotientDimension
import Mathlib.Data.ZMod.Basic

/-! # Fermat polynomials and their Jacobian ideals -/

noncomputable section
open MvPolynomial
open scoped BigOperators

namespace Projective.Koszul.Examples

def fermatPolynomial (R : Type*) [CommRing R] (n D : ℕ) : MvPolynomial (Fin n) R :=
  ∑ i : Fin n, X i ^ D

theorem fermatPolynomial_homogeneous (R : Type*) [CommRing R] (n D : ℕ) :
    (fermatPolynomial R n D).IsHomogeneous D :=
  IsHomogeneous.sum _ _ D (fun i _ => isHomogeneous_X_pow i D)

theorem pderiv_fermatPolynomial (R : Type*) [CommRing R] (n D : ℕ) (i : Fin n) :
    pderiv i (fermatPolynomial R n D) = C (D : R) * X i ^ (D - 1) := by
  classical
  rw [fermatPolynomial, map_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

theorem fermat_coordinate_powers (K : Type*) [Field K] (n D : ℕ) (hD : (D : K) ≠ 0)
    (i : Fin n) :
    ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range fun j => pderiv j (fermatPolynomial K n D)) := by
  refine ⟨D - 1, ?_⟩
  have hi : pderiv i (fermatPolynomial K n D) ∈
      Ideal.span (Set.range fun j => pderiv j (fermatPolynomial K n D)) :=
    Ideal.subset_span (Set.mem_range_self i)
  have h := Ideal.mul_mem_left _ (C ((D : K)⁻¹)) hi
  rw [pderiv_fermatPolynomial, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hD, map_one, one_mul] at h
  exact h

end Projective.Koszul.Examples
