import PoleReduction.DifferentialForms.KoszulQuotientDimension
import Mathlib.Data.ZMod.Basic

/-! # Fermat examples for the checked Jacobian Hilbert function -/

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

theorem fermat_hilbert_coeff (K : Type*) [Field K] (n D : ℕ) (hD : (D : K) ≠ 0) (q : ℕ) :
    (hilbertFunction (Ideal.span (Set.range fun j => pderiv j (fermatPolynomial K n D)))
      (q : ℤ) : ℤ) = (hilbertPolynomial n (D - 1)).coeff q :=
  jacobian_hilbertFunction_eq_coeff _ (fermatPolynomial_homogeneous K n D)
    (fermat_coordinate_powers K n D hD) q

theorem hilbertPolynomial_three_two :
    hilbertPolynomial 3 2 = (1 : Polynomial ℤ) + 3 * Polynomial.X +
      3 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  simp [hilbertPolynomial, Fin.sum_univ_succ]
  ring

theorem hilbertPolynomial_three_three :
    hilbertPolynomial 3 3 = (1 : Polynomial ℤ) + 3 * Polynomial.X +
      6 * Polynomial.X ^ 2 + 7 * Polynomial.X ^ 3 +
      6 * Polynomial.X ^ 4 + 3 * Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
  simp [hilbertPolynomial, Fin.sum_univ_succ]
  ring

/-- The plane Fermat cubic has Jacobian Hilbert coefficients 1,3,3,1 over Q. -/
theorem fermat_cubic_hilbert (q : ℕ) :
    (hilbertFunction (Ideal.span (Set.range fun j => pderiv j (fermatPolynomial ℚ 3 3)))
      (q : ℤ) : ℤ) =
      ((1 : Polynomial ℤ) + 3 * Polynomial.X +
        3 * Polynomial.X ^ 2 + Polynomial.X ^ 3).coeff q := by
  rw [fermat_hilbert_coeff ℚ 3 3 (by norm_num), show 3 - 1 = 2 by decide,
    hilbertPolynomial_three_two]

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- In characteristic 3, the plane Fermat quartic has integer Hilbert coefficients
1,3,6,7,6,3,1. The coefficient 7 is a dimension, not a field element. -/
theorem fermat_quartic_char_three_hilbert (q : ℕ) :
    (hilbertFunction (Ideal.span (Set.range fun j => pderiv j
      (fermatPolynomial (ZMod 3) 3 4))) (q : ℤ) : ℤ) =
      ((1 : Polynomial ℤ) + 3 * Polynomial.X + 6 * Polynomial.X ^ 2 +
        7 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 4 + 3 * Polynomial.X ^ 5 +
        Polynomial.X ^ 6).coeff q := by
  rw [fermat_hilbert_coeff (ZMod 3) 3 4 (by decide), show 4 - 1 = 3 by decide,
    hilbertPolynomial_three_three]

theorem fermat_cubic_sum_graded_dimensions :
    ∑ q ∈ Finset.range 4, hilbertFunction
      (Ideal.span (Set.range fun j => pderiv j (fermatPolynomial ℚ 3 3))) (q : ℤ) = 8 := by
  simpa using sum_jacobian_hilbertFunction (fermatPolynomial ℚ 3 3)
    (fermatPolynomial_homogeneous ℚ 3 3) (fermat_coordinate_powers ℚ 3 3 (by norm_num))

theorem fermat_quartic_char_three_sum_graded_dimensions :
    ∑ q ∈ Finset.range 7, hilbertFunction
      (Ideal.span (Set.range fun j => pderiv j (fermatPolynomial (ZMod 3) 3 4))) (q : ℤ) = 27 := by
  simpa using sum_jacobian_hilbertFunction (fermatPolynomial (ZMod 3) 3 4)
    (fermatPolynomial_homogeneous (ZMod 3) 3 4)
    (fermat_coordinate_powers (ZMod 3) 3 4 (by decide))

theorem fermat_cubic_quotient_dimension :
    Module.finrank ℚ (MvPolynomial (Fin 3) ℚ ⧸
      Ideal.span (Set.range fun j => pderiv j (fermatPolynomial ℚ 3 3))) = 8 := by
  simpa using finrank_jacobian_quotient (fermatPolynomial ℚ 3 3)
    (fermatPolynomial_homogeneous ℚ 3 3) (fermat_coordinate_powers ℚ 3 3 (by norm_num))

theorem fermat_quartic_char_three_quotient_dimension :
    Module.finrank (ZMod 3) (MvPolynomial (Fin 3) (ZMod 3) ⧸
      Ideal.span (Set.range fun j => pderiv j (fermatPolynomial (ZMod 3) 3 4))) = 27 := by
  simpa using finrank_jacobian_quotient (fermatPolynomial (ZMod 3) 3 4)
    (fermatPolynomial_homogeneous (ZMod 3) 3 4)
    (fermat_coordinate_powers (ZMod 3) 3 4 (by decide))

end Projective.Koszul.Examples
