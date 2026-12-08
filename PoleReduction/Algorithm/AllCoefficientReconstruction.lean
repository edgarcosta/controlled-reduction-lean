import PoleReduction.Arithmetic.IntegerReconstruction
import Mathlib.Algebra.Polynomial.Degree.Support

/-!
# Integer recovery from coefficient residues

Center each decoded residue modulo its prescribed prime power.
If twice the coefficient bound is smaller than the modulus, the centered value
equals the integer coefficient. Recovering every degree through a degree bound
therefore determines the entire polynomial, including constant polynomials.
-/

namespace Projective.VerifiedAlgorithm

open scoped BigOperators
open Projective.FrobeniusPrecision

/-- Recover the coefficients in the supplied finite set of degrees. -/
noncomputable def reconstructCoefficients (I : Finset Nat) (p : Nat) (nu : Nat → Nat)
    (residue : Nat → Int) : Polynomial Int :=
  ∑ i ∈ I, Polynomial.C (centeredRepresentative (p ^ nu i) (residue i)) * Polynomial.X ^ i

theorem reconstructCoefficients_coeff (I : Finset Nat) (p : Nat) (nu : Nat → Nat)
    (residue : Nat → Int) (i : Nat) :
    (reconstructCoefficients I p nu residue).coeff i =
      if i ∈ I then centeredRepresentative (p ^ nu i) (residue i) else 0 := by
  classical
  simp [reconstructCoefficients]

/-- A coefficient in the supplied degree set is recovered from its bound and congruence. -/
theorem reconstructCoefficients_coeff_eq (I : Finset Nat) (p : Nat) (hp : 0 < p)
    (nu : Nat → Nat) (residue : Nat → Int) (Q : Polynomial Int) (i : Nat) (hi : i ∈ I)
    (bound : Int) (hbound : |Q.coeff i| ≤ bound)
    (hsize : 2 * bound < (p : Int) ^ nu i)
    (hcong : (p : Int) ^ nu i ∣ residue i - Q.coeff i) :
    (reconstructCoefficients I p nu residue).coeff i = Q.coeff i := by
  rw [reconstructCoefficients_coeff, ite_eq_left hi]
  exact centeredRepresentative_eq_of_congr_of_abs_le _ (pow_pos hp _) _ _ _
    ((abs_nonneg _).trans hbound) hbound (by simpa using hsize) (by simpa using hcong)

/-- Recover all coefficients from degree zero through `k`. -/
noncomputable def reconstructAllCoefficients (k p : Nat) (nu : Nat → Nat) (residue : Nat → Int) :
    Polynomial Int :=
  reconstructCoefficients (Finset.range (k + 1)) p nu residue

theorem reconstructAllCoefficients_eq (Q : Polynomial Int) (k p : Nat) (hp : 0 < p)
    (nu : Nat → Nat) (residue bound : Nat → Int) (hdegree : Q.natDegree ≤ k)
    (hbound : ∀ i, i ≤ k → |Q.coeff i| ≤ bound i)
    (hsize : ∀ i, i ≤ k → 2 * bound i < (p : Int) ^ nu i)
    (hcong : ∀ i, i ≤ k → (p : Int) ^ nu i ∣ residue i - Q.coeff i) :
    reconstructAllCoefficients k p nu residue = Q := by
  apply Polynomial.ext
  intro i
  by_cases hi : i ≤ k
  · exact reconstructCoefficients_coeff_eq _ p hp nu residue Q i
      (Finset.mem_range.mpr (by omega)) (bound i) (hbound i hi) (hsize i hi) (hcong i hi)
  · rw [reconstructAllCoefficients, reconstructCoefficients_coeff,
      ite_eq_right (by simpa only [Finset.mem_range, Nat.lt_add_one_iff] using hi)]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

@[simp] theorem reconstructAllCoefficients_zero (p : Nat) (nu : Nat → Nat)
    (residue : Nat → Int) :
    reconstructAllCoefficients 0 p nu residue =
      Polynomial.C (centeredRepresentative (p ^ nu 0) (residue 0)) := by
  simp [reconstructAllCoefficients, reconstructCoefficients]

end Projective.VerifiedAlgorithm
