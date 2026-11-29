import PoleReduction.Projective.KoszulSyzygyCoefficients
import PoleReduction.DifferentialForms.PolynomialPoleReduction

/-! # Divergence of actual homogeneous Jacobian syzygies

A gradient syzygy is written as a skew matrix times the gradient. Differentiating
the skew matrix gives another coefficient vector whose divergence is zero and
whose gradient pairing is the original divergence. This is the algebraic step
that lowers the pole order of a projective primitive after its top pole cancels.
-/

noncomputable section
open scoped BigOperators
open MvPolynomial

namespace Projective.Koszul

variable {R : Type*} [CommRing R]

/-- Partial derivatives commute over every commutative coefficient ring. -/
theorem pderiv_pderiv_commute {σ : Type*} (i j : σ) (f : MvPolynomial σ R) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  by_cases h : i = j
  · subst j
    rfl
  ext m
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_of_ne h,
    Finsupp.single_eq_of_ne (Ne.symm h), add_zero]
  rw [show m + Finsupp.single i 1 + Finsupp.single j 1 =
      m + Finsupp.single j 1 + Finsupp.single i 1 by abel]
  ring

/-- An alternating double sum vanishes without any invertibility of two. -/
theorem alternating_double_sum_eq_zero {ι A : Type*} [Fintype ι] [AddCommGroup A]
    (B : ι → ι → A) (hdiag : ∀ i, B i i = 0)
    (hskew : ∀ i j, B i j = -B j i) : ∑ i, ∑ j, B i j = 0 := by
  classical
  have hsum : ∑ ij : ι × ι, B ij.1 ij.2 = 0 := by
    apply Finset.sum_ninvolution Prod.swap
    · intro ij
      rw [hskew ij.1 ij.2]
      exact neg_add_cancel _
    · intro ij hne heq
      have h : ij.1 = ij.2 := congrArg Prod.snd heq
      exact hne (h ▸ hdiag ij.2)
    · intro ij
      exact Finset.mem_univ _
    · intro ij
      rfl
  simpa only [Fintype.sum_prod_type] using hsum


/-- Column divergence of the explicit skew matrix. -/
def skewDivergence {n : ℕ} (B : Fin n → Fin n → MvPolynomial (Fin n) R)
    (j : Fin n) : MvPolynomial (Fin n) R := ∑ i, pderiv i (B i j)

/-- The column divergence of a skew matrix is itself divergence-free. -/
theorem skewDivergence_divergence {n : ℕ}
    (B : Fin n → Fin n → MvPolynomial (Fin n) R)
    (hdiag : ∀ i, B i i = 0) (hskew : ∀ i j, B i j = -B j i) :
    ∑ j, pderiv j (skewDivergence B j) = 0 := by
  simp only [skewDivergence, map_sum]
  apply alternating_double_sum_eq_zero
  · intro i
    rw [hdiag, map_zero, map_zero]
  · intro i j
    rw [hskew j i, map_neg, map_neg, pderiv_pderiv_commute]

/-- In the divergence of a gradient syzygy the Hessian terms cancel exactly. -/
theorem divergence_skew_gradient {n : ℕ} (f : MvPolynomial (Fin n) R)
    (B : Fin n → Fin n → MvPolynomial (Fin n) R)
    (hdiag : ∀ i, B i i = 0) (hskew : ∀ i j, B i j = -B j i) :
    ∑ i, pderiv i (∑ j, B i j * pderiv j f) =
      ∑ j, skewDivergence B j * pderiv j f := by
  simp only [map_sum, pderiv_mul, Finset.sum_add_distrib]
  have hH : ∑ i, ∑ j, B i j * pderiv i (pderiv j f) = 0 := by
    apply alternating_double_sum_eq_zero
    · intro i
      rw [hdiag, zero_mul]
    · intro i j
      rw [hskew i j, neg_mul, pderiv_pderiv_commute]
  rw [hH, add_zero, Finset.sum_comm]
  simp only [skewDivergence, Finset.sum_mul]

/-- Homogeneous Jacobian syzygies have divergence in the Jacobian ideal, with
explicit homogeneous divergence-free coefficients one degree lower. -/
theorem homogeneous_jacobian_syzygy_divergence {n D : ℕ}
    (f : MvPolynomial (Fin n) R) (hf : f.IsHomogeneous D)
    (hpowers : ∀ i, ∃ e : ℕ,
      X i ^ e ∈ Ideal.span (Set.range fun j => pderiv j f))
    (a : Fin n → MvPolynomial (Fin n) R) (q : ℤ)
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin n → ℤ) q)
    (hcycle : ∑ i, a i * pderiv i f = 0) :
    ∃ c : Fin n → MvPolynomial (Fin n) R,
      (∀ i, (c i).IsWeightedHomogeneous (1 : Fin n → ℤ)
        (q - ((D - 1 : ℕ) : ℤ) - 1)) ∧
      (∑ i, c i * pderiv i f = ∑ i, pderiv i (a i)) ∧
      ∑ i, pderiv i (c i) = 0 := by
  classical
  obtain ⟨B, hdiag, hskew, hhom, hB⟩ := exists_homogeneous_skew_of_coordinate_powers
    (fun i => pderiv i f) hpowers ((D - 1 : ℕ) : ℤ) q
    (fun i => homogeneous_int_of_nat hf.pderiv) a ha hcycle
  refine ⟨skewDivergence B, fun i => ?_, ?_, skewDivergence_divergence B hdiag hskew⟩
  · exact Submodule.sum_mem (coefficientSpace R (Fin n) _) (fun j _ =>
      DifferentialForms.pderiv_weighted_homogeneous R (hhom j i) j)
  · simpa only [hB] using (divergence_skew_gradient f B hdiag hskew).symm

end Projective.Koszul
