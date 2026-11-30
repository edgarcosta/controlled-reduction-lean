import PoleReduction.Projective.JacobianSyzygyDivergence
import PoleReduction.DifferentialForms.EulerWeights

/-! # Euler normalization after the highest primitive pole cancels

If a homogeneous coefficient vector has gradient pairing f*b, subtracting
the explicitly scaled Euler vector b*(X_0,...,X_(N-1))/D makes it a genuine
gradient syzygy. Its divergence changes by precisely the pole index times b.
All divisibility and invertibility requirements remain explicit.
-/

noncomputable section
open scoped BigOperators
open MvPolynomial

namespace Projective.DifferentialForms

variable (R : Type*) [CommRing R] {n d : ℕ}

/-- The divergence of b times the Euler vector field in N coordinates. -/
theorem numeratorDivergence_euler_multiple (b : MvPolynomial (Fin (n + 2)) R) (q : ℤ)
    (hb : b.IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ) q) :
    numeratorDivergence R (fun i => X i * b) = (q + (n + 2 : ℕ)) • b := by
  simp only [numeratorDivergence, pderiv_mul, pderiv_X_self, one_mul,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    weighted_euler_identity R b q hb]
  rw [← natCast_zsmul b (n + 2), ← add_zsmul]
  congr 1
  exact add_comm _ _

/-- Euler subtraction turns the specified divisibility by f into an actual
gradient syzygy, with a precise divergence formula. -/
theorem homogeneous_primitive_euler_normalization
    (f : MvPolynomial (Fin (n + 2)) R) (hf : f.IsHomogeneous d)
    (s : ℕ) (a : Fin (n + 2) → MvPolynomial (Fin (n + 2)) R)
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((s : ℤ) * (d : ℤ) - (n + 1 : ℕ)))
    (b : MvPolynomial (Fin (n + 2)) R)
    (hb : b.IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((s : ℤ) * (d : ℤ) - (n + 2 : ℕ)))
    (hab : ∑ i, a i * pderiv i f = f * b)
    (u : R) (hu : u * (d : R) = 1) :
    ∃ h : Fin (n + 2) → MvPolynomial (Fin (n + 2)) R,
      (∀ i, (h i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
        ((s : ℤ) * (d : ℤ) - (n + 1 : ℕ))) ∧
      (∑ i, h i * pderiv i f = 0) ∧
      numeratorDivergence R h = numeratorDivergence R a - s • b := by
  classical
  let h : Fin (n + 2) → MvPolynomial (Fin (n + 2)) R := fun i => a i - u • (X i * b)
  have he : ∑ i, (X i * b) * pderiv i f = d • (f * b) := by
    calc
      _ = (∑ i, X i * pderiv i f) * b := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by rw [hf.sum_X_mul_pderiv, nsmul_eq_mul, nsmul_eq_mul]; ring
  refine ⟨h, fun i => ?_, ?_, ?_⟩
  · apply (ha i).sub
    apply (weightedHomogeneousSubmodule R (1 : Fin (n + 2) → ℤ) _).smul_mem
    change (X i * b).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ) _
    have hX := (Koszul.homogeneous_int_of_nat (isHomogeneous_X R i)).mul hb
    convert hX using 1
    push_cast
    ring
  · simp only [h, sub_mul, smul_mul_assoc, Finset.sum_sub_distrib, ← Finset.smul_sum]
    rw [hab, he, ← Nat.cast_smul_eq_nsmul R, smul_smul, hu, one_smul, sub_self]
  · have hdiv := numeratorDivergence_euler_multiple R b
      ((s : ℤ) * (d : ℤ) - (n + 2 : ℕ)) hb
    rw [sub_add_cancel] at hdiv
    change (∑ i, pderiv i (a i - u • (X i * b))) = _
    simp only [map_sub, Derivation.map_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
    change numeratorDivergence R a - u • numeratorDivergence R (fun i => X i * b) = _
    rw [hdiv, ← Int.cast_smul_eq_zsmul R, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, smul_smul, ← Nat.cast_smul_eq_nsmul R]
    have hs : u * ((s : R) * (d : R)) = (s : R) := by
      calc
        _ = (s : R) * (u * (d : R)) := by ring
        _ = _ := by rw [hu, mul_one]
    rw [hs]


end Projective.DifferentialForms
