import PoleReduction.DifferentialForms.ComplementNumeratorBaseChange

/-! # Explicit Jacobian reduction in the actual numerator filtration

A specified homogeneous Jacobian decomposition supplies an actual global
primitive. Its cohomological consequence holds after coefficient extension,
without a high-degree splitting or a smoothness hypothesis.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open CategoryTheory KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

open Hypersurface
universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] Submodule.module
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

/-- The divergence of homogeneous Jacobian coefficients is a numerator one pole lower. -/
def complementNumeratorDivergence (k : ℕ)
    (a : Fin (n + 2) → Coordinates R (n + 1))
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((k : ℤ) * (d : ℤ) - (n + 1 : ℕ))) : complementNumeratorSpace R n d k :=
  ⟨numeratorDivergence R a, by
    have he : (k : ℤ) * (d : ℤ) - (n + 1 : ℕ) - 1 =
        (k : ℤ) * (d : ℤ) - (n + 2 : ℕ) := by push_cast; ring
    change (∑ i, pderiv i (a i)).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ) _
    rw [← he]
    exact Submodule.sum_mem (Koszul.coefficientSpace R (Fin (n + 2)) _) (fun i _ =>
      pderiv_weighted_homogeneous R (ha i) i)⟩

variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d) (hd : 0 < d)

/-- The descended actual global primitive attached to a homogeneous coefficient family. -/
def complementGlobalJacobianPrimitive (k : ℕ)
    (a : Fin (n + 2) → Coordinates R (n + 1))
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((k : ℤ) * (d : ℤ) - (n + 1 : ℕ))) :
    Forms R (ComplementRing R (n + 1) f) n :=
  (complementGlobalFormsEquiv R f hf hd n).symm
    (complementCompatiblePrimitive R f hf a ha k (sub_add_cancel _ _))

set_option maxHeartbeats 800000 in
-- Compare the descended forms through the scalar-compatible equalizer equivalence.
/-- The generic displayed Jacobian primitive has the required derivative globally. -/
theorem complementGlobalJacobianPrimitive_derivative (k : ℕ)
    (b : complementNumeratorSpace R n d (k + 1))
    (a : Fin (n + 2) → Coordinates R (n + 1))
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((k : ℤ) * (d : ℤ) - (n + 1 : ℕ)))
    (hsum : ∑ i, a i * pderiv i f = b.val) :
    complementGlobalDerivative R f hf hd n (complementGlobalJacobianPrimitive R f hf hd k a ha) =
      k • complementGlobalNumeratorLinear R f hf hd (k + 1) b -
        complementGlobalNumeratorLinear R f hf hd k (complementNumeratorDivergence R k a ha) := by
  have hc : complementCompatibleDerivative R f hf n
      (complementCompatiblePrimitive R f hf a ha k (sub_add_cancel _ _)) =
      k • complementCompatibleNumeratorLinear R f hf (k + 1) b -
        complementCompatibleNumeratorLinear R f hf k (complementNumeratorDivergence R k a ha) := by
    apply Subtype.ext
    funext i
    exact complementChartReductionPrimitive_derivative R f b.val hf a hsum k ha i
  let g := (complementGlobalFormsEquiv R f hf hd (n + 1)).symm.toLinearMap
  have h : g (complementCompatibleDerivative R f hf n
        (complementCompatiblePrimitive R f hf a ha k (sub_add_cancel _ _))) =
      k • g (complementCompatibleNumeratorLinear R f hf (k + 1) b) -
        g (complementCompatibleNumeratorLinear R f hf k (complementNumeratorDivergence R k a ha)) := by
    calc
      _ = g (k • complementCompatibleNumeratorLinear R f hf (k + 1) b -
          complementCompatibleNumeratorLinear R f hf k (complementNumeratorDivergence R k a ha)) :=
        congrArg g hc
      _ = g (k • complementCompatibleNumeratorLinear R f hf (k + 1) b) -
          g (complementCompatibleNumeratorLinear R f hf k (complementNumeratorDivergence R k a ha)) :=
        map_sub g _ _
      _ = _ := congrArg (fun z => z -
          g (complementCompatibleNumeratorLinear R f hf k (complementNumeratorDivergence R k a ha)))
        (map_nsmul g k (complementCompatibleNumeratorLinear R f hf (k + 1) b))
  simpa only [g, complementGlobalDerivative, complementGlobalJacobianPrimitive,
    complementGlobalNumeratorLinear, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] using h

attribute [local instance] complementCoefficientAlgebra complementCoefficientTower
attribute [local instance] complementBaseChangeAlgebra complementBaseChangeTower
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

/-- An explicit Jacobian numerator reduces integrally in the actual global de Rham class. -/
theorem complementNumeratorClass_jacobian_reduction (k : ℕ)
    (b : complementNumeratorSpace R n d (k + 1))
    (a : Fin (n + 2) → Coordinates R (n + 1))
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((k : ℤ) * (d : ℤ) - (n + 1 : ℕ)))
    (hsum : ∑ i, a i * pderiv i f = b.val) :
    k • complementNumeratorClass R S f hf hd (k + 1) b =
      complementNumeratorClass R S f hf hd k (complementNumeratorDivergence R k a ha) := by
  have hR : k • complementGlobalTopClass R f hf hd (complementGlobalNumeratorLinear R f hf hd (k + 1) b) =
      complementGlobalTopClass R f hf hd
        (complementGlobalNumeratorLinear R f hf hd k (complementNumeratorDivergence R k a ha)) := by
    rw [← map_nsmul]
    exact (complementGlobalTopClass_eq_iff R f hf hd _ _).mpr
      ⟨complementGlobalJacobianPrimitive R f hf hd k a ha,
        complementGlobalJacobianPrimitive_derivative R f hf hd k b a ha hsum⟩
  simpa only [complementNumeratorClass, LinearMap.comp_apply, map_nsmul] using
    congrArg (complementBaseChangeTopMap R S f hf hd) hR

/-- If the pole factor is a unit over the integral base, the same reduction uses integral scalars. -/
theorem complementNumeratorClass_jacobian_reduction_unit (k : ℕ)
    (b : complementNumeratorSpace R n d (k + 1))
    (a : Fin (n + 2) → Coordinates R (n + 1))
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((k : ℤ) * (d : ℤ) - (n + 1 : ℕ)))
    (hsum : ∑ i, a i * pderiv i f = b.val) (c : R) (hc : c * (k : R) = 1) :
    complementNumeratorClass R S f hf hd (k + 1) b =
      c • complementNumeratorClass R S f hf hd k (complementNumeratorDivergence R k a ha) := by
  have h := congrArg (fun v => c • v)
    (complementNumeratorClass_jacobian_reduction R S f hf hd k b a ha hsum)
  simpa only [← Nat.cast_smul_eq_nsmul R, smul_smul, hc, one_smul] using h

/-- At pole order one every homogeneous Jacobian coefficient has negative degree,
so the numerator itself is zero. -/
theorem complementNumeratorClass_jacobian_one_eq_zero
    (b : complementNumeratorSpace R n d 1)
    (a : Fin (n + 2) → Coordinates R (n + 1))
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      (-(n + 1 : ℕ) : ℤ))
    (hsum : ∑ i, a i * pderiv i f = b.val) :
    complementNumeratorClass R S f hf hd 1 b = 0 := by
  have ha0 : a = 0 := by
    funext i
    apply MvPolynomial.ext
    intro e
    change (a i).coeff e = 0
    by_contra h
    have he := ha i h
    rw [Koszul.weight_one_int] at he
    omega
  have hb0 : b = 0 := by
    apply Subtype.ext
    change b.val = 0
    simpa only [ha0, Pi.zero_apply, zero_mul, Finset.sum_const_zero] using hsum.symm
  rw [hb0, map_zero]

/-- A specified homogeneous monomial remainder is retained by the integral pole step. -/
theorem complementNumeratorClass_remainder_reduction (k : ℕ)
    (b r : complementNumeratorSpace R n d (k + 1))
    (a : Fin (n + 2) → Coordinates R (n + 1))
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((k : ℤ) * (d : ℤ) - (n + 1 : ℕ)))
    (hsum : r.val + ∑ i, a i * pderiv i f = b.val) :
    k • complementNumeratorClass R S f hf hd (k + 1) b =
      k • complementNumeratorClass R S f hf hd (k + 1) r +
        complementNumeratorClass R S f hf hd k (complementNumeratorDivergence R k a ha) := by
  have he : ∑ i, a i * pderiv i f = (b - r).val := by
    change ∑ i, a i * pderiv i f = b.val - r.val
    exact (eq_sub_iff_add_eq).mpr ((add_comm _ _).trans hsum)
  have h := complementNumeratorClass_jacobian_reduction R S f hf hd k (b - r) a ha he
  rw [map_sub, nsmul_sub] at h
  exact ((sub_eq_iff_eq_add).mp h).trans (add_comm _ _)

/-- An invertible pole factor gives an integral remainder plus an integral lower-pole class. -/
theorem complementNumeratorClass_remainder_reduction_unit (k : ℕ)
    (b r : complementNumeratorSpace R n d (k + 1))
    (a : Fin (n + 2) → Coordinates R (n + 1))
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((k : ℤ) * (d : ℤ) - (n + 1 : ℕ)))
    (hsum : r.val + ∑ i, a i * pderiv i f = b.val) (c : R) (hc : c * (k : R) = 1) :
    complementNumeratorClass R S f hf hd (k + 1) b =
      complementNumeratorClass R S f hf hd (k + 1) r +
        c • complementNumeratorClass R S f hf hd k (complementNumeratorDivergence R k a ha) := by
  have h := congrArg (fun v => c • v)
    (complementNumeratorClass_remainder_reduction R S f hf hd k b r a ha hsum)
  simpa only [smul_add, ← Nat.cast_smul_eq_nsmul R, smul_smul, hc, one_smul] using h

end Projective.DifferentialForms
