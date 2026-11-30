import PoleReduction.DifferentialForms.PolynomialExteriorSplitting
import PoleReduction.DifferentialForms.ExteriorBaseChange

/-!
# Polynomial exterior forms with coefficient-form coordinates

The tangential and normal-first splitting is identified with scalar extensions
of the actual coefficient differential forms over the original base ring.
In positive degree the coordinates are `alpha + dX wedge beta`, where `alpha`
and `beta` have coefficients in the corresponding exterior powers of
`KaehlerDifferential R B`.  No smoothness or characteristic hypothesis is used.
-/

noncomputable section

open scoped TensorProduct
open KaehlerDifferential Polynomial

namespace Projective.PolynomialCoefficientExterior

variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]

/-- Polynomial scalar extension of the original coefficient differential forms. -/
abbrev CoefficientForms (q : ℕ) := B[X] ⊗[B] (⋀[B]^q Ω[B⁄R])

/-- Exterior base change identifies the tangential forms with coefficient forms. -/
def coefficientEquiv (q : ℕ) :
    PolynomialExterior.TangentialForms R B q ≃ₗ[B[X]] CoefficientForms R B q :=
  ExteriorBaseChange.equiv B B[X] Ω[B⁄R] q

@[simp]
theorem coefficientEquiv_ιMulti_one (q : ℕ) (v : Fin q → Ω[B⁄R]) :
    coefficientEquiv R B q
      (exteriorPower.ιMulti B[X] q (fun i => (1 : B[X]) ⊗ₜ[B] v i)) =
      (1 : B[X]) ⊗ₜ[B] exteriorPower.ιMulti B q v :=
  ExteriorBaseChange.equiv_ιMulti_one B B[X] Ω[B⁄R] q v

@[simp]
theorem coefficientEquiv_symm_tmul_ιMulti (q : ℕ) (p : B[X]) (v : Fin q → Ω[B⁄R]) :
    (coefficientEquiv R B q).symm (p ⊗ₜ[B] exteriorPower.ιMulti B q v) =
      p • exteriorPower.ιMulti B[X] q (fun i => (1 : B[X]) ⊗ₜ[B] v i) :=
  ExteriorBaseChange.equiv_symm_tmul_ιMulti B B[X] Ω[B⁄R] q p v

/-- Actual polynomial forms split into coefficient forms in adjacent degrees. -/
def equiv (q : ℕ) :
    (⋀[B[X]]^(q + 1) Ω[B[X]⁄R]) ≃ₗ[B[X]]
      CoefficientForms R B (q + 1) × CoefficientForms R B q :=
  (PolynomialExterior.equiv R B q).trans
    (LinearEquiv.prodCongr (coefficientEquiv R B (q + 1)) (coefficientEquiv R B q))

/-- Coefficient forms included tangentially in the original polynomial form module. -/
def tangentialInclusion (q : ℕ) :
    CoefficientForms R B q →ₗ[B[X]] ⋀[B[X]]^q Ω[B[X]⁄R] :=
  (PolynomialExterior.tangentialInclusion R B q).comp
    (coefficientEquiv R B q).symm.toLinearMap

/-- The original polynomial differential `dX` wedged first with coefficient forms. -/
def normalInclusion (q : ℕ) :
    CoefficientForms R B q →ₗ[B[X]] ⋀[B[X]]^(q + 1) Ω[B[X]⁄R] :=
  (PolynomialExterior.normalInclusion R B q).comp
    (coefficientEquiv R B q).symm.toLinearMap

@[simp]
theorem tangentialInclusion_tmul_ιMulti (q : ℕ) (p : B[X]) (v : Fin q → Ω[B⁄R]) :
    tangentialInclusion R B q (p ⊗ₜ[B] exteriorPower.ιMulti B q v) =
      p • exteriorPower.ιMulti B[X] q (fun i => KaehlerDifferential.map R R B B[X] (v i)) := by
  simp only [tangentialInclusion, LinearMap.comp_apply, LinearEquiv.coe_coe,
    coefficientEquiv_symm_tmul_ιMulti, map_smul,
    PolynomialExterior.tangentialInclusion_ιMulti, mapBaseChange_tmul, one_smul]

@[simp]
theorem normalInclusion_tmul_ιMulti (q : ℕ) (p : B[X]) (v : Fin q → Ω[B⁄R]) :
    normalInclusion R B q (p ⊗ₜ[B] exteriorPower.ιMulti B q v) =
      p • exteriorPower.ιMulti B[X] (q + 1)
        (Fin.cons (D R B[X] X) (fun i => KaehlerDifferential.map R R B B[X] (v i))) := by
  simp only [normalInclusion, LinearMap.comp_apply, LinearEquiv.coe_coe,
    coefficientEquiv_symm_tmul_ιMulti, map_smul,
    PolynomialExterior.normalInclusion_ιMulti, mapBaseChange_tmul, one_smul]

@[simp]
theorem equiv_tangentialInclusion (q : ℕ) (a : CoefficientForms R B (q + 1)) :
    equiv R B q (tangentialInclusion R B (q + 1) a) = (a, 0) := by
  simp [equiv, tangentialInclusion]

@[simp]
theorem equiv_normalInclusion (q : ℕ) (b : CoefficientForms R B q) :
    equiv R B q (normalInclusion R B q b) = (0, b) := by
  simp [equiv, normalInclusion]

/-- The inverse reconstructs the form with the original normal differential on the left. -/
@[simp]
theorem equiv_symm_apply (q : ℕ)
    (a : CoefficientForms R B (q + 1)) (b : CoefficientForms R B q) :
    (equiv R B q).symm (a, b) =
      tangentialInclusion R B (q + 1) a + normalInclusion R B q b := by
  apply (equiv R B q).injective
  rw [LinearEquiv.apply_symm_apply, map_add, equiv_tangentialInclusion, equiv_normalInclusion]
  simp

/-- Exact coefficient wedges retain their differentials relative to the original base. -/
theorem equiv_coefficient_exact_wedge (q : ℕ) (b : Fin (q + 1) → B) :
    equiv R B q (exteriorPower.ιMulti B[X] (q + 1) (fun i => D R B[X] (C (b i)))) =
      ((1 : B[X]) ⊗ₜ[B] exteriorPower.ιMulti B (q + 1) (fun i => D R B (b i)), 0) := by
  simp [equiv, PolynomialExterior.equiv_coefficient_exact_wedge]

/-- Normal-first exact wedges have the expected coefficient-form normal component. -/
theorem equiv_normal_exact_wedge (q : ℕ) (b : Fin q → B) :
    equiv R B q (exteriorPower.ιMulti B[X] (q + 1)
      (Fin.cons (D R B[X] X) (fun i => D R B[X] (C (b i))))) =
      (0, (1 : B[X]) ⊗ₜ[B] exteriorPower.ιMulti B q (fun i => D R B (b i))) := by
  simp [equiv, PolynomialExterior.equiv_normal_exact_wedge]

/-- A polynomial multiple of a coefficient exact wedge has exactly its tangential coefficient. -/
theorem equiv_weighted_coefficient_exact_wedge (q : ℕ) (p : B[X]) (b : Fin (q + 1) → B) :
    equiv R B q (p • exteriorPower.ιMulti B[X] (q + 1)
      (fun i => D R B[X] (C (b i)))) =
      (p ⊗ₜ[B] exteriorPower.ιMulti B (q + 1) (fun i => D R B (b i)), 0) := by
  rw [map_smul, equiv_coefficient_exact_wedge]
  simp only [Prod.smul_mk, TensorProduct.smul_tmul', smul_eq_mul, mul_one, smul_zero]

/-- A polynomial multiple of a normal-first exact wedge has exactly its normal coefficient. -/
theorem equiv_weighted_normal_exact_wedge (q : ℕ) (p : B[X]) (b : Fin q → B) :
    equiv R B q (p • exteriorPower.ιMulti B[X] (q + 1)
      (Fin.cons (D R B[X] X) (fun i => D R B[X] (C (b i))))) =
      (0, p ⊗ₜ[B] exteriorPower.ιMulti B q (fun i => D R B (b i))) := by
  rw [map_smul, equiv_normal_exact_wedge]
  simp only [Prod.smul_mk, TensorProduct.smul_tmul', smul_eq_mul, mul_one, smul_zero]

/-- The coefficient tensor modules can also be read as polynomials with form coefficients. -/
def polynomialEquiv (q : ℕ) :
    (⋀[B[X]]^(q + 1) Ω[B[X]⁄R]) ≃ₗ[B[X]]
      PolynomialModule B (⋀[B]^(q + 1) Ω[B⁄R]) × PolynomialModule B (⋀[B]^q Ω[B⁄R]) :=
  (equiv R B q).trans (LinearEquiv.prodCongr
    (PolynomialModule.polynomialTensorProductLEquivPolynomialModule B (⋀[B]^(q + 1) Ω[B⁄R]))
    (PolynomialModule.polynomialTensorProductLEquivPolynomialModule B (⋀[B]^q Ω[B⁄R])))

/-- Degree zero consists of the polynomial scalar itself, without a normal component. -/
def degreeZeroEquiv : (⋀[B[X]]^0 Ω[B[X]⁄R]) ≃ₗ[B[X]] B[X] :=
  PolynomialExterior.degreeZeroEquiv R B

@[simp]
theorem degreeZeroEquiv_ιMulti (v : Fin 0 → Ω[B[X]⁄R]) :
    degreeZeroEquiv R B (exteriorPower.ιMulti B[X] 0 v) = 1 :=
  PolynomialExterior.degreeZeroEquiv_ιMulti R B v

end Projective.PolynomialCoefficientExterior
