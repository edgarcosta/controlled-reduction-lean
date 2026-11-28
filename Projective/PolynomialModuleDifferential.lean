import Mathlib.Algebra.Polynomial.Module.TensorProduct
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Coefficientwise and normal operators on polynomial modules

An `R`-linear operator on a `B`-module extends coefficientwise to its
polynomial module. No `B`-linearity is asserted or used. The separate normal
operator differentiates the polynomial variable and commutes with every
coefficientwise `R`-linear operator.
-/

noncomputable section

open scoped TensorProduct
open Polynomial

namespace Projective.PolynomialModuleDifferential

variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]
variable (M N : Type*) [AddCommGroup M] [AddCommGroup N]
  [Module B M] [Module B N] [Module R M] [Module R N]
  [IsScalarTower R B M] [IsScalarTower R B N]

/-- Apply an `R`-linear map to each coefficient. In particular, this does not
form a tensor product over `B` of a map that is only `R`-linear. -/
def coefficientMap (d : M →ₗ[R] N) :
    PolynomialModule B M →ₗ[R] PolynomialModule B N :=
  (PolynomialModule.coeffLinearEquiv B R).symm.toLinearMap.comp
    ((Finsupp.mapRange.linearMap d).comp
      (PolynomialModule.coeffLinearEquiv B R).toLinearMap)

omit [Algebra R B] [IsScalarTower R B M] [IsScalarTower R B N] in
@[simp]
theorem coefficientMap_coeff (d : M →ₗ[R] N) (p : PolynomialModule B M) (n : ℕ) :
    (coefficientMap R B M N d p).coeff n = d (p.coeff n) := rfl

omit [Algebra R B] [IsScalarTower R B M] [IsScalarTower R B N] in
@[simp]
theorem coefficientMap_single (d : M →ₗ[R] N) (n : ℕ) (u : M) :
    coefficientMap R B M N d (PolynomialModule.single B n u) =
      PolynomialModule.single B n (d u) := by
  ext j
  simp only [coefficientMap_coeff, PolynomialModule.coeff_single, Finsupp.single_apply]
  split_ifs <;> simp

/-- Differentiate the polynomial variable. This map is `B`-linear, including
when the coefficients have torsion or `B` has positive characteristic. -/
def normalDerivative : PolynomialModule B M →ₗ[B] PolynomialModule B M :=
  (Finsupp.lsum B (fun n : ℕ => n • PolynomialModule.lsingle B (M := M) (n - 1))).comp
    (PolynomialModule.coeffLinearEquiv B B).toLinearMap

@[simp]
theorem normalDerivative_single (n : ℕ) (u : M) :
    normalDerivative B M (PolynomialModule.single B n u) =
      n • PolynomialModule.single B (n - 1) u := by
  change Finsupp.lsum B _ (Finsupp.single n u) = _
  rw [Finsupp.lsum_single]
  rfl

/-- The coefficient of degree `n` uses just the coefficient of degree `n+1`. -/
theorem normalDerivative_coeff (p : PolynomialModule B M) (n : ℕ) :
    (normalDerivative B M p).coeff n = (n + 1) • p.coeff (n + 1) := by
  induction p using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single j u =>
    rw [normalDerivative_single]
    change j • (Finsupp.single (j - 1) u) n = (n + 1) • (Finsupp.single j u) (n + 1)
    by_cases hj : j = 0
    · simp [hj]
    · have hiff : j - 1 = n ↔ j = n + 1 := by omega
      simp only [Finsupp.single_apply, hiff]
      split_ifs with h
      · subst j
        rfl
      · simp

omit [Algebra R B] [IsScalarTower R B M] [IsScalarTower R B N] in
/-- Coefficientwise `R`-linear operations commute with normal differentiation. -/
theorem coefficientMap_normalDerivative (d : M →ₗ[R] N) (p : PolynomialModule B M) :
    coefficientMap R B M N d (normalDerivative B M p) =
      normalDerivative B N (coefficientMap R B M N d p) := by
  ext n
  simp only [coefficientMap_coeff, normalDerivative_coeff, map_nsmul]

/-- A monomial tensor is the polynomial module with the displayed coefficient. -/
theorem tensorEquiv_X_pow_tmul (n : ℕ) (u : M) :
    PolynomialModule.polynomialTensorProductLEquivPolynomialModule B M
        ((X ^ n : B[X]) ⊗ₜ[B] u) = PolynomialModule.single B n u := by
  change LinearMap.liftBaseChange B[X] (PolynomialModule.lsingle B (M := M) 0)
    ((X ^ n : B[X]) ⊗ₜ[B] u) = _
  simp only [LinearMap.liftBaseChange_tmul, ← monomial_one_right_eq_X_pow,
    PolynomialModule.monomial_smul_lsingle, add_zero, one_smul]
  rfl

/-- The inverse realization of a single polynomial-module coefficient. -/
theorem tensorEquiv_symm_single (n : ℕ) (u : M) :
    (PolynomialModule.polynomialTensorProductLEquivPolynomialModule B M).symm
        (PolynomialModule.single B n u) = (X ^ n : B[X]) ⊗ₜ[B] u :=
  (LinearEquiv.symm_apply_eq _).mpr (tensorEquiv_X_pow_tmul B M n u).symm

/-- Coefficientwise extension expressed in the actual tensor coefficient
module, using its polynomial-module realization. -/
def tensorCoefficientMap (d : M →ₗ[R] N) :
    B[X] ⊗[B] M →ₗ[R] B[X] ⊗[B] N :=
  let eM := PolynomialModule.polynomialTensorProductLEquivPolynomialModule B M
  let eN := PolynomialModule.polynomialTensorProductLEquivPolynomialModule B N
  (eN.symm.toLinearMap.restrictScalars R).comp
    ((coefficientMap R B M N d).comp (eM.toLinearMap.restrictScalars R))

@[simp]
theorem tensorCoefficientMap_X_pow_tmul (d : M →ₗ[R] N) (n : ℕ) (u : M) :
    tensorCoefficientMap R B M N d ((X ^ n : B[X]) ⊗ₜ[B] u) =
      (X ^ n : B[X]) ⊗ₜ[B] d u := by
  simp only [tensorCoefficientMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.restrictScalars_apply, tensorEquiv_X_pow_tmul,
    coefficientMap_single, tensorEquiv_symm_single]

/-- Normal differentiation expressed in the actual tensor coefficient module. -/
def tensorNormalDerivative : B[X] ⊗[B] M →ₗ[B] B[X] ⊗[B] M :=
  let e := PolynomialModule.polynomialTensorProductLEquivPolynomialModule B M
  (e.symm.toLinearMap.restrictScalars B).comp
    ((normalDerivative B M).comp (e.toLinearMap.restrictScalars B))

@[simp]
theorem tensorNormalDerivative_X_pow_tmul (n : ℕ) (u : M) :
    tensorNormalDerivative B M ((X ^ n : B[X]) ⊗ₜ[B] u) =
      n • ((X ^ (n - 1) : B[X]) ⊗ₜ[B] u) := by
  simp only [tensorNormalDerivative, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.restrictScalars_apply, tensorEquiv_X_pow_tmul,
    normalDerivative_single, map_nsmul, tensorEquiv_symm_single]

/-- A coefficient of a polynomial tensor belongs inside the module coefficient. -/
theorem monomial_tmul (n : ℕ) (b : B) (u : M) :
    (monomial n b : B[X]) ⊗ₜ[B] u = (X ^ n : B[X]) ⊗ₜ[B] (b • u) := by
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Polynomial.smul_eq_C_mul,
    C_mul_X_pow_eq_monomial]

/-- A natural factor in a monomial coefficient is the corresponding additive
multiple of the entire tensor coefficient. -/
theorem monomial_mul_nat_tmul (k n : ℕ) (b : B) (u : M) :
    (monomial k (b * n) : B[X]) ⊗ₜ[B] u =
      n • ((X ^ k : B[X]) ⊗ₜ[B] (b • u)) := by
  rw [monomial_tmul, mul_comm b, mul_smul, Nat.cast_smul_eq_nsmul,
    TensorProduct.tmul_smul]

/-- The coefficient derivative differentiates the full coefficient `b • u`. -/
theorem tensorCoefficientMap_monomial_tmul (d : M →ₗ[R] N) (n : ℕ) (b : B) (u : M) :
    tensorCoefficientMap R B M N d ((monomial n b : B[X]) ⊗ₜ[B] u) =
      (X ^ n : B[X]) ⊗ₜ[B] d (b • u) := by
  rw [monomial_tmul, tensorCoefficientMap_X_pow_tmul]

omit [Module R M] [IsScalarTower R B M] in
/-- Powers of the variable tensored with arbitrary module coefficients span
the tensor module even when only `R`-linearity is available. -/
theorem tensorLinearMap_ext {K : Type*} [AddCommGroup K] [Module R K]
    (F G : B[X] ⊗[B] M →ₗ[R] K)
    (h : ∀ (n : ℕ) (u : M), F ((X ^ n : B[X]) ⊗ₜ[B] u) =
      G ((X ^ n : B[X]) ⊗ₜ[B] u)) : F = G := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul p u =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [TensorProduct.add_tmul, map_add, hp, hq]
    | monomial n b => rw [monomial_tmul]; exact h n (b • u)
  | add x y hx hy => simp only [map_add, hx, hy]

end Projective.PolynomialModuleDifferential
