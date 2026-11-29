import PoleReduction.DifferentialForms.CommonResidue.LogPolynomialZeroCoordinates
import PoleReduction.DifferentialForms.PolynomialModuleDifferential
import PoleReduction.DifferentialForms.PolarCoefficientComplex

/-! # Finite coefficients of logarithmic polynomial differential operators

Coefficient extraction is compatible with any R-linear coefficient map.
The corrected Euler operator has integer weights and a zero terminal
coefficient, before any integer is inverted.
-/

noncomputable section
set_option maxSynthPendingDepth 8

open scoped TensorProduct Pointwise

namespace Projective.CommonResidue.LogPolynomialCoefficientCalculus

open LogPolynomialCoordinates LogPolynomialRepresentatives PolynomialModuleDifferential

variable (R C : Type*) [CommRing R] [CommRing C] [Algebra R C]
  {I : Type*} (y : I → C)

/-- Extracting coefficients after the polynomial splitting reads the two tensor summands. -/
theorem finite_split (q s : ℕ) (a : Coeff R C y (q + 1)) (b : Coeff R C y q) :
    finite R C y q s (Submodule.Quotient.mk
      (tangential R C y (q + 1) a + normal R C y q b)) =
      (tensorCoefficients R C y (q + 1) s (Submodule.Quotient.mk a),
        tensorCoefficients R C y q s (Submodule.Quotient.mk b)) := by
  simp only [finite_mk, map_add, split_tangential, split_normal, Prod.mk_add_mk,
    zero_add, add_zero]

/-- Degree zero reads the single tangential tensor summand. -/
theorem finiteZero_tangential (s : ℕ) (a : Coeff R C y 0) :
    finiteZero R C y s (Submodule.Quotient.mk (tangential R C y 0 a)) =
      tensorCoefficients R C y 0 s (Submodule.Quotient.mk a) := by
  simp only [finiteZero_mk, splitZero_tangential]

/-- An R-linear coefficient map acts on each finite polynomial coefficient. -/
theorem coefficients_coefficientMap (q s : ℕ)
    (d : LogForms R C y q →ₗ[R] LogForms R C y (q + 1)) (a : Coeff R C y q) :
    tensorCoefficients R C y (q + 1) s (Submodule.Quotient.mk
      (tensorCoefficientMap R C (LogForms R C y q) (LogForms R C y (q + 1)) d a)) =
      fun i => d (tensorCoefficients R C y q s (Submodule.Quotient.mk a) i) := by
  funext i
  simp only [tensorCoefficients_mk, tensorCoefficientMap, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearMap.restrictScalars_apply, LinearEquiv.apply_symm_apply,
    coefficientMap_coeff]

/-- Multiplying the coefficient differential by X prepends zero to its finite array. -/
theorem coefficients_X_coefficientMap (q s : ℕ)
    (d : LogForms R C y q →ₗ[R] LogForms R C y (q + 1)) (a : Coeff R C y q) :
    tensorCoefficients R C y (q + 1) (s + 1) (Submodule.Quotient.mk
      ((Polynomial.X : Polynomial C) •
        tensorCoefficientMap R C (LogForms R C y q) (LogForms R C y (q + 1)) d a)) =
      Fin.cons 0 (fun i => d (tensorCoefficients R C y q s (Submodule.Quotient.mk a) i)) := by
  rw [tensorCoefficients_X_smul, coefficients_coefficientMap]

/-- The Euler operator multiplies the coefficient of degree n by n. -/
theorem euler_coefficient (q n : ℕ) (a : Coeff R C y q) :
    (PolynomialModule.polynomialTensorProductLEquivPolynomialModule C (LogForms R C y q)
      ((Polynomial.X : Polynomial C) • tensorNormalDerivative C (LogForms R C y q) a)).coeff n =
      n • (PolynomialModule.polynomialTensorProductLEquivPolynomialModule C
        (LogForms R C y q) a).coeff n := by
  simp only [map_smul, tensorNormalDerivative, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [← pow_one (Polynomial.X : Polynomial C), PolynomialModuleCoordinates.X_pow_smul_coeff]
  cases n with
  | zero => simp
  | succ n => simp [normalDerivative_coeff]

private theorem nsmul_sub_of_le {M : Type*} [AddCommGroup M]
    (n m : ℕ) (h : n ≤ m) (x : M) : n • x - m • x = -((m - n) • x) := by
  have h' := congrArg (fun k : ℕ => k • x) (Nat.add_sub_of_le h)
  simp only [add_nsmul] at h'
  rw [← h']
  abel

/-- The corrected Euler operator has the integral weights and a zero terminal coefficient. -/
theorem coefficients_correctedEuler (q s : ℕ) (a : Coeff R C y q) :
    tensorCoefficients R C y q (s + 1) (Submodule.Quotient.mk
      ((Polynomial.X : Polynomial C) • tensorNormalDerivative C (LogForms R C y q) a - s • a)) =
      Fin.snoc (fun i : Fin s => -((s - i.val) •
        tensorCoefficients R C y q s (Submodule.Quotient.mk a) i)) 0 := by
  funext i
  cases i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last, tensorCoefficients_mk]
    change (PolynomialModule.polynomialTensorProductLEquivPolynomialModule C
      (LogForms R C y q) ((Polynomial.X : Polynomial C) •
        tensorNormalDerivative C (LogForms R C y q) a - s • a)).coeff s = 0
    rw [map_sub, map_nsmul]
    change (PolynomialModule.polynomialTensorProductLEquivPolynomialModule C
      (LogForms R C y q) ((Polynomial.X : Polynomial C) •
        tensorNormalDerivative C (LogForms R C y q) a)).coeff s -
      s • (PolynomialModule.polynomialTensorProductLEquivPolynomialModule C
        (LogForms R C y q) a).coeff s = 0
    rw [euler_coefficient, sub_self]
  | cast i =>
    simp only [Fin.snoc_castSucc, tensorCoefficients_mk]
    change (PolynomialModule.polynomialTensorProductLEquivPolynomialModule C
      (LogForms R C y q) ((Polynomial.X : Polynomial C) •
        tensorNormalDerivative C (LogForms R C y q) a - s • a)).coeff i.val = _
    rw [map_sub, map_nsmul]
    change (PolynomialModule.polynomialTensorProductLEquivPolynomialModule C
      (LogForms R C y q) ((Polynomial.X : Polynomial C) •
        tensorNormalDerivative C (LogForms R C y q) a)).coeff i.val -
      s • (PolynomialModule.polynomialTensorProductLEquivPolynomialModule C
        (LogForms R C y q) a).coeff i.val = _
    rw [euler_coefficient]
    exact nsmul_sub_of_le i.val s (Nat.le_of_lt i.isLt) _

/-- Finite coefficients of the corrected split formula, before reversing indices. -/
theorem finite_corrected (q s : ℕ)
    (d : LogForms R C y q →ₗ[R] LogForms R C y (q + 1))
    (d' : LogForms R C y (q + 1) →ₗ[R] LogForms R C y (q + 2))
    (a : Coeff R C y (q + 1)) (b : Coeff R C y q) :
    finite R C y (q + 1) (s + 1) (Submodule.Quotient.mk
      (tangential R C y (q + 2) ((Polynomial.X : Polynomial C) •
        tensorCoefficientMap R C (LogForms R C y (q + 1)) (LogForms R C y (q + 2)) d' a) +
      normal R C y (q + 1)
        ((Polynomial.X : Polynomial C) • tensorNormalDerivative C (LogForms R C y (q + 1)) a -
          s • a - (Polynomial.X : Polynomial C) •
            tensorCoefficientMap R C (LogForms R C y q) (LogForms R C y (q + 1)) d b))) =
      (Fin.cons 0 (fun i => d' (tensorCoefficients R C y (q + 1) s (Submodule.Quotient.mk a) i)),
        Fin.snoc (fun i : Fin s => -((s - i.val) •
          tensorCoefficients R C y (q + 1) s (Submodule.Quotient.mk a) i)) 0 -
        Fin.cons 0 (fun i => d (tensorCoefficients R C y q s (Submodule.Quotient.mk b) i))) := by
  simp only [finite_split]
  apply Prod.ext
  · exact coefficients_X_coefficientMap R C y (q + 1) s d' a
  · let Q : Coeff R C y (q + 1) →ₗ[Polynomial C]
        QuotSMulTop ((Polynomial.X : Polynomial C) ^ (s + 1)) (Coeff R C y (q + 1)) :=
      ((Polynomial.X : Polynomial C) ^ (s + 1) •
        (⊤ : Submodule (Polynomial C) (Coeff R C y (q + 1)))).mkQ
    let E := tensorCoefficients R C y (q + 1) (s + 1)
    let c := (Polynomial.X : Polynomial C) •
      tensorNormalDerivative C (LogForms R C y (q + 1)) a - s • a
    let e := (Polynomial.X : Polynomial C) •
      tensorCoefficientMap R C (LogForms R C y q) (LogForms R C y (q + 1)) d b
    have hsub : E (Q (c - e)) = E (Q c) - E (Q e) :=
      (congrArg E (map_sub Q c e)).trans (map_sub E (Q c) (Q e))
    exact hsub.trans (congrArg₂ (· - ·)
      (coefficients_correctedEuler R C y (q + 1) s a)
      (coefficients_X_coefficientMap R C y q s d b))

/-- The degree-zero corrected formula has no normal input coefficients. -/
theorem finite_correctedZero (s : ℕ)
    (d : LogForms R C y 0 →ₗ[R] LogForms R C y 1) (a : Coeff R C y 0) :
    finite R C y 0 (s + 1) (Submodule.Quotient.mk
      (tangential R C y 1 ((Polynomial.X : Polynomial C) •
        tensorCoefficientMap R C (LogForms R C y 0) (LogForms R C y 1) d a) +
      normal R C y 0
        ((Polynomial.X : Polynomial C) • tensorNormalDerivative C (LogForms R C y 0) a - s • a))) =
      (Fin.cons 0 (fun i => d (tensorCoefficients R C y 0 s (Submodule.Quotient.mk a) i)),
        Fin.snoc (fun i : Fin s => -((s - i.val) •
          tensorCoefficients R C y 0 s (Submodule.Quotient.mk a) i)) 0) := by
  simp only [finite_split]
  exact Prod.ext (coefficients_X_coefficientMap R C y 0 s d a)
    (coefficients_correctedEuler R C y 0 s a)

end Projective.CommonResidue.LogPolynomialCoefficientCalculus
