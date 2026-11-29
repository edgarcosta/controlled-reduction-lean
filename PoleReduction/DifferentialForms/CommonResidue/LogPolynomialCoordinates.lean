import PoleReduction.DifferentialForms.CommonResidue.LogPolynomialSplitting
import PoleReduction.DifferentialForms.CommonResidue.LogFiniteExterior
import PoleReduction.DifferentialForms.ExteriorBaseChange
import PoleReduction.DifferentialForms.PolynomialModuleJets

/-! # Finite coefficients of polynomial logarithmic forms

Polynomial splitting and exterior base change identify the two components
with polynomial tensors of logarithmic coefficient forms. Their finite jets
are coefficient arrays, including degree zero and truncation order zero.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Pointwise TensorProduct
open Polynomial

namespace Projective.CommonResidue.LogPolynomialCoordinates

section Product

variable {B U V : Type*} [CommRing B] [AddCommGroup U] [Module B U]
  [AddCommGroup V] [Module B V]

/-- A scalar quotient commutes with a binary product of modules. -/
def quotientProdEquiv (b : B) :
    QuotSMulTop b (U × V) ≃ₗ[B] QuotSMulTop b U × QuotSMulTop b V :=
  LinearEquiv.ofLinearMap
    ((QuotSMulTop.map b (LinearMap.fst B U V)).prod
      (QuotSMulTop.map b (LinearMap.snd B U V)))
    ((QuotSMulTop.map b (LinearMap.inl B U V)).coprod
      (QuotSMulTop.map b (LinearMap.inr B U V)))
    (by
      apply LinearMap.ext
      rintro ⟨x, y⟩
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      change (Submodule.Quotient.mk (u + 0), Submodule.Quotient.mk (0 + v)) = _
      simp)
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨⟨u, v⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change (Submodule.Quotient.mk (u, (0 : V)) : QuotSMulTop b (U × V)) +
        Submodule.Quotient.mk ((0 : U), v) = _
      rw [← Submodule.Quotient.mk_add]
      simp)

@[simp] theorem quotientProdEquiv_mk (b : B) (u : U) (v : V) :
    quotientProdEquiv (U := U) (V := V) b
      (Submodule.Quotient.mk (u, v) : QuotSMulTop b (U × V)) =
      (Submodule.Quotient.mk u, Submodule.Quotient.mk v) := rfl

end Product

variable (R C : Type*) [CommRing R] [CommRing C] [Algebra R C]
  {I : Type*} (y : I → C)

abbrev Coeff (q : ℕ) := C[X] ⊗[C] LogForms R C y q

/-- Polynomial logarithmic forms split into tangential and normal-first coefficient forms. -/
def split (q : ℕ) : LogForms R C[X] (fun i => Polynomial.C (y i)) (q + 1) ≃ₗ[C[X]]
    Coeff R C y (q + 1) × Coeff R C y q :=
  (polynomialLogExteriorEquiv R C y q).trans
    ((ExteriorBaseChange.equiv C C[X] (LogCotangent R C y) (q + 1)).prodCongr
      (ExteriorBaseChange.equiv C C[X] (LogCotangent R C y) q))

/-- The coefficient description in degree zero uses the exterior degree-zero equivalences. -/
def splitZero : LogForms R C[X] (fun i => Polynomial.C (y i)) 0 ≃ₗ[C[X]] Coeff R C y 0 :=
  (polynomialLogExteriorZeroEquiv R C y).trans
    ((exteriorPower.zeroEquiv C[X] (C[X] ⊗[C] LogCotangent R C y)).symm.trans
      (ExteriorBaseChange.equiv C C[X] (LogCotangent R C y) 0))

/-- Tensor-product jets have their first `s` logarithmic coefficients. -/
def tensorCoefficients (q s : ℕ) :
    QuotSMulTop (X ^ s : C[X]) (Coeff R C y q) ≃ₗ[C] (Fin s → LogForms R C y q) :=
  ((PolynomialCotangent.powerJetEquiv C (Coeff R C y q) s).restrictScalars C).trans
    (PolynomialModuleCoordinates.tensorJetEquiv C (LogForms R C y q) s)

@[simp] theorem tensorCoefficients_mk (q s : ℕ) (w : Coeff R C y q) (i : Fin s) :
    tensorCoefficients R C y q s (Submodule.Quotient.mk w) i =
      (PolynomialModule.polynomialTensorProductLEquivPolynomialModule C
        (LogForms R C y q) w).coeff i.val :=
  rfl

/-- Finite polynomial logarithmic form jets in positive degree. -/
def finite (q s : ℕ) :
    QuotSMulTop (X ^ s : C[X])
      (LogForms R C[X] (fun i => Polynomial.C (y i)) (q + 1)) ≃ₗ[C]
      (Fin s → LogForms R C y (q + 1)) × (Fin s → LogForms R C y q) :=
  (((QuotSMulTop.congr (X ^ s : C[X]) (split R C y q)).trans
    (quotientProdEquiv (X ^ s : C[X]))).restrictScalars C).trans
      ((tensorCoefficients R C y (q + 1) s).prodCongr (tensorCoefficients R C y q s))

/-- Finite polynomial logarithmic form jets in degree zero. -/
def finiteZero (s : ℕ) :
    QuotSMulTop (X ^ s : C[X]) (LogForms R C[X] (fun i => Polynomial.C (y i)) 0) ≃ₗ[C]
      (Fin s → LogForms R C y 0) :=
  ((QuotSMulTop.congr (X ^ s : C[X]) (splitZero R C y)).restrictScalars C).trans
    (tensorCoefficients R C y 0 s)

@[simp] theorem finite_mk (q s : ℕ)
    (w : LogForms R C[X] (fun i => Polynomial.C (y i)) (q + 1)) :
    finite R C y q s (Submodule.Quotient.mk w) =
      (tensorCoefficients R C y (q + 1) s (Submodule.Quotient.mk (split R C y q w).1),
        tensorCoefficients R C y q s (Submodule.Quotient.mk (split R C y q w).2)) := rfl

@[simp] theorem finiteZero_mk (s : ℕ)
    (w : LogForms R C[X] (fun i => Polynomial.C (y i)) 0) :
    finiteZero R C y s (Submodule.Quotient.mk w) =
      tensorCoefficients R C y 0 s (Submodule.Quotient.mk (splitZero R C y w)) := rfl

set_option maxHeartbeats 800000 in
-- Comparing the scalar actions through the quotient requires additional normalization.
/-- Multiplication by the parameter prepends a zero coefficient. -/
theorem tensorCoefficients_X_smul (q s : ℕ) (w : Coeff R C y q) :
    tensorCoefficients R C y q (s + 1) (Submodule.Quotient.mk ((X : C[X]) • w)) =
      Fin.cons 0 (tensorCoefficients R C y q s (Submodule.Quotient.mk w)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [tensorCoefficients_mk, map_smul]
    simp only [Fin.cons_zero]
    rw [← pow_one (X : C[X]), PolynomialModuleCoordinates.X_pow_smul_coeff]
    simp
  · rw [tensorCoefficients_mk, map_smul]
    simp only [Fin.cons_succ, tensorCoefficients_mk]
    rw [← pow_one (X : C[X]), PolynomialModuleCoordinates.X_pow_smul_coeff]
    simp

set_option maxHeartbeats 800000 in
-- Comparing the scalar actions through the quotient requires additional normalization.
theorem finite_X_smul (q s : ℕ)
    (w : LogForms R C[X] (fun i => Polynomial.C (y i)) (q + 1)) :
    finite R C y q (s + 1) (Submodule.Quotient.mk ((X : C[X]) • w)) =
      (Fin.cons 0 (finite R C y q s (Submodule.Quotient.mk w)).1,
        Fin.cons 0 (finite R C y q s (Submodule.Quotient.mk w)).2) := by
  change (tensorCoefficients R C y (q + 1) (s + 1)
      (Submodule.Quotient.mk (split R C y q ((X : C[X]) • w)).1),
    tensorCoefficients R C y q (s + 1)
      (Submodule.Quotient.mk (split R C y q ((X : C[X]) • w)).2)) = _
  rw [(split R C y q).map_smul]
  exact Prod.ext (tensorCoefficients_X_smul R C y (q + 1) s _)
    (tensorCoefficients_X_smul R C y q s _)

set_option maxHeartbeats 800000 in
-- Comparing the scalar actions through the quotient requires additional normalization.
theorem finiteZero_X_smul (s : ℕ)
    (w : LogForms R C[X] (fun i => Polynomial.C (y i)) 0) :
    finiteZero R C y (s + 1) (Submodule.Quotient.mk ((X : C[X]) • w)) =
      Fin.cons 0 (finiteZero R C y s (Submodule.Quotient.mk w)) := by
  rw [finiteZero_mk, map_smul]
  exact tensorCoefficients_X_smul R C y 0 s _

end Projective.CommonResidue.LogPolynomialCoordinates
