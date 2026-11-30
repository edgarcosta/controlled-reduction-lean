import PoleReduction.DifferentialForms.PolynomialCoefficientExteriorJets
import PoleReduction.DifferentialForms.PolynomialModuleCompletion

/-!
# Coefficient sequences for actual completed exterior coefficient modules

The coefficient modules in the normal-first polynomial exterior splitting
are tensor products with the coefficient-ring exterior powers.  Their
actual parameter-adic completions therefore consist of arbitrary sequences
of coefficient forms, without a freeness or finiteness assumption.  These
coordinates apply in every exterior degree and include order-zero jets.
-/

noncomputable section

open scoped Pointwise TensorProduct
open Polynomial KaehlerDifferential

namespace Projective.PolynomialCoefficientSequences

variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]

/-- Exterior coefficient forms over the divisor coefficient ring. -/
abbrev BaseForms (q : ℕ) := ⋀[B]^q Ω[B⁄R]

/-- The finite coefficient jet is the prescribed finite tuple of base forms. -/
def finiteEquiv (q m : ℕ) :
    PolynomialCoefficientExterior.CoefficientJet R B q m ≃ₗ[B]
      (Fin m → BaseForms R B q) :=
  PolynomialModuleCoordinates.tensorJetEquiv B (BaseForms R B q) m

@[simp]
theorem finiteEquiv_mk_tmul (q m : ℕ) (p : B[X]) (w : BaseForms R B q) (i : Fin m) :
    finiteEquiv R B q m (Submodule.Quotient.mk (p ⊗ₜ[B] w)) i = p.coeff i.val • w :=
  PolynomialModuleCoordinates.tensorJetEquiv_tmul B (BaseForms R B q) m p w i

/-- Finite coefficient reconstruction is the actual finite tensor sum. -/
theorem finiteEquiv_symm_apply (q m : ℕ) (c : Fin m → BaseForms R B q) :
    (finiteEquiv R B q m).symm c =
      Submodule.Quotient.mk (∑ i : Fin m, (X ^ i.val : B[X]) ⊗ₜ[B] c i) :=
  PolynomialModuleCoordinates.tensorJetEquiv_symm_apply B (BaseForms R B q) m c

theorem finiteEquiv_truncate (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (x : PolynomialCoefficientExterior.CoefficientJet R B q n) (i : Fin m) :
    finiteEquiv R B q m
        (AdicCompletion.transitionMap (PolynomialCotangent.parameterIdeal B)
          (PolynomialCoefficientExterior.CoefficientForms R B q) h x) i =
      finiteEquiv R B q n x ⟨i.val, lt_of_lt_of_le i.isLt h⟩ :=
  PolynomialModuleCoordinates.tensorJetEquiv_truncate B (BaseForms R B q) h x i

/-- The actual completed coefficient module is the module of all coefficient sequences. -/
def completedEquiv (q : ℕ) :
    PolynomialCoefficientExterior.CompletedCoefficientForms R B q ≃ₗ[B]
      (ℕ → BaseForms R B q) :=
  PolynomialModuleCoordinates.completedTensorEquiv B (BaseForms R B q)

/-- Actual finite evaluation gives the corresponding finite coefficient prefix. -/
theorem completedEquiv_eval (q m : ℕ)
    (x : PolynomialCoefficientExterior.CompletedCoefficientForms R B q) :
    finiteEquiv R B q m
        (AdicCompletion.eval (PolynomialCotangent.parameterIdeal B)
          (PolynomialCoefficientExterior.CoefficientForms R B q) m x) =
      fun i => completedEquiv R B q x i.val :=
  PolynomialModuleCoordinates.completedTensorEquiv_eval B (BaseForms R B q) m x

/-- Every sequence is reconstructed by compatible finite sums of coefficient forms. -/
theorem completedEquiv_symm_eval (q m : ℕ) (c : ℕ → BaseForms R B q) :
    AdicCompletion.eval (PolynomialCotangent.parameterIdeal B)
        (PolynomialCoefficientExterior.CoefficientForms R B q) m
        ((completedEquiv R B q).symm c) =
      Submodule.Quotient.mk
        (∑ i : Fin m, (X ^ i.val : B[X]) ⊗ₜ[B] c i.val) :=
  PolynomialModuleCoordinates.completedTensorEquiv_symm_eval B (BaseForms R B q) m c

@[simp]
theorem completedEquiv_of_tmul (q : ℕ) (p : B[X]) (w : BaseForms R B q) (n : ℕ) :
    completedEquiv R B q
        (AdicCompletion.of (PolynomialCotangent.parameterIdeal B)
          (PolynomialCoefficientExterior.CoefficientForms R B q) (p ⊗ₜ[B] w)) n =
      p.coeff n • w :=
  PolynomialModuleCoordinates.completedTensorEquiv_of_tmul B (BaseForms R B q) p w n

/-- The actual completed coefficient-form adic filtration is coefficient vanishing. -/
theorem mem_idealPower_iff (q m : ℕ)
    (x : PolynomialCoefficientExterior.CompletedCoefficientForms R B q) :
    x ∈ (PolynomialCotangent.parameterIdeal B) ^ m •
        (⊤ : Submodule B[X]
          (PolynomialCoefficientExterior.CompletedCoefficientForms R B q)) ↔
      ∀ n < m, completedEquiv R B q x n = 0 :=
  PolynomialModuleCoordinates.mem_completedTensor_idealPower_iff B (BaseForms R B q) m x

end Projective.PolynomialCoefficientSequences
