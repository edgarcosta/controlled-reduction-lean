import PoleReduction.Projective.IntegralStandardCechScalarExtension
import PoleReduction.Projective.FormsScalarExtension
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Actual affine complement Cech forms commute with coefficient extension

The finite product of original intersection form modules commutes with
extension of the base ring. On pure tensors the equivalence is exactly
the existing componentwise relative form map, and it preserves the
original alternating restrictions and exterior differential.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

open scoped TensorProduct

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R K : Type u) [CommRing R] [Field K] [Algebra R K] (n : Nat)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] LocalParameterBaseChange.complementAlgebra
  LocalParameterBaseChange.complementScalarTower
  TensorPrincipalPartBaseChange.complementBaseScalarTower
  TensorPrincipalPartBaseChange.tensorComplementIsLocalization
  TensorPrincipalPartBaseChange.tensorComplementMapIsLocalization
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] principalPartBaseChangeFormTower
  principalPartBaseChangeCoefficientTower principalPartBaseChangeIntermediateTower
  principalPartBaseChangeRelativeTower deRhamStandardIntersectionCoefficientSMul
attribute [local instance] LocalizedPresentationBaseChange.polynomialAlgebra
  LocalizedPresentationBaseChange.polynomialScalarTower
  LocalizedPresentationBaseChange.isLocalization

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

/-- Scalar extension of the actual complement intersection-form product. -/
def integralStandardCechFormsBaseChangeEquiv (a q : Nat) :
    K ⊗[R] IntegralStandardCechForms R n f hf a q ≃ₗ[K]
      StandardCechForms R K n f hf a q := by
  classical
  exact (TensorProduct.piRight R K K
    (fun I : StandardCechIndex n a =>
      Forms R (StandardComplementIntersectionRing R n f hf I.val) q)).trans
    (LinearEquiv.piCongrRight fun I : StandardCechIndex n a =>
      formsBaseChangeEquiv R K (StandardComplementIntersectionRing R n f hf I.val)
        (TensorStandardComplementIntersectionRing R K n f hf I.val) q)

/-- The component comparison retains the actual relative form map. -/
theorem integralStandardCechFormsBaseChangeEquiv_tmul (a q : Nat) (c : K)
    (x : IntegralStandardCechForms R n f hf a q) (I : StandardCechIndex n a) :
    integralStandardCechFormsBaseChangeEquiv R K n f hf a q (c ⊗ₜ[R] x) I =
      c • relativeFormMap R K (StandardComplementIntersectionRing R n f hf I.val)
        (TensorStandardComplementIntersectionRing R K n f hf I.val) q (x I) := by
  change formsBaseChangeEquiv R K (StandardComplementIntersectionRing R n f hf I.val)
    (TensorStandardComplementIntersectionRing R K n f hf I.val) q (c ⊗ₜ[R] x I) = _
  exact formsBaseChangeEquiv_tmul R K _ _ q c (x I)

/-- The finite-product comparison extends the existing Cech coefficient map. -/
theorem integralStandardCechFormsBaseChangeEquiv_tmul_cochain (a q : Nat) (c : K)
    (x : IntegralStandardCechForms R n f hf a q) :
    integralStandardCechFormsBaseChangeEquiv R K n f hf a q (c ⊗ₜ[R] x) =
      c • integralStandardCechToGeneric R K n f hf a q x := by
  exact funext fun I => integralStandardCechFormsBaseChangeEquiv_tmul R K n f hf a q c x I

/-- Alternating restriction agrees under actual form-module base change. -/
theorem integralStandardCechFormsBaseChangeEquiv_delta (a q : Nat)
    (x : K ⊗[R] IntegralStandardCechForms R n f hf a q) :
    integralStandardCechFormsBaseChangeEquiv R K n f hf (a + 1) q
        ((integralStandardCechDelta R n f hf a q).baseChange K x) =
      standardCechDelta R K n f hf a q
        (integralStandardCechFormsBaseChangeEquiv R K n f hf a q x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c x =>
      rw [LinearMap.baseChange_tmul, integralStandardCechFormsBaseChangeEquiv_tmul_cochain,
        integralStandardCechFormsBaseChangeEquiv_tmul_cochain, map_smul,
        integralStandardCechToGeneric_delta]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Exterior differentiation agrees under actual form-module base change. -/
theorem integralStandardCechFormsBaseChangeEquiv_derivative (a q : Nat)
    (x : K ⊗[R] IntegralStandardCechForms R n f hf a q) :
    integralStandardCechFormsBaseChangeEquiv R K n f hf a (q + 1)
        ((integralStandardCechExteriorDerivative R n f hf a q).baseChange K x) =
      standardCechExteriorDerivative R K n f hf a q
        (integralStandardCechFormsBaseChangeEquiv R K n f hf a q x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c x =>
      rw [LinearMap.baseChange_tmul, integralStandardCechFormsBaseChangeEquiv_tmul_cochain,
        integralStandardCechFormsBaseChangeEquiv_tmul_cochain, map_smul,
        integralStandardCechToGeneric_derivative]
  | add x y hx hy => simp only [map_add, hx, hy]

end Projective.Hypersurface
