import PoleReduction.Projective.StandardIntersectionGlobalRestriction
import PoleReduction.Projective.TensorStandardIntersectionRestriction
import PoleReduction.Projective.FormsScalarExtensionDifferential

/-!
# Global integral forms in the actual generic-fiber intersections

The augmented family is the extension of the actual integral restrictions.
Its restrictions agree on every higher intersection, and its top exterior
derivative vanishes by the proved polynomial rank bound.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048

open scoped TensorProduct

namespace Projective.Hypersurface

open DifferentialForms LogarithmicLocalizedForms LogarithmicPrincipalParts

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
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower
attribute [local instance] LocalizedPresentationBaseChange.polynomialAlgebra
  LocalizedPresentationBaseChange.polynomialScalarTower
  LocalizedPresentationBaseChange.isLocalization

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

/-- Extend the integral restriction of a global form to the literal tensor
complement intersection. -/
def standardGlobalFormRestrictionTensor (I : StandardIntersectionIndex n) (q : Nat) :
    Forms R (ComplementRing R n f) q →ₗ[R]
      Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q :=
  (relativeFormMap R K (StandardComplementIntersectionRing R n f hf I)
    (TensorStandardComplementIntersectionRing R K n f hf I) q).comp
      (standardGlobalFormRestriction R n f hf I q)

/-- The generic-fiber restrictions of an integral global form agree under
every actual intersection inclusion. -/
theorem standardGlobalFormRestrictionTensor_natural
    (hd : 0 < d) {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val)
    (q : Nat) (w : Forms R (ComplementRing R n f) q) :
    formMapOfHom K _ _ (tensorStandardComplementIntersectionMap R K n f hf hIJ) q
        (standardGlobalFormRestrictionTensor R K n f hf I q w) =
      standardGlobalFormRestrictionTensor R K n f hf J q w := by
  change formMapOfHom K _ _ (tensorStandardComplementIntersectionMap R K n f hf hIJ) q
      (relativeFormMap R K _ _ q (standardGlobalFormRestriction R n f hf I q w)) =
    relativeFormMap R K _ _ q (standardGlobalFormRestriction R n f hf J q w)
  exact (tensorStandardComplementIntersectionMap_relativeFormMap R K n f hf hIJ q
    (standardGlobalFormRestriction R n f hf I q w)).trans
      (congrArg (relativeFormMap R K (StandardComplementIntersectionRing R n f hf J)
        (TensorStandardComplementIntersectionRing R K n f hf J) q)
        (standardGlobalFormRestriction_natural R n f hf hd hIJ q w))

/-- The actual top-degree exterior differential is zero on every intersection. -/
theorem standardIntersectionTensorExteriorDerivative_top
    (I : StandardIntersectionIndex n)
    (w : Forms K (TensorStandardComplementIntersectionRing R K n f hf I) n) :
    standardIntersectionTensorExteriorDerivative R K n f hf I n w = 0 := by
  exact LinearMap.congr_fun
    (exteriorDerivative_eq_zero_of_card_le K
      (TensorStandardComplementIntersectionRing R K n f hf I)
      (MvPolynomial.map (algebraMap R K)
        (standardComplementIntersectionPolynomial R n f hf I)) n (by simp)) w

/-- Initial global top forms are actual closed local forms, with no assumed
cocycle or logarithmic differential premise. -/
theorem standardGlobalFormRestrictionTensor_top_closed
    (I : StandardIntersectionIndex n) (w : Forms R (ComplementRing R n f) n) :
    standardIntersectionTensorExteriorDerivative R K n f hf I n
      (standardGlobalFormRestrictionTensor R K n f hf I n w) = 0 :=
  standardIntersectionTensorExteriorDerivative_top R K n f hf I _

end Projective.Hypersurface

namespace Projective.Hypersurface

open DifferentialForms LogarithmicLocalizedForms LogarithmicPrincipalParts

universe u
variable (R K : Type u) [CommRing R] [Field K] [Algebra R K] {n d : Nat}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] LocalParameterBaseChange.complementAlgebra
  LocalParameterBaseChange.complementScalarTower
  TensorPrincipalPartBaseChange.complementBaseScalarTower
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] principalPartBaseChangeFormTower
  principalPartBaseChangeCoefficientTower principalPartBaseChangeIntermediateTower
  principalPartBaseChangeRelativeTower deRhamStandardIntersectionCoefficientSMul
attribute [local instance] LocalizedPresentationBaseChange.polynomialAlgebra
  LocalizedPresentationBaseChange.polynomialScalarTower
  LocalizedPresentationBaseChange.isLocalization

/-- The augmentation respects the original global de Rham differential
after extension to the literal generic-fiber intersection. -/
theorem standardGlobalFormRestrictionTensor_derivative
    (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d) (hd : 0 < d)
    (I : StandardIntersectionIndex (n + 1)) (q : Nat)
    (w : Forms R (ComplementRing R (n + 1) f) q) :
    standardGlobalFormRestrictionTensor R K (n + 1) f hf I (q + 1)
        (complementGlobalDerivative R f hf hd q w) =
      standardIntersectionTensorExteriorDerivative R K (n + 1) f hf I q
        (standardGlobalFormRestrictionTensor R K (n + 1) f hf I q w) := by
  change relativeFormMap R K _ _ (q + 1)
      (standardGlobalFormRestriction R (n + 1) f hf I (q + 1)
        (complementGlobalDerivative R f hf hd q w)) = _
  exact (congrArg
    (relativeFormMap R K (StandardComplementIntersectionRing R (n + 1) f hf I)
      (TensorStandardComplementIntersectionRing R K (n + 1) f hf I) (q + 1))
    (standardGlobalFormRestriction_derivative R f hf hd I q w)).trans
      (relativeFormMap_exteriorDerivative R K
        (StandardComplementIntersectionRing R (n + 1) f hf I)
        (TensorStandardComplementIntersectionRing R K (n + 1) f hf I)
        (standardComplementIntersectionPolynomial R (n + 1) f hf I)
        (MvPolynomial.map (algebraMap R K)
          (standardComplementIntersectionPolynomial R (n + 1) f hf I)) q _)

end Projective.Hypersurface
