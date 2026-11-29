import PoleReduction.Projective.TensorStandardIntersectionGeometry
import PoleReduction.Projective.LogarithmicFunctionRegularity

/-!
# Regularity of the terminal function on an actual intersection

Every generic-fiber function whose differential is logarithmic is regular
on the ambient standard intersection. The finite Laurent coefficient
argument is specialized to the actual tensor ambient and complement rings.
Smoothness, equation regularity, and injectivity of regular forms are
derived from the original projective hypersurface hypotheses.

The function has zero principal part, hence contributes no residue at the
terminal Cech degree. There is no primitive in negative exterior degree.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true

open AlgebraicGeometry
open scoped TensorProduct

namespace Projective.Hypersurface

open DifferentialForms LogarithmicPrincipalParts LogarithmicLocalizedForms

universe u
variable (R K : Type u) [CommRing R] [Field K] [Algebra R K] (n : Nat)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] LocalParameterBaseChange.complementAlgebra
  LocalParameterBaseChange.complementScalarTower
  LocalParameterBaseChange.divisorAlgebra LocalParameterBaseChange.divisorScalarTower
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
  (I : StandardIntersectionIndex n)

local notation "P" => StandardIntersectionRing R n I.val
local notation "PK" => TensorStandardIntersectionRing R K n I
local notation "AK" => TensorStandardComplementIntersectionRing R K n f hf I
local notation "t" => standardIntersectionEquation R n f hf I
local notation "tK" => algebraMap P PK t
local notation "fK" => MvPolynomial.map (algebraMap R K) (standardIntersectionPolynomial R n I)
local notation "gK" => MvPolynomial.map (algebraMap R K)
  (standardComplementIntersectionPolynomial R n f hf I)

variable [IsDomain R] [Module.Flat R K] (hf0 : f ≠ 0)
  [Smooth (divisorToBase R n f hf)] [CharZero K]

attribute [local instance] standardIntersectionTensorDivisor_formallySmooth

include hf0 in
/-- A function with logarithmic derivative is regular on the actual generic intersection. -/
theorem standardIntersectionTensorFunction_regular_of_logarithmic_differential
    (x : Forms K AK 0)
    (hd : standardIntersectionTensorExteriorDerivative R K n f hf I 0 x ∈
      standardIntersectionTensorLogarithmicForms R K n f hf I 1) :
    x ∈ regularLocalizedForms K PK AK 0 := by
  have := standardIntersectionTensorDivisor_formallySmooth R K n f hf I
  exact LogarithmicFunctionRegularity.regular_of_logarithmic_differential
    K PK AK fK gK tK
    (standardIntersectionTensorEquation_mul_injective R K n f hf I hf0)
    (standardIntersectionTensorRegularFormMap_injective R K n f hf I hf0) x hd

include hf0 in
/-- The terminal component is an actual ambient regular function after coefficient extension. -/
theorem standardIntersectionTensorFunction_exists_regular_representative
    (x : Forms K AK 0)
    (hd : standardIntersectionTensorExteriorDerivative R K n f hf I 0 x ∈
      standardIntersectionTensorLogarithmicForms R K n f hf I 1) :
    ∃ y : Forms K PK 0, formMap K PK AK 0 y = x :=
  standardIntersectionTensorFunction_regular_of_logarithmic_differential
    R K n f hf I hf0 x hd

include hf0 in
/-- The regular terminal function belongs to the degree-zero logarithmic module. -/
theorem standardIntersectionTensorFunction_logarithmic_of_logarithmic_differential
    (x : Forms K AK 0)
    (hd : standardIntersectionTensorExteriorDerivative R K n f hf I 0 x ∈
      standardIntersectionTensorLogarithmicForms R K n f hf I 1) :
    x ∈ standardIntersectionTensorLogarithmicForms R K n f hf I 0 := by
  change x ∈ logarithmicForms K PK AK tK 0
  rw [logarithmicForms_zero]
  exact standardIntersectionTensorFunction_regular_of_logarithmic_differential
    R K n f hf I hf0 x hd

include hf0 in
/-- The terminal function has zero actual principal part and no residue contribution. -/
theorem standardIntersectionTensorFunction_principalPart_eq_zero
    (x : Forms K AK 0)
    (hd : standardIntersectionTensorExteriorDerivative R K n f hf I 0 x ∈
      standardIntersectionTensorLogarithmicForms R K n f hf I 1) :
    (regularLocalizedForms K PK AK 0).mkQ x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr
    (standardIntersectionTensorFunction_regular_of_logarithmic_differential
      R K n f hf I hf0 x hd)

end Projective.Hypersurface
