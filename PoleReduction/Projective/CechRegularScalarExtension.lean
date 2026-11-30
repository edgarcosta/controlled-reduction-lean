import PoleReduction.Projective.AmbientStandardCechInclusion
import PoleReduction.Projective.TensorAmbientStandardCechInclusion
import PoleReduction.Projective.AmbientStandardCechScalarExtension
import PoleReduction.Projective.IntegralStandardCechScalarExtension

/-!
# Actual regular Cech cochains and coefficient extension

The original ambient-to-complement inclusions form a commuting square with
coefficient extension. Componentwise regularity is the image of the actual
ambient complex, so it is stable under the signed total differential.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct

namespace Projective.Hypersurface

open DifferentialForms LogarithmicPrincipalParts LogarithmicLocalizedForms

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

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

/-- The actual ambient inclusion commutes with coefficient extension in each bidegree. -/
theorem ambientStandardCechToComplement_toGeneric (a q : Nat)
    (x : AmbientStandardCechForms R n a q) :
    integralStandardCechToGeneric R K n f hf a q
        (ambientStandardCechToComplement R n f hf a q x) =
      tensorAmbientStandardCechToComplement R K n f hf a q
        (ambientStandardCechToGeneric R K n a q x) := by
  funext I
  exact relativeFormMap_regular R K (StandardIntersectionRing R n I.val.val)
    (StandardComplementIntersectionRing R n f hf I.val)
    (TensorStandardIntersectionRing R K n I.val)
    (TensorStandardComplementIntersectionRing R K n f hf I.val)
    (LocalParameterBaseChange.complement_commutes R K
      (StandardIntersectionRing R n I.val.val)
      (StandardComplementIntersectionRing R n f hf I.val)) q (x I)

/-- The same commuting square on the entire actual total diagonal. -/
theorem ambientStandardCechTotalToComplement_toGeneric (a q : Nat)
    (x : AmbientStandardCechTotalForms R n a q) :
    integralStandardCechTotalToGeneric R K n f hf a q
        (ambientStandardCechTotalToComplement R n f hf a q x) =
      tensorAmbientStandardCechTotalToComplement R K n f hf a q
        (ambientStandardCechTotalToGeneric R K n a q x) := by
  induction q generalizing a with
  | zero => exact ambientStandardCechToComplement_toGeneric R K n f hf a 0 x
  | succ q ih =>
      exact Prod.ext (ambientStandardCechToComplement_toGeneric R K n f hf a (q + 1) x.1)
        (ih (a + 1) x.2)

/-- Componentwise regular generic cochains form the actual ambient image submodule. -/
def standardCechTotalRegularForms (a q : Nat) :
    Submodule K (StandardCechTotalForms R K n f hf a q) :=
  LinearMap.range (tensorAmbientStandardCechTotalToComplement R K n f hf a q)

/-- Membership in the ambient image is exactly the existing componentwise condition. -/
theorem mem_standardCechTotalRegularForms (a q : Nat)
    (x : StandardCechTotalForms R K n f hf a q) :
    x ∈ standardCechTotalRegularForms R K n f hf a q ↔
      StandardCechTotalRegular R K n f hf a q x :=
  tensorAmbientStandardCechTotalToComplement_range R K n f hf a q x

/-- The signed total derivative of a generic regular cochain is regular. -/
theorem standardCechTotalRegular_differential (a q : Nat)
    (x : StandardCechTotalForms R K n f hf a q)
    (hx : StandardCechTotalRegular R K n f hf a q x) :
    StandardCechTotalRegular R K n f hf a (q + 1)
      (standardCechTotalDifferential R K n f hf a q x) := by
  obtain ⟨y, rfl⟩ := (tensorAmbientStandardCechTotalToComplement_range
    R K n f hf a q x).mpr hx
  apply (tensorAmbientStandardCechTotalToComplement_range R K n f hf a (q + 1) _).mp
  exact ⟨tensorAmbientStandardCechTotalDifferential R K n a q y,
    tensorAmbientStandardCechTotalToComplement_differential R K n f hf a q y⟩

/-- An integral regular total cochain remains regular on the generic fiber. -/
theorem integralStandardCechTotalRegular_toGeneric (a q : Nat)
    (x : IntegralStandardCechTotalForms R n f hf a q)
    (hx : IntegralStandardCechTotalRegular R n f hf a q x) :
    StandardCechTotalRegular R K n f hf a q
      (integralStandardCechTotalToGeneric R K n f hf a q x) := by
  obtain ⟨y, rfl⟩ := (ambientStandardCechTotalToComplement_range R n f hf a q x).mpr hx
  apply (tensorAmbientStandardCechTotalToComplement_range R K n f hf a q _).mp
  exact ⟨ambientStandardCechTotalToGeneric R K n a q y,
    (ambientStandardCechTotalToComplement_toGeneric R K n f hf a q y).symm⟩

end Projective.Hypersurface
