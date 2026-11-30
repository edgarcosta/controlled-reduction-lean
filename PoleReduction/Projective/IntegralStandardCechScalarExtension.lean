import PoleReduction.Projective.IntegralStandardCechTotalComplex
import PoleReduction.Projective.StandardCechTotalComplex
import PoleReduction.Projective.FormsScalarExtensionDifferential
import PoleReduction.Projective.RelativeFormCoefficientAction
import PoleReduction.Projective.FiniteCechCoefficientChange

/-!
# Coefficient extension of the actual integral complement complex

The maps apply the existing relative form map componentwise. Their source
is the original integral Cech complex and their target is the already used
fraction-field total complex. Coefficients, restrictions and both
differentials commute with these actual maps.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct BigOperators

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
attribute [local instance] LocalizedPresentationBaseChange.polynomialAlgebra
  LocalizedPresentationBaseChange.polynomialScalarTower
  LocalizedPresentationBaseChange.isLocalization

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

/-- Coefficient extension on the original integral complement cochains. -/
def integralStandardCechToGeneric (a q : Nat) :
    IntegralStandardCechForms R n f hf a q →+ StandardCechForms R K n f hf a q where
  toFun x I := relativeFormMap R K (StandardComplementIntersectionRing R n f hf I.val)
    (TensorStandardComplementIntersectionRing R K n f hf I.val) q (x I)
  map_zero' := by funext I; exact map_zero _
  map_add' x y := by funext I; exact map_add _ _ _

@[simp]
theorem integralStandardCechToGeneric_apply (a q : Nat)
    (x : IntegralStandardCechForms R n f hf a q) (I : StandardCechIndex n a) :
    integralStandardCechToGeneric R K n f hf a q x I =
      relativeFormMap R K (StandardComplementIntersectionRing R n f hf I.val)
        (TensorStandardComplementIntersectionRing R K n f hf I.val) q (x I) := rfl

/-- The scalar compatibility records the original and generic coefficient actions. -/
theorem integralStandardCechToGeneric_smul (a q : Nat) (r : R)
    (x : IntegralStandardCechForms R n f hf a q) :
    integralStandardCechToGeneric R K n f hf a q (r • x) =
      algebraMap R K r • integralStandardCechToGeneric R K n f hf a q x := by
  funext I
  exact relativeFormMap_coefficient_smul R K
    (StandardComplementIntersectionRing R n f hf I.val)
    (TensorStandardComplementIntersectionRing R K n f hf I.val) q r (x I)

set_option maxHeartbeats 1000000 in
-- Normalize the actual coefficient actions and dependent restriction maps on every face.
/-- Alternating restriction commutes with actual coefficient extension. -/
theorem integralStandardCechToGeneric_delta (a q : Nat)
    (x : IntegralStandardCechForms R n f hf a q) :
    integralStandardCechToGeneric R K n f hf (a + 1) q
        (integralStandardCechDelta R n f hf a q x) =
      standardCechDelta R K n f hf a q
        (integralStandardCechToGeneric R K n f hf a q x) := by
  exact FiniteOrderedCech.coefficientChange_delta R K
    (fun I => Forms R (StandardComplementIntersectionRing R n f hf I) q)
    (fun I => Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q)
    (fun hIJ => integralStandardCechRestriction R n f hf q hIJ)
    (fun hIJ => standardCechRestriction R K n f hf q hIJ)
    (fun I => (relativeFormMap R K (StandardComplementIntersectionRing R n f hf I)
      (TensorStandardComplementIntersectionRing R K n f hf I) q).toAddMonoidHom)
    (fun hIJ w => tensorStandardComplementIntersectionMap_relativeFormMap R K n f hf
      hIJ q w) a x

/-- Exterior differentiation commutes with actual coefficient extension. -/
theorem integralStandardCechToGeneric_derivative (a q : Nat)
    (x : IntegralStandardCechForms R n f hf a q) :
    integralStandardCechToGeneric R K n f hf a (q + 1)
        (integralStandardCechExteriorDerivative R n f hf a q x) =
      standardCechExteriorDerivative R K n f hf a q
        (integralStandardCechToGeneric R K n f hf a q x) := by
  funext I
  exact relativeFormMap_exteriorDerivative R K
    (StandardComplementIntersectionRing R n f hf I.val)
    (TensorStandardComplementIntersectionRing R K n f hf I.val)
    (standardComplementIntersectionPolynomial R n f hf I.val)
    (MvPolynomial.map (algebraMap R K)
      (standardComplementIntersectionPolynomial R n f hf I.val)) q (x I)

/-- Coefficient extension of the actual finite total diagonal. -/
def integralStandardCechTotalToGeneric (a q : Nat) :
    IntegralStandardCechTotalForms R n f hf a q →+ StandardCechTotalForms R K n f hf a q :=
  match q with
  | 0 => integralStandardCechToGeneric R K n f hf a 0
  | q + 1 => (integralStandardCechToGeneric R K n f hf a (q + 1)).prodMap
      (integralStandardCechTotalToGeneric (a + 1) q)

@[simp]
theorem integralStandardCechTotalToGeneric_zero (a : Nat)
    (x : IntegralStandardCechTotalForms R n f hf a 0) :
    integralStandardCechTotalToGeneric R K n f hf a 0 x =
      integralStandardCechToGeneric R K n f hf a 0 x := rfl

@[simp]
theorem integralStandardCechTotalToGeneric_succ (a q : Nat)
    (x : IntegralStandardCechTotalForms R n f hf a (q + 1)) :
    integralStandardCechTotalToGeneric R K n f hf a (q + 1) x =
      (integralStandardCechToGeneric R K n f hf a (q + 1) x.1,
        integralStandardCechTotalToGeneric R K n f hf (a + 1) q x.2) := rfl

/-- Coefficient extension retains every scalar on the entire total diagonal. -/
theorem integralStandardCechTotalToGeneric_smul (a q : Nat) (r : R)
    (x : IntegralStandardCechTotalForms R n f hf a q) :
    integralStandardCechTotalToGeneric R K n f hf a q (r • x) =
      algebraMap R K r • integralStandardCechTotalToGeneric R K n f hf a q x := by
  induction q generalizing a with
  | zero => exact integralStandardCechToGeneric_smul R K n f hf a 0 r x
  | succ q ih =>
      exact Prod.ext (integralStandardCechToGeneric_smul R K n f hf a (q + 1) r x.1)
        (ih (a + 1) x.2)

@[simp]
theorem integralStandardCechTotalToGeneric_head (a q : Nat)
    (x : IntegralStandardCechForms R n f hf a q) :
    integralStandardCechTotalToGeneric R K n f hf a q
        (integralStandardCechTotalHead R n f hf a q x) =
      standardCechTotalHead R K n f hf a q
        (integralStandardCechToGeneric R K n f hf a q x) := by
  cases q with
  | zero => rfl
  | succ q =>
      change (integralStandardCechToGeneric R K n f hf a (q + 1) x,
        integralStandardCechTotalToGeneric R K n f hf (a + 1) q 0) =
          (integralStandardCechToGeneric R K n f hf a (q + 1) x, 0)
      rw [map_zero]

/-- The actual integral and generic total differentials commute with coefficient extension. -/
theorem integralStandardCechTotalToGeneric_differential (a q : Nat)
    (x : IntegralStandardCechTotalForms R n f hf a q) :
    integralStandardCechTotalToGeneric R K n f hf a (q + 1)
        (integralStandardCechTotalDifferential R n f hf a q x) =
      standardCechTotalDifferential R K n f hf a q
        (integralStandardCechTotalToGeneric R K n f hf a q x) := by
  induction q generalizing a with
  | zero =>
      change (integralStandardCechToGeneric R K n f hf a 1
          ((-1 : R) ^ a • integralStandardCechExteriorDerivative R n f hf a 0 x),
        integralStandardCechToGeneric R K n f hf (a + 1) 0
          (integralStandardCechDelta R n f hf a 0 x)) = _
      rw [integralStandardCechToGeneric_smul, integralStandardCechToGeneric_derivative,
        integralStandardCechToGeneric_delta, map_pow, map_neg, map_one]
      rfl
  | succ q ih =>
      change (integralStandardCechToGeneric R K n f hf a (q + 2)
          ((-1 : R) ^ a • integralStandardCechExteriorDerivative R n f hf a (q + 1) x.1),
        integralStandardCechTotalToGeneric R K n f hf (a + 1) (q + 1)
          (integralStandardCechTotalHead R n f hf (a + 1) (q + 1)
            (integralStandardCechDelta R n f hf a (q + 1) x.1) +
              integralStandardCechTotalDifferential R n f hf (a + 1) q x.2)) = _
      rw [integralStandardCechToGeneric_smul, integralStandardCechToGeneric_derivative,
        map_add, integralStandardCechTotalToGeneric_head, integralStandardCechToGeneric_delta,
        ih, map_pow, map_neg, map_one]
      rfl

end Projective.Hypersurface
