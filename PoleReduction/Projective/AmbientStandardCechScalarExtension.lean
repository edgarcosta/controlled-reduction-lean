import PoleReduction.Projective.AmbientStandardCechTotalComplex
import PoleReduction.Projective.TensorAmbientStandardCechTotalComplex
import PoleReduction.Projective.FormsScalarExtensionDifferential
import PoleReduction.Projective.RelativeFormCoefficientAction

/-!
# Coefficient extension of the actual integral ambient complex

The maps apply the existing relative form map componentwise. Their source
is the original integral Cech complex and their target is the literal coefficient-extended
ambient total complex. Coefficients, restrictions and both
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



/-- Ambient restriction and coefficient extension form the actual commuting square. -/
theorem tensorAmbientStandardIntersection_relativeFormMap
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    formMapOfHom K (TensorStandardIntersectionRing R K n I)
        (TensorStandardIntersectionRing R K n J)
        (tensorStandardIntersectionMap R K n hIJ) q
        (relativeFormMap R K (StandardIntersectionRing R n I.val)
          (TensorStandardIntersectionRing R K n I) q w) =
      relativeFormMap R K (StandardIntersectionRing R n J.val)
        (TensorStandardIntersectionRing R K n J) q
        (formMapOfHom R (StandardIntersectionRing R n I.val)
          (StandardIntersectionRing R n J.val) (standardIntersectionMap R n hIJ) q w) :=
  relativeFormMap_naturality R K (StandardIntersectionRing R n I.val)
    (TensorStandardIntersectionRing R K n I) (StandardIntersectionRing R n J.val)
    (TensorStandardIntersectionRing R K n J) (standardIntersectionMap R n hIJ)
    (tensorStandardIntersectionMap R K n hIJ)
    (tensorStandardIntersectionMap_includeRight R K n hIJ) q w

/-- Coefficient extension on the actual integral ambient cochains. -/
def ambientStandardCechToGeneric (a q : Nat) :
    AmbientStandardCechForms R n a q →+ TensorAmbientStandardCechForms R K n a q where
  toFun x I := relativeFormMap R K (StandardIntersectionRing R n I.val.val)
    (TensorStandardIntersectionRing R K n I.val) q (x I)
  map_zero' := by funext I; exact map_zero _
  map_add' x y := by funext I; exact map_add _ _ _

@[simp]
theorem ambientStandardCechToGeneric_apply (a q : Nat)
    (x : AmbientStandardCechForms R n a q) (I : StandardCechIndex n a) :
    ambientStandardCechToGeneric R K n a q x I =
      relativeFormMap R K (StandardIntersectionRing R n I.val.val)
        (TensorStandardIntersectionRing R K n I.val) q (x I) := rfl

/-- The scalar compatibility records the original and generic coefficient actions. -/
theorem ambientStandardCechToGeneric_smul (a q : Nat) (r : R)
    (x : AmbientStandardCechForms R n a q) :
    ambientStandardCechToGeneric R K n a q (r • x) =
      algebraMap R K r • ambientStandardCechToGeneric R K n a q x := by
  funext I
  exact relativeFormMap_coefficient_smul R K (StandardIntersectionRing R n I.val.val)
    (TensorStandardIntersectionRing R K n I.val) q r (x I)

set_option maxHeartbeats 1000000 in
-- Normalize the actual coefficient actions and dependent restriction maps on every face.
/-- Alternating restriction commutes with actual coefficient extension. -/
theorem ambientStandardCechToGeneric_delta (a q : Nat)
    (x : AmbientStandardCechForms R n a q) :
    ambientStandardCechToGeneric R K n (a + 1) q
        (ambientStandardCechDelta R n a q x) =
      tensorAmbientStandardCechDelta R K n a q
        (ambientStandardCechToGeneric R K n a q x) := by
  funext I
  simp only [ambientStandardCechToGeneric_apply, ambientStandardCechDelta_apply,
    tensorAmbientStandardCechDelta_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [relativeFormMap_coefficient_smul, map_pow, map_neg, map_one]
  exact congrArg ((-1 : K) ^ I.rank i • ·)
    (tensorAmbientStandardIntersection_relativeFormMap R K n
      (I.face_subset i) q (x (I.face i))).symm

/-- Exterior differentiation commutes with actual coefficient extension. -/
theorem ambientStandardCechToGeneric_derivative (a q : Nat)
    (x : AmbientStandardCechForms R n a q) :
    ambientStandardCechToGeneric R K n a (q + 1)
        (ambientStandardCechExteriorDerivative R n a q x) =
      tensorAmbientStandardCechExteriorDerivative R K n a q
        (ambientStandardCechToGeneric R K n a q x) := by
  funext I
  exact relativeFormMap_exteriorDerivative R K
    (StandardIntersectionRing R n I.val.val)
    (TensorStandardIntersectionRing R K n I.val)
    (standardIntersectionPolynomial R n I.val)
    (MvPolynomial.map (algebraMap R K)
      (standardIntersectionPolynomial R n I.val)) q (x I)

/-- Coefficient extension of the actual finite total diagonal. -/
def ambientStandardCechTotalToGeneric (a q : Nat) :
    AmbientStandardCechTotalForms R n a q →+ TensorAmbientStandardCechTotalForms R K n a q :=
  match q with
  | 0 => ambientStandardCechToGeneric R K n a 0
  | q + 1 => (ambientStandardCechToGeneric R K n a (q + 1)).prodMap
      (ambientStandardCechTotalToGeneric (a + 1) q)

@[simp]
theorem ambientStandardCechTotalToGeneric_zero (a : Nat)
    (x : AmbientStandardCechTotalForms R n a 0) :
    ambientStandardCechTotalToGeneric R K n a 0 x =
      ambientStandardCechToGeneric R K n a 0 x := rfl

@[simp]
theorem ambientStandardCechTotalToGeneric_succ (a q : Nat)
    (x : AmbientStandardCechTotalForms R n a (q + 1)) :
    ambientStandardCechTotalToGeneric R K n a (q + 1) x =
      (ambientStandardCechToGeneric R K n a (q + 1) x.1,
        ambientStandardCechTotalToGeneric R K n (a + 1) q x.2) := rfl

/-- Coefficient extension retains every scalar on the entire total diagonal. -/
theorem ambientStandardCechTotalToGeneric_smul (a q : Nat) (r : R)
    (x : AmbientStandardCechTotalForms R n a q) :
    ambientStandardCechTotalToGeneric R K n a q (r • x) =
      algebraMap R K r • ambientStandardCechTotalToGeneric R K n a q x := by
  induction q generalizing a with
  | zero => exact ambientStandardCechToGeneric_smul R K n a 0 r x
  | succ q ih =>
      exact Prod.ext (ambientStandardCechToGeneric_smul R K n a (q + 1) r x.1)
        (ih (a + 1) x.2)

@[simp]
theorem ambientStandardCechTotalToGeneric_head (a q : Nat)
    (x : AmbientStandardCechForms R n a q) :
    ambientStandardCechTotalToGeneric R K n a q
        (ambientStandardCechTotalHead R n a q x) =
      tensorAmbientStandardCechTotalHead R K n a q
        (ambientStandardCechToGeneric R K n a q x) := by
  cases q with
  | zero => rfl
  | succ q =>
      change (ambientStandardCechToGeneric R K n a (q + 1) x,
        ambientStandardCechTotalToGeneric R K n (a + 1) q 0) =
          (ambientStandardCechToGeneric R K n a (q + 1) x, 0)
      rw [map_zero]

/-- The actual integral and generic total differentials commute with coefficient extension. -/
theorem ambientStandardCechTotalToGeneric_differential (a q : Nat)
    (x : AmbientStandardCechTotalForms R n a q) :
    ambientStandardCechTotalToGeneric R K n a (q + 1)
        (ambientStandardCechTotalDifferential R n a q x) =
      tensorAmbientStandardCechTotalDifferential R K n a q
        (ambientStandardCechTotalToGeneric R K n a q x) := by
  induction q generalizing a with
  | zero =>
      change (ambientStandardCechToGeneric R K n a 1
          ((-1 : R) ^ a • ambientStandardCechExteriorDerivative R n a 0 x),
        ambientStandardCechToGeneric R K n (a + 1) 0
          (ambientStandardCechDelta R n a 0 x)) = _
      rw [ambientStandardCechToGeneric_smul, ambientStandardCechToGeneric_derivative,
        ambientStandardCechToGeneric_delta, map_pow, map_neg, map_one]
      rfl
  | succ q ih =>
      change (ambientStandardCechToGeneric R K n a (q + 2)
          ((-1 : R) ^ a • ambientStandardCechExteriorDerivative R n a (q + 1) x.1),
        ambientStandardCechTotalToGeneric R K n (a + 1) (q + 1)
          (ambientStandardCechTotalHead R n (a + 1) (q + 1)
            (ambientStandardCechDelta R n a (q + 1) x.1) +
              ambientStandardCechTotalDifferential R n (a + 1) q x.2)) = _
      rw [ambientStandardCechToGeneric_smul, ambientStandardCechToGeneric_derivative,
        map_add, ambientStandardCechTotalToGeneric_head, ambientStandardCechToGeneric_delta,
        ih, map_pow, map_neg, map_one]
      rfl

end Projective.Hypersurface
