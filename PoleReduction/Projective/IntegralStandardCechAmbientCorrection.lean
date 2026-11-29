import PoleReduction.Projective.CechRegularScalarExtension
import PoleReduction.Projective.IntegralStandardCechPoleBounds

/-!
# Subtracting an actual integral ambient primitive

An integral ambient cochain is logarithmic after restriction to the
complement. Subtracting a specified ambient primitive therefore preserves
integral logarithmicity and kills the specified total obstruction. These
identities do not assert existence of the ambient primitive.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

namespace Projective.Hypersurface

open DifferentialForms LogarithmicPrincipalParts LogarithmicLocalizedForms

universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul
variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

/-- Actual regular integral cochains belong to the integral logarithmic subcomplex. -/
theorem integralStandardCechTotalRegular_logarithmic (a q : Nat)
    (x : IntegralStandardCechTotalForms R n f hf a q)
    (hx : IntegralStandardCechTotalRegular R n f hf a q x) :
    IntegralStandardCechTotalLogarithmic R n f hf a q x := by
  induction q generalizing a with
  | zero =>
      intro I
      exact regularLocalizedForms_le_logarithmicForms R
        (StandardIntersectionRing R n I.val.val)
        (StandardComplementIntersectionRing R n f hf I.val)
        (standardIntersectionEquation R n f hf I.val) 0 (hx I)
  | succ q ih =>
      refine ⟨fun I => ?_, ih (a + 1) x.2 hx.2⟩
      exact regularLocalizedForms_le_logarithmicForms R
        (StandardIntersectionRing R n I.val.val)
        (StandardComplementIntersectionRing R n f hf I.val)
        (standardIntersectionEquation R n f hf I.val) (q + 1) (hx.1 I)

/-- Subtracting an actual integral ambient cochain preserves integral logarithmicity. -/
theorem integralStandardCechSubtractAmbient_logarithmic (a q : Nat)
    (lambda : IntegralStandardCechTotalForms R n f hf a q)
    (hlambda : IntegralStandardCechTotalLogarithmic R n f hf a q lambda)
    (w : AmbientStandardCechTotalForms R n a q) :
    IntegralStandardCechTotalLogarithmic R n f hf a q
      (lambda - ambientStandardCechTotalToComplement R n f hf a q w) := by
  apply Submodule.sub_mem _ hlambda
  apply integralStandardCechTotalRegular_logarithmic R n f hf a q
  exact (ambientStandardCechTotalToComplement_range R n f hf a q _).mp ⟨w, rfl⟩

/-- A specified integral ambient primitive removes its actual total obstruction. -/
theorem integralStandardCechSubtractAmbientPrimitive_closed (a q : Nat)
    (lambda : IntegralStandardCechTotalForms R n f hf a q)
    (w : AmbientStandardCechTotalForms R n a q)
    (hw : ambientStandardCechTotalToComplement R n f hf a (q + 1)
        (ambientStandardCechTotalDifferential R n a q w) =
      integralStandardCechTotalDifferential R n f hf a q lambda) :
    integralStandardCechTotalDifferential R n f hf a q
      (lambda - ambientStandardCechTotalToComplement R n f hf a q w) = 0 := by
  rw [map_sub, ← ambientStandardCechTotalToComplement_differential, hw, sub_self]

variable (K : Type u) [Field K] [Algebra R K]

/-- Subtraction has the same actual ambient generic difference on the whole diagonal. -/
theorem integralStandardCechSubtractAmbient_toGeneric (a q : Nat) (s : K)
    (rho : StandardCechTotalForms R K n f hf a q)
    (lambda : IntegralStandardCechTotalForms R n f hf a q)
    (phi : TensorAmbientStandardCechTotalForms R K n a q)
    (hphi : tensorAmbientStandardCechTotalToComplement R K n f hf a q phi =
      integralStandardCechTotalToGeneric R K n f hf a q lambda - s • rho)
    (w : AmbientStandardCechTotalForms R n a q) :
    tensorAmbientStandardCechTotalToComplement R K n f hf a q
        (phi - ambientStandardCechTotalToGeneric R K n a q w) =
      integralStandardCechTotalToGeneric R K n f hf a q
        (lambda - ambientStandardCechTotalToComplement R n f hf a q w) - s • rho := by
  rw [map_sub, map_sub, hphi, ← ambientStandardCechTotalToComplement_toGeneric]
  abel

/-- After subtracting the specified integral primitive, the generic ambient difference is closed. -/
theorem ambientStandardCechSubtractPrimitive_closed (a q : Nat)
    (z : AmbientStandardCechTotalForms R n a (q + 1))
    (phi : TensorAmbientStandardCechTotalForms R K n a q)
    (hphi : ambientStandardCechTotalToGeneric R K n a (q + 1) z =
      tensorAmbientStandardCechTotalDifferential R K n a q phi)
    (w : AmbientStandardCechTotalForms R n a q)
    (hw : ambientStandardCechTotalDifferential R n a q w = z) :
    tensorAmbientStandardCechTotalDifferential R K n a q
      (phi - ambientStandardCechTotalToGeneric R K n a q w) = 0 := by
  rw [map_sub, ← ambientStandardCechTotalToGeneric_differential, hw, hphi, sub_self]

end Projective.Hypersurface
