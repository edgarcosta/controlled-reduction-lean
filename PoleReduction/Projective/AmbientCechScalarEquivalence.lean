import PoleReduction.Projective.AmbientStandardCechScalarExtension
import PoleReduction.Projective.TensorAmbientStandardCechTotalComplex
import PoleReduction.Projective.FormsScalarExtension
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Actual ambient Cech forms commute with coefficient extension

Finite products commute with tensor product. Combining this with the existing
base-change equivalence for actual differential forms identifies every
ambient Cech component and every finite total diagonal after scalar extension.
The pure-tensor formula keeps the original relative form maps explicit.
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
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] principalPartBaseChangeFormTower
  principalPartBaseChangeCoefficientTower principalPartBaseChangeIntermediateTower
  principalPartBaseChangeRelativeTower
attribute [local instance 2100] numeratorCoefficientTower principalPartsIntermediateTower
  deRhamStandardIntersectionCoefficientSMul standardAnchorChartCoefficientSMul
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower
attribute [local instance] LocalizedPresentationBaseChange.polynomialAlgebra
  LocalizedPresentationBaseChange.polynomialScalarTower
  LocalizedPresentationBaseChange.isLocalization

/-- Scalar extension of the actual ambient intersection-form product. -/
def ambientStandardCechFormsBaseChangeEquiv (a q : Nat) :
    K ⊗[R] AmbientStandardCechForms R n a q ≃ₗ[K]
      TensorAmbientStandardCechForms R K n a q := by
  classical
  exact (TensorProduct.piRight R K K
    (fun I : StandardCechIndex n a => Forms R (StandardIntersectionRing R n I.val.val) q)).trans
    (LinearEquiv.piCongrRight fun I : StandardCechIndex n a =>
      formsBaseChangeEquiv R K (StandardIntersectionRing R n I.val.val)
        (TensorStandardIntersectionRing R K n I.val) q)

/-- The component comparison is the original relative form map on every pure tensor. -/
theorem ambientStandardCechFormsBaseChangeEquiv_tmul (a q : Nat) (c : K)
    (x : AmbientStandardCechForms R n a q) (I : StandardCechIndex n a) :
    ambientStandardCechFormsBaseChangeEquiv R K n a q (c ⊗ₜ[R] x) I =
      c • relativeFormMap R K (StandardIntersectionRing R n I.val.val)
        (TensorStandardIntersectionRing R K n I.val) q (x I) := by
  change formsBaseChangeEquiv R K (StandardIntersectionRing R n I.val.val)
    (TensorStandardIntersectionRing R K n I.val) q (c ⊗ₜ[R] x I) = _
  exact formsBaseChangeEquiv_tmul R K _ _ q c (x I)

/-- Scalar extension of the actual finite ambient total diagonal. -/
def ambientStandardCechTotalBaseChangeEquiv (a q : Nat) :
    K ⊗[R] AmbientStandardCechTotalForms R n a q ≃ₗ[K]
      TensorAmbientStandardCechTotalForms R K n a q :=
  match q with
  | 0 => ambientStandardCechFormsBaseChangeEquiv R K n a 0
  | q + 1 =>
      (TensorProduct.prodRight R K K
        (AmbientStandardCechForms R n a (q + 1))
        (AmbientStandardCechTotalForms R n (a + 1) q)).trans
        ((ambientStandardCechFormsBaseChangeEquiv R K n a (q + 1)).prodCongr
          (ambientStandardCechTotalBaseChangeEquiv (a + 1) q))

/-- The finite-product equivalence extends the actual coefficient map. -/
theorem ambientStandardCechFormsBaseChangeEquiv_tmul_cochain (a q : Nat) (c : K)
    (x : AmbientStandardCechForms R n a q) :
    ambientStandardCechFormsBaseChangeEquiv R K n a q (c ⊗ₜ[R] x) =
      c • ambientStandardCechToGeneric R K n a q x := by
  funext I
  exact ambientStandardCechFormsBaseChangeEquiv_tmul R K n a q c x I

/-- The entire finite diagonal extends the original coefficient map. -/
theorem ambientStandardCechTotalBaseChangeEquiv_tmul (a q : Nat) (c : K)
    (x : AmbientStandardCechTotalForms R n a q) :
    ambientStandardCechTotalBaseChangeEquiv R K n a q (c ⊗ₜ[R] x) =
      c • ambientStandardCechTotalToGeneric R K n a q x := by
  induction q generalizing a with
  | zero => exact ambientStandardCechFormsBaseChangeEquiv_tmul_cochain R K n a 0 c x
  | succ q ih =>
      change (ambientStandardCechFormsBaseChangeEquiv R K n a (q + 1) (c ⊗ₜ[R] x.1),
        ambientStandardCechTotalBaseChangeEquiv R K n (a + 1) q (c ⊗ₜ[R] x.2)) = _
      exact Prod.ext (ambientStandardCechFormsBaseChangeEquiv_tmul_cochain R K n a (q + 1) c x.1)
        (ih (a + 1) x.2)

/-- Coefficient extension is an isomorphism of the actual total differentials. -/
theorem ambientStandardCechTotalBaseChangeEquiv_differential (a q : Nat)
    (x : K ⊗[R] AmbientStandardCechTotalForms R n a q) :
    ambientStandardCechTotalBaseChangeEquiv R K n a (q + 1)
        ((ambientStandardCechTotalDifferential R n a q).baseChange K x) =
      tensorAmbientStandardCechTotalDifferential R K n a q
        (ambientStandardCechTotalBaseChangeEquiv R K n a q x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c x =>
      rw [LinearMap.baseChange_tmul, ambientStandardCechTotalBaseChangeEquiv_tmul,
        ambientStandardCechTotalBaseChangeEquiv_tmul, map_smul,
        ambientStandardCechTotalToGeneric_differential]
  | add x y hx hy => simp only [map_add, hx, hy]

end Projective.Hypersurface

