import PoleReduction.Projective.AmbientCechScalarEquivalence
import PoleReduction.Projective.SmoothDivisorFormScalarExtension
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Literal fraction-field clearing in the actual ambient total complex

Every generic ambient cochain has one nonzero integral scalar denominator.
Integral ambient forms inject into the generic fiber because the actual
intersection algebras are smooth and their exterior forms are flat. These
facts convert saturation of integral total boundaries into generic-fiber
injectivity, on the same ambient complex used by the obstruction theorem.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R F : Type u) [CommRing R] [IsDomain R] [Field F]
  [Algebra R F] [IsFractionRing R F] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] principalPartBaseChangeFormTower
  principalPartBaseChangeCoefficientTower principalPartBaseChangeIntermediateTower
  principalPartBaseChangeRelativeTower deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul
attribute [local instance] LocalizedPresentationBaseChange.polynomialAlgebra
  LocalizedPresentationBaseChange.polynomialScalarTower
  LocalizedPresentationBaseChange.isLocalization

omit [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F] in
/-- The original standard intersection is smooth over its original coefficient ring. -/
theorem standardIntersection_smooth (I : StandardIntersectionIndex n) :
    Algebra.Smooth R (StandardIntersectionRing R n I.val) := by
  have : Algebra.Smooth (MvPolynomial (Fin n) R) (StandardIntersectionRing R n I.val) :=
    Algebra.Smooth.of_isLocalization_Away (standardIntersectionPolynomial R n I)
  exact Algebra.Smooth.comp R (MvPolynomial (Fin n) R) (StandardIntersectionRing R n I.val)

/-- Actual integral ambient cochains inject into their fraction-field comparison. -/
theorem ambientStandardCechToGeneric_injective (a q : Nat) :
    Function.Injective (ambientStandardCechToGeneric R F n a q) := by
  intro x y h
  funext I
  have := standardIntersection_smooth R n I.val
  have := smooth_forms_flat R (StandardIntersectionRing R n I.val.val) q
  exact relativeFormMap_injective_of_flat R F (StandardIntersectionRing R n I.val.val)
    (TensorStandardIntersectionRing R F n I.val) q (congrFun h I)

/-- The entire finite ambient diagonal injects into the actual fraction-field diagonal. -/
theorem ambientStandardCechTotalToGeneric_injective (a q : Nat) :
    Function.Injective (ambientStandardCechTotalToGeneric R F n a q) := by
  induction q generalizing a with
  | zero => exact ambientStandardCechToGeneric_injective R F n a 0
  | succ q ih =>
      intro x y h
      exact Prod.ext
        (ambientStandardCechToGeneric_injective R F n a (q + 1) (congrArg Prod.fst h))
        (ih (a + 1) (congrArg Prod.snd h))

/-- A generic ambient cochain has a literal nonzero scalar denominator in the original complex. -/
theorem ambientStandardCechTotalToGeneric_clears (a q : Nat)
    (x : TensorAmbientStandardCechTotalForms R F n a q) :
    ∃ c : R, c ≠ 0 ∧ ∃ y : AmbientStandardCechTotalForms R n a q,
      algebraMap R F c • x = ambientStandardCechTotalToGeneric R F n a q y := by
  let e := ambientStandardCechTotalBaseChangeEquiv R F n a q
  obtain ⟨⟨y, c⟩, hc⟩ := IsLocalizedModule.surj (nonZeroDivisors R)
    (TensorProduct.mk R F (AmbientStandardCechTotalForms R n a q) 1) (e.symm x)
  refine ⟨c.val, nonZeroDivisors.ne_zero c.property, y, ?_⟩
  have h := congrArg e hc
  change e ((c.val : R) • e.symm x) = e ((1 : F) ⊗ₜ[R] y) at h
  rw [← IsScalarTower.algebraMap_smul F c.val, map_smul, LinearEquiv.apply_symm_apply,
    ambientStandardCechTotalBaseChangeEquiv_tmul, one_smul] at h
  exact h

/-- A generic primitive of an integral ambient cocycle clears to a literal integral boundary. -/
theorem ambientStandardCechGenericBoundary_clears (a q : Nat)
    (z : AmbientStandardCechTotalForms R n a (q + 1))
    (phi : TensorAmbientStandardCechTotalForms R F n a q)
    (hphi : ambientStandardCechTotalToGeneric R F n a (q + 1) z =
      tensorAmbientStandardCechTotalDifferential R F n a q phi) :
    ∃ c : R, c ≠ 0 ∧ ∃ y : AmbientStandardCechTotalForms R n a q,
      ambientStandardCechTotalDifferential R n a q y = c • z := by
  obtain ⟨c, hc, y, hy⟩ := ambientStandardCechTotalToGeneric_clears R F n a q phi
  refine ⟨c, hc, y, ?_⟩
  apply ambientStandardCechTotalToGeneric_injective R F n a (q + 1)
  rw [ambientStandardCechTotalToGeneric_differential, ← hy, map_smul,
    ← hphi, ambientStandardCechTotalToGeneric_smul]

/-- Integral saturation removes a cleared generic ambient obstruction on the actual complex. -/
theorem ambientStandardCechGenericBoundary_of_saturated (a q : Nat)
    (hsat : ∀ (c : R), c ≠ 0 → ∀ (z : AmbientStandardCechTotalForms R n a (q + 1)),
      ambientStandardCechTotalDifferential R n a (q + 1) z = 0 →
      (∃ y, ambientStandardCechTotalDifferential R n a q y = c • z) →
      ∃ y, ambientStandardCechTotalDifferential R n a q y = z)
    (z : AmbientStandardCechTotalForms R n a (q + 1))
    (hz : ambientStandardCechTotalDifferential R n a (q + 1) z = 0)
    (phi : TensorAmbientStandardCechTotalForms R F n a q)
    (hphi : ambientStandardCechTotalToGeneric R F n a (q + 1) z =
      tensorAmbientStandardCechTotalDifferential R F n a q phi) :
    ∃ y, ambientStandardCechTotalDifferential R n a q y = z := by
  obtain ⟨c, hc, y, hy⟩ := ambientStandardCechGenericBoundary_clears R F n a q z phi hphi
  exact hsat c hc z hz ⟨y, hy⟩

end Projective.Hypersurface
