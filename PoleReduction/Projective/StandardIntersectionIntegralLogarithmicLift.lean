import PoleReduction.Projective.StandardIntersectionResidue
import PoleReduction.Projective.TensorStandardIntersectionResidue
import PoleReduction.Projective.SmoothDivisorFormScalarExtension
import Mathlib.RingTheory.Flat.Localization

/-!
# Integral logarithmic lifts on actual standard intersections

Intrinsic residue commutes with coefficient extension on the original
logarithmic principal parts. An integral divisor-form representative then
lifts to an integral logarithmic form, with regular generic-fiber difference.
No compatibility among choices on different intersections is required.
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
attribute [local instance] standardIntersectionTensorDivisor_formallySmooth

variable [IsDomain R] [Module.Flat R K] {d : Nat}
  (f : Coordinates R n) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0)
  [Smooth (divisorToBase R n f hf)] (I : StandardIntersectionIndex n)

local notation "P" => StandardIntersectionRing R n I.val
local notation "A" => StandardComplementIntersectionRing R n f hf I
local notation "B" => StandardDivisorIntersectionRing R n f hf I
local notation "t" => standardIntersectionEquation R n f hf I
local notation "PK" => TensorStandardIntersectionRing R K n I
local notation "AK" => TensorStandardComplementIntersectionRing R K n f hf I
local notation "tK" => algebraMap P PK t
local notation "BK" => PK ⧸ Ideal.span {tK}
local notation "square" => LocalParameterBaseChange.complement_commutes R K P A

local instance (priority := 2500) integralLiftGenericFormsModule (q : Nat) :
    Module PK (Forms K AK q) := formsScalarModule K AK PK q

local instance (priority := 2500) integralLiftIntegralFormsModule (q : Nat) :
    Module P (Forms R A q) := formsScalarModule R A P q

/-- Actual intrinsic residue commutes with coefficient extension on logarithmic classes. -/
theorem standardIntersectionTensorIntrinsicResidue_scalarExtension
    (q : Nat) (x : logarithmicPrincipalParts R P A t (q + 1)) :
    standardIntersectionTensorIntrinsicResidue R K n f hf I hf0 q
        (relativeLogarithmicPrincipalPartMap R K P A PK AK square t (q + 1) x) =
      relativeFormMap R K B BK q
        (standardIntersectionIntrinsicResidue R n f hf hf0 I q x) := by
  let h := IntrinsicLogarithmicResidue.logarithmicGenerator_surjective R P A t q x
  let w := h.choose
  have hw := h.choose_spec
  have hgen : relativeLogarithmicPrincipalPartMap R K P A PK AK square t (q + 1)
      (IntrinsicLogarithmicResidue.logarithmicGenerator R P A t q w) =
        IntrinsicLogarithmicResidue.logarithmicGenerator K PK AK tK q
          (relativeFormMap R K P PK q w) := by
    apply Subtype.ext
    exact relativePrincipalPartMap_logarithmicMap R K P A PK AK square t q w
  let resK := standardIntersectionTensorIntrinsicResidue R K n f hf I hf0 q
  let resR := standardIntersectionIntrinsicResidue R n f hf hf0 I q
  let fmap := relativeFormMap R K B BK q
  let lmap := relativeLogarithmicPrincipalPartMap R K P A PK AK square t (q + 1)
  have hs := standardIntersectionIntrinsicResidue_generator R n f hf hf0 I q w
  have ht := standardIntersectionTensorIntrinsicResidue_generator R K n f hf hf0 I q
    (relativeFormMap R K P PK q w)
  have hc := standardIntersection_residueNumerator_integral R K n f hf I q w
  exact (congrArg (fun y => resK (lmap y)) hw.symm).trans
    ((congrArg resK hgen).trans (ht.trans (hc.trans
      ((congrArg fmap hs.symm).trans (congrArg (fun y => fmap (resR y)) hw)))))

set_option maxHeartbeats 1000000 in
-- Keep the actual source and target exterior-form actions throughout the quotient comparison.
/-- An actual generic logarithmic form with integral residue has an integral
logarithmic lift modulo regular generic forms. -/
theorem standardIntersectionLogarithmicLift_of_residue_image
    (q : Nat) (x : Forms K AK (q + 1))
    (hx : x ∈ standardIntersectionTensorLogarithmicForms R K n f hf I (q + 1))
    (z : Forms R B q)
    (hz : relativeFormMap R K B BK q z =
      standardIntersectionTensorIntrinsicResidue R K n f hf I hf0 q
        ⟨(regularLocalizedForms K PK AK (q + 1)).mkQ x, hx⟩) :
    ∃ lambda : Forms R A (q + 1),
      lambda ∈ logarithmicForms R P A t (q + 1) ∧
        x - relativeFormMap R K A AK (q + 1) lambda ∈
          regularLocalizedForms K PK AK (q + 1) := by
  let res := standardIntersectionIntrinsicResidue R n f hf hf0 I q
  let y := res.symm z
  let h := IntrinsicLogarithmicResidue.logarithmicGenerator_surjective R P A t q y
  let w := h.choose
  have hw := h.choose_spec
  let lambda := logarithmicFormMap R P A t q w
  have hlambda : lambda ∈ logarithmicForms R P A t (q + 1) := ⟨w, rfl⟩
  refine ⟨lambda, hlambda, ?_⟩
  let xlog : logarithmicPrincipalParts K PK AK tK (q + 1) :=
    ⟨(regularLocalizedForms K PK AK (q + 1)).mkQ x, hx⟩
  let llog : logarithmicPrincipalParts R P A t (q + 1) :=
    ⟨(regularLocalizedForms R P A (q + 1)).mkQ lambda, hlambda⟩
  have hllog : llog = y := hw
  have hres : res llog = z := (congrArg res hllog).trans (res.apply_symm_apply z)
  have hclass : xlog =
      relativeLogarithmicPrincipalPartMap R K P A PK AK square t (q + 1) llog := by
    apply (standardIntersectionTensorIntrinsicResidue R K n f hf I hf0 q).injective
    exact hz.symm.trans ((congrArg (relativeFormMap R K B BK q) hres.symm).trans
      (standardIntersectionTensorIntrinsicResidue_scalarExtension
        R K n f hf hf0 I q llog).symm)
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change (regularLocalizedForms K PK AK (q + 1)).mkQ
    (x - relativeFormMap R K A AK (q + 1) lambda) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr (congrArg Subtype.val hclass)

include hf0
/-- Smooth integral logarithmic principal parts inject into their fraction-field extension. -/
theorem standardIntersectionLogarithmicPrincipalPart_scalarExtension_injective
    [IsFractionRing R K] (q : Nat) :
    Function.Injective
      (relativeLogarithmicPrincipalPartMap R K P A PK AK square t (q + 1)) := by
  intro x y hxy
  apply (standardIntersectionIntrinsicResidue R n f hf hf0 I q).injective
  apply standardDivisorIntersection_relativeFormMap_injective R n K f hf I q
  have hx := standardIntersectionTensorIntrinsicResidue_scalarExtension R K n f hf hf0 I q x
  have hy := standardIntersectionTensorIntrinsicResidue_scalarExtension R K n f hf hf0 I q y
  exact hx.symm.trans
    ((congrArg (standardIntersectionTensorIntrinsicResidue R K n f hf I hf0 q) hxy).trans hy)

set_option maxHeartbeats 1000000 in
-- Normalize the actual source and generic quotient modules in each exterior degree.
/-- Generic regularity of an integral logarithmic form is already integral regularity. -/
theorem standardIntersectionLogarithmic_regular_of_scalarExtension_regular
    [IsFractionRing R K] (q : Nat) (x : Forms R A q)
    (hx : x ∈ logarithmicForms R P A t q)
    (hxK : relativeFormMap R K A AK q x ∈ regularLocalizedForms K PK AK q) :
    x ∈ regularLocalizedForms R P A q := by
  cases q with
  | zero =>
    exact (logarithmicForms_zero R P A t) ▸ hx
  | succ q =>
    let c : logarithmicPrincipalParts R P A t (q + 1) :=
      ⟨(regularLocalizedForms R P A (q + 1)).mkQ x, hx⟩
    have hcK : relativeLogarithmicPrincipalPartMap R K P A PK AK square t (q + 1) c = 0 := by
      apply Subtype.ext
      change (regularLocalizedForms K PK AK (q + 1)).mkQ
        (relativeFormMap R K A AK (q + 1) x) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr hxK
    have hc : c = 0 :=
      standardIntersectionLogarithmicPrincipalPart_scalarExtension_injective
        R K n f hf hf0 I q (hcK.trans (map_zero _).symm)
    exact (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val hc)

end Projective.Hypersurface
