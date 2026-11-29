import PoleReduction.Projective.StandardIntersectionIntegralLogarithmicLift
import PoleReduction.Projective.WittCharacteristicZero

/-!
# Integral logarithmic lifts over the Witt fraction field

The actual intrinsic-residue comparison supplies a logarithmic integral
lift on every nonempty standard intersection. Smoothness also detects
integral regularity from regularity after coefficient extension.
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
variable {p : Nat} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
variable (F : Type u) [Field F] [Algebra (WittVector p k) F]
  [IsFractionRing (WittVector p k) F] (n : Nat)

local notation "W" => WittVector p k

local instance wittIntegralLogarithmicLiftFlat : Module.Flat W F :=
  IsLocalization.flat F (nonZeroDivisors W)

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

variable {d : Nat} (f : Coordinates (WittVector p k) n) (hf : f.IsHomogeneous d)
  (hf0 : f ≠ 0) [Smooth (divisorToBase (WittVector p k) n f hf)]
  (I : StandardIntersectionIndex n)

local notation "P" => StandardIntersectionRing W n I.val
local notation "A" => StandardComplementIntersectionRing W n f hf I
local notation "B" => StandardDivisorIntersectionRing W n f hf I
local notation "t" => standardIntersectionEquation W n f hf I
local notation "PK" => TensorStandardIntersectionRing W F n I
local notation "AK" => TensorStandardComplementIntersectionRing W F n f hf I
local notation "tK" => algebraMap P PK t
local notation "BK" => PK ⧸ Ideal.span {tK}

local instance (priority := 2500) wittIntegralLiftGenericFormsModule (q : Nat) :
    Module PK (Forms F AK q) := formsScalarModule F AK PK q

local instance (priority := 2500) wittIntegralLiftIntegralFormsModule (q : Nat) :
    Module P (Forms W A q) := formsScalarModule W A P q

set_option maxHeartbeats 1000000 in
-- Retain the original and generic coefficient actions in the actual residue comparison.
/-- An actual generic logarithmic form whose residue has an integral divisor-form
preimage has an integral logarithmic lift, with regular generic difference. -/
theorem standardIntersectionIntegralLogarithmicLift [PerfectRing k p]
    (q : Nat) (x : Forms F AK (q + 1))
    (hx : x ∈ standardIntersectionTensorLogarithmicForms W F n f hf I (q + 1))
    (z : Forms W B q)
    (hz : relativeFormMap W F B BK q z =
      standardIntersectionTensorIntrinsicResidue W F n f hf I hf0 q
        ⟨(regularLocalizedForms F PK AK (q + 1)).mkQ x, hx⟩) :
    ∃ lambda : Forms W A (q + 1),
      lambda ∈ logarithmicForms W P A t (q + 1) ∧
        x - relativeFormMap W F A AK (q + 1) lambda ∈
          regularLocalizedForms F PK AK (q + 1) := by
  exact standardIntersectionLogarithmicLift_of_residue_image W F n f hf hf0 I q x hx z hz

include hf0 in
/-- An integral logarithmic form is integral regular when its generic extension is regular. -/
theorem wittStandardIntersectionLogarithmic_regular_of_generic_regular [PerfectRing k p]
    (q : Nat) (x : Forms W A q)
    (hx : x ∈ logarithmicForms W P A t q)
    (hxF : relativeFormMap W F A AK q x ∈ regularLocalizedForms F PK AK q) :
    x ∈ regularLocalizedForms W P A q :=
  standardIntersectionLogarithmic_regular_of_scalarExtension_regular W F n f hf hf0 I q x hx hxF

end Projective.Hypersurface
