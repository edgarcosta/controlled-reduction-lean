import PoleReduction.Projective.TensorStandardIntersectionGeometry
import PoleReduction.Projective.WittRecordedDenominatorClearing

/-!
# Integral residues with retained denominator witnesses

An actual finite sum of scalar-extended integral divisor forms with incoming
strict denominator records is cleared by the projective exponent when all
paths have at most `N - 1` weights and original scalar one. The conclusion
supplies a single integral divisor-form witness on the actual intersection.
The geometric descent induction must prove the path-length premise for the
residues to which this theorem is applied.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true

open scoped TensorProduct BigOperators

namespace Projective.Hypersurface

open DifferentialForms DecreasingDenominatorRecords

universe u
variable {p : Nat} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
variable (F : Type u) [Field F] [Algebra (WittVector p k) F]
  [IsFractionRing (WittVector p k) F] (n : Nat)

local notation "W" => WittVector p k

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

variable {d : Nat} (f : Coordinates (WittVector p k) n) (hf : f.IsHomogeneous d)
  (I : StandardIntersectionIndex n)

local notation "P" => StandardIntersectionRing W n I.val
local notation "PK" => TensorStandardIntersectionRing W F n I
local notation "B" => StandardDivisorIntersectionRing W n f hf I
local notation "t" => standardIntersectionEquation W n f hf I
local notation "BK" => PK ⧸ Ideal.span {algebraMap P PK t}

/-- Actual divisor-form residues with bounded strict histories have an integral cleared lift. -/
theorem standardIntersectionTensorRecordedDivisorSum_integral
    {J : Type*} [Fintype J] (q N m : Nat) (current : J → Nat)
    (records : ∀ j, Record W m (current j))
    (hc : ∀ j, (records j).originalScalar = 1)
    (hlen : ∀ j, (records j).path.weights.length ≤ N - 1)
    (w : J → Forms W B q) :
    ∃ z : Forms W B q,
      relativeFormMap W F B BK q z = (p : F) ^ poleExponent p N m •
        ∑ j, (algebraMap W F (records j).denominator)⁻¹ • relativeFormMap W F B BK q (w j) :=
  witt_recorded_sum_integral F (relativeFormMap W F B BK q) N m current records hc hlen w

/-- The residue formula from local reduction has a single integral divisor-form witness. -/
theorem standardIntersectionTensorRecordedResidue_integral
    {J : Type*} [Fintype J] (q N m : Nat) (current : J → Nat)
    (records : ∀ j, Record W m (current j))
    (hc : ∀ j, (records j).originalScalar = 1)
    (hlen : ∀ j, (records j).path.weights.length ≤ N - 1)
    (w : J → Forms W P q) :
    ∃ z : Forms W B q,
      relativeFormMap W F B BK q z = (p : F) ^ poleExponent p N m •
        ∑ j, (algebraMap W F (records j).denominator)⁻¹ •
          relativeFormMap W F B BK q (formMap W P B q (w j)) :=
  standardIntersectionTensorRecordedDivisorSum_integral F n f hf I q N m
    current records hc hlen (fun j => formMap W P B q (w j))

end Projective.Hypersurface
