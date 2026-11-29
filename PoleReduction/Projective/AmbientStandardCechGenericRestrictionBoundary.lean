import PoleReduction.Projective.AmbientStandardCechZeroRestrictionBoundary
import PoleReduction.Projective.AmbientStandardCechTotalWeightReduction
import PoleReduction.Projective.AmbientCechFractionFieldClearing

/-!
# Actual generic ambient classes vanish on the hypersurface complement

An integral ambient cocycle differs from its literal zero-weight part by
an integral total boundary. The zero-weight part becomes a boundary of
closed normalized equation forms on the actual complement. Clearing one
scalar denominator then proves the assertion for the original generic
ambient total complex in every positive total degree.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R K : Type u) [CommRing R] [Field K] [Algebra R K] [CharZero K] (n : Nat)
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
  principalPartBaseChangeRelativeTower
attribute [local instance 2100] numeratorCoefficientTower principalPartsIntermediateTower
  deRhamStandardIntersectionCoefficientSMul standardAnchorChartCoefficientSMul
attribute [local instance] LocalizedPresentationBaseChange.polynomialAlgebra
  LocalizedPresentationBaseChange.polynomialScalarTower
  LocalizedPresentationBaseChange.isLocalization
attribute [local instance 2500] standardCechIntersectionFormsModule

variable {d : Nat} (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)

/-- Every positive-degree integral ambient total cocycle restricts to a literal
boundary in the actual generic complement total complex. -/
theorem ambientStandardCechIntegral_restriction_boundary (hd : 0 < d)
    (q : Nat) (z : AmbientStandardCechTotalForms R (n + 1) 0 (q + 1))
    (hz : ambientStandardCechTotalDifferential R (n + 1) 0 (q + 1) z = 0) :
    ∃ chi : StandardCechTotalForms R K (n + 1) f hf 0 q,
      standardCechTotalDifferential R K (n + 1) f hf 0 q chi =
        tensorAmbientStandardCechTotalToComplement R K (n + 1) f hf 0 (q + 1)
          (ambientStandardCechTotalToGeneric R K (n + 1) 0 (q + 1) z) := by
  obtain ⟨u, hu⟩ := ambientStandardCechTotal_sub_zeroWeight_exact R n q z hz
  have hzero : ambientStandardCechTotalDifferential R (n + 1) 0 (q + 1)
      (ambientStandardCechTotalZeroProjection R n 0 (q + 1) z) = 0 := by
    rw [← ambientStandardCechTotalZeroProjection_differential, hz, map_zero]
  obtain ⟨v, hv⟩ := ambientStandardCechZeroWeight_restriction_boundary R K n f hf hd q
    (ambientStandardCechTotalZeroProjection R n 0 (q + 1) z)
    (ambientStandardCechTotalZeroProjection_mem R n 0 (q + 1) z) hzero
  refine ⟨tensorAmbientStandardCechTotalToComplement R K (n + 1) f hf 0 q
    (ambientStandardCechTotalToGeneric R K (n + 1) 0 q u) + v, ?_⟩
  rw [map_add, ← tensorAmbientStandardCechTotalToComplement_differential,
    ← ambientStandardCechTotalToGeneric_differential, hu, map_sub, map_sub, hv,
    sub_add_cancel]

/-- Every positive-degree actual generic ambient class dies on the actual
generic hypersurface complement. No ambient vanishing or descent hypothesis
is assumed. -/
theorem ambientStandardCechGeneric_restriction_boundary
    [IsDomain R] [IsFractionRing R K] (hd : 0 < d)
    (q : Nat) (psi : TensorAmbientStandardCechTotalForms R K (n + 1) 0 (q + 1))
    (hpsi : tensorAmbientStandardCechTotalDifferential R K (n + 1) 0 (q + 1) psi = 0) :
    ∃ chi : StandardCechTotalForms R K (n + 1) f hf 0 q,
      standardCechTotalDifferential R K (n + 1) f hf 0 q chi =
        tensorAmbientStandardCechTotalToComplement R K (n + 1) f hf 0 (q + 1) psi := by
  obtain ⟨c, hc, z, hzMap⟩ :=
    ambientStandardCechTotalToGeneric_clears R K (n + 1) 0 (q + 1) psi
  have hz : ambientStandardCechTotalDifferential R (n + 1) 0 (q + 1) z = 0 := by
    apply ambientStandardCechTotalToGeneric_injective R K (n + 1) 0 (q + 2)
    rw [map_zero, ambientStandardCechTotalToGeneric_differential, ← hzMap,
      map_smul, hpsi, smul_zero]
  obtain ⟨v, hv⟩ := ambientStandardCechIntegral_restriction_boundary R K n f hf hd q z hz
  have hcK : algebraMap R K c ≠ 0 := by
    intro h
    apply hc
    exact IsFractionRing.injective R K (h.trans (map_zero _).symm)
  refine ⟨(algebraMap R K c)⁻¹ • v, ?_⟩
  rw [map_smul, hv, ← hzMap, map_smul, smul_smul, inv_mul_cancel₀ hcK, one_smul]

end Projective.Hypersurface
