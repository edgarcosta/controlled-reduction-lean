import PoleReduction.Projective.AmbientStandardCechZeroWeightTotal
import PoleReduction.Projective.AmbientStandardCechTotalWeightReduction
import PoleReduction.Projective.AmbientCechFractionFieldClearing

/-!
# Integral exactness of the actual projective ambient obstruction

The proved nonzero-weight homotopy and proved zero-weight saturation together
show that every integral ambient total boundary is saturated by nonzero base
scalars. Literal fraction-field clearing then proves that an ambient cochain
which is exact over the fraction field already has an integral primitive.
This concerns the same actual total complex as the residue obstruction.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R : Type u) [CommRing R] [IsDomain R] (n : Nat)
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

/-- Actual projective ambient total boundaries are saturated by every nonzero base scalar. -/
theorem ambientStandardCechTotal_boundary_saturated (q : Nat)
    (z : AmbientStandardCechTotalForms R (n + 1) 0 (q + 1))
    (hz : ambientStandardCechTotalDifferential R (n + 1) 0 (q + 1) z = 0)
    (c : R) (hc : c ≠ 0) (y : AmbientStandardCechTotalForms R (n + 1) 0 q)
    (hy : ambientStandardCechTotalDifferential R (n + 1) 0 q y = c • z) :
    ∃ v : AmbientStandardCechTotalForms R (n + 1) 0 q,
      ambientStandardCechTotalDifferential R (n + 1) 0 q v = z := by
  have hz0 : ambientStandardCechTotalDifferential R (n + 1) 0 (q + 1)
      (ambientStandardCechTotalZeroProjection R n 0 (q + 1) z) = 0 := by
    rw [← ambientStandardCechTotalZeroProjection_differential, hz, map_zero]
  have hy0 : ambientStandardCechTotalDifferential R (n + 1) 0 q
      (ambientStandardCechTotalZeroProjection R n 0 q y) =
      c • ambientStandardCechTotalZeroProjection R n 0 (q + 1) z := by
    rw [← ambientStandardCechTotalZeroProjection_differential, hy, map_smul]
  obtain ⟨v, _, hv⟩ := ambientStandardCechZeroWeightTotal_boundary_saturated R n 0 q
    (ambientStandardCechTotalZeroProjection R n 0 (q + 1) z)
    (ambientStandardCechTotalZeroProjection_mem R n 0 (q + 1) z) hz0 c hc
    (ambientStandardCechTotalZeroProjection R n 0 q y)
    (ambientStandardCechTotalZeroProjection_mem R n 0 q y) hy0
  obtain ⟨u, hu⟩ := ambientStandardCechTotal_sub_zeroWeight_exact R n q z hz
  refine ⟨u + v, ?_⟩
  rw [map_add, hu, hv, sub_add_cancel]

variable (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]

/-- Generic exactness in the actual ambient complex has an actual integral primitive. -/
theorem ambientStandardCechGenericBoundary_integral (q : Nat)
    (z : AmbientStandardCechTotalForms R (n + 1) 0 (q + 1))
    (phi : TensorAmbientStandardCechTotalForms R F (n + 1) 0 q)
    (hphi : ambientStandardCechTotalToGeneric R F (n + 1) 0 (q + 1) z =
      tensorAmbientStandardCechTotalDifferential R F (n + 1) 0 q phi) :
    ∃ v : AmbientStandardCechTotalForms R (n + 1) 0 q,
      ambientStandardCechTotalDifferential R (n + 1) 0 q v = z := by
  have hz : ambientStandardCechTotalDifferential R (n + 1) 0 (q + 1) z = 0 := by
    apply ambientStandardCechTotalToGeneric_injective R F (n + 1) 0 (q + 2)
    rw [map_zero, ambientStandardCechTotalToGeneric_differential, hphi,
      tensorAmbientStandardCechTotalDifferential_sq_apply]
  obtain ⟨c, hc, y, hy⟩ := ambientStandardCechGenericBoundary_clears R F (n + 1) 0 q z phi hphi
  exact ambientStandardCechTotal_boundary_saturated R n q z hz c hc y hy

/-- In ambient degree N+1 the residue obstruction has an integral regular primitive. -/
theorem ambientStandardCechResidueObstruction_integral
    (z : AmbientStandardCechTotalForms R (n + 1) 0 (n + 2))
    (phi : TensorAmbientStandardCechTotalForms R F (n + 1) 0 (n + 1))
    (hphi : ambientStandardCechTotalToGeneric R F (n + 1) 0 (n + 2) z =
      tensorAmbientStandardCechTotalDifferential R F (n + 1) 0 (n + 1) phi) :
    ∃ v : AmbientStandardCechTotalForms R (n + 1) 0 (n + 1),
      ambientStandardCechTotalDifferential R (n + 1) 0 (n + 1) v = z :=
  ambientStandardCechGenericBoundary_integral R n F (n + 1) z phi hphi

end Projective.Hypersurface
