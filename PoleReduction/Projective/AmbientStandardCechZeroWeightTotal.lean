import PoleReduction.Projective.AmbientStandardCechZeroWeightRows
import PoleReduction.Projective.AmbientStandardCechTotalZeroProjection

/-!
# Saturation of actual ambient total boundaries in weight zero

Exterior differentiation is zero on every original zero-weight component.
The total differential is therefore the componentwise alternating sum with
one zero head. Row saturation supplies the original integral total primitive.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

/-- Apply the actual alternating restriction to every component of a finite diagonal. -/
def ambientStandardCechTotalHorizontalDelta (a q : Nat) :
    AmbientStandardCechTotalForms R (n + 1) a q →ₗ[R]
      AmbientStandardCechTotalForms R (n + 1) (a + 1) q :=
  match q with
  | 0 => ambientStandardCechDelta R (n + 1) a 0
  | q + 1 => (ambientStandardCechDelta R (n + 1) a (q + 1)).prodMap
      (ambientStandardCechTotalHorizontalDelta (a + 1) q)

@[simp]
theorem ambientStandardCechTotalHorizontalDelta_zero (a : Nat)
    (x : AmbientStandardCechForms R (n + 1) a 0) :
    ambientStandardCechTotalHorizontalDelta R n a 0 x =
      ambientStandardCechDelta R (n + 1) a 0 x := rfl

@[simp]
theorem ambientStandardCechTotalHorizontalDelta_succ (a q : Nat)
    (x : AmbientStandardCechTotalForms R (n + 1) a (q + 1)) :
    ambientStandardCechTotalHorizontalDelta R n a (q + 1) x =
      (ambientStandardCechDelta R (n + 1) a (q + 1) x.1,
        ambientStandardCechTotalHorizontalDelta R n (a + 1) q x.2) := rfl

/-- The actual horizontal differential retains zero weight in every component. -/
theorem ambientStandardCechTotalHorizontalDelta_mem (a q : Nat)
    (x : AmbientStandardCechTotalForms R (n + 1) a q)
    (hx : AmbientStandardCechTotalWeightZero R n a q x) :
    AmbientStandardCechTotalWeightZero R n (a + 1) q
      (ambientStandardCechTotalHorizontalDelta R n a q x) := by
  induction q generalizing a with
  | zero => exact ambientStandardCechZeroWeight_delta R n a 0 x hx
  | succ q ih =>
      exact ⟨ambientStandardCechZeroWeight_delta R n a (q + 1) x.1 hx.1,
        ih (a + 1) x.2 hx.2⟩

/-- On actual zero-weight cochains the total differential is the signed convention with d=0. -/
theorem ambientStandardCechTotalDifferential_of_weight_zero (a q : Nat)
    (x : AmbientStandardCechTotalForms R (n + 1) a q)
    (hx : AmbientStandardCechTotalWeightZero R n a q x) :
    ambientStandardCechTotalDifferential R (n + 1) a q x =
      (0, ambientStandardCechTotalHorizontalDelta R n a q x) := by
  induction q generalizing a with
  | zero =>
      rw [ambientStandardCechTotalDifferential_zero,
        ambientStandardCechZeroWeight_derivative R n a 0 x hx, smul_zero]
      rfl
  | succ q ih =>
      rw [ambientStandardCechTotalDifferential_succ,
        ambientStandardCechZeroWeight_derivative R n a (q + 1) x.1 hx.1, smul_zero,
        ih (a + 1) x.2 hx.2, ambientStandardCechTotalHead_succ]
      apply Prod.ext
      · rfl
      · change (ambientStandardCechDelta R (n + 1) a (q + 1) x.1, 0) +
          (0, ambientStandardCechTotalHorizontalDelta R n (a + 1) q x.2) = _
        rw [ambientStandardCechTotalHorizontalDelta_succ]
        apply Prod.ext
        · exact add_zero _
        · exact zero_add _

/-- The closedness of a zero-weight total cochain is its actual componentwise Cech closedness. -/
theorem ambientStandardCechTotalHorizontalDelta_eq_zero_of_closed (a q : Nat)
    (x : AmbientStandardCechTotalForms R (n + 1) a q)
    (hx : AmbientStandardCechTotalWeightZero R n a q x)
    (hc : ambientStandardCechTotalDifferential R (n + 1) a q x = 0) :
    ambientStandardCechTotalHorizontalDelta R n a q x = 0 := by
  rw [ambientStandardCechTotalDifferential_of_weight_zero R n a q x hx] at hc
  exact congrArg Prod.snd hc

section Domain
variable [IsDomain R]

/-- Row saturation acts independently on every component of a zero-weight diagonal. -/
theorem ambientStandardCechTotalHorizontalDelta_saturated
    (a q : Nat) (x : AmbientStandardCechTotalForms R (n + 1) (a + 1) q)
    (hm : AmbientStandardCechTotalWeightZero R n (a + 1) q x)
    (hx : ambientStandardCechTotalHorizontalDelta R n (a + 1) q x = 0)
    (c : R) (hc : c ≠ 0) (y : AmbientStandardCechTotalForms R (n + 1) a q)
    (hy : AmbientStandardCechTotalWeightZero R n a q y)
    (hxy : ambientStandardCechTotalHorizontalDelta R n a q y = c • x) :
    ∃ z : AmbientStandardCechTotalForms R (n + 1) a q,
      AmbientStandardCechTotalWeightZero R n a q z ∧
        ambientStandardCechTotalHorizontalDelta R n a q z = x := by
  induction q generalizing a with
  | zero => exact ambientStandardCechZeroWeight_delta_saturated R n 0 a x hm hx c hc y hy hxy
  | succ q ih =>
      obtain ⟨z, hz, hzx⟩ := ambientStandardCechZeroWeight_delta_saturated R n (q + 1) a
        x.1 hm.1 (congrArg Prod.fst hx) c hc y.1 hy.1 (congrArg Prod.fst hxy)
      obtain ⟨v, hv, hvx⟩ := ih (a + 1) x.2 hm.2 (congrArg Prod.snd hx)
        y.2 hy.2 (congrArg Prod.snd hxy)
      exact ⟨(z, v), ⟨hz, hv⟩, Prod.ext hzx hvx⟩

/-- A scalar-divisible zero-weight total boundary has an integral zero-weight primitive. -/
theorem ambientStandardCechZeroWeightTotal_boundary_saturated
    (a q : Nat) (z : AmbientStandardCechTotalForms R (n + 1) a (q + 1))
    (hz : AmbientStandardCechTotalWeightZero R n a (q + 1) z)
    (hzc : ambientStandardCechTotalDifferential R (n + 1) a (q + 1) z = 0)
    (c : R) (hc : c ≠ 0) (y : AmbientStandardCechTotalForms R (n + 1) a q)
    (hy : AmbientStandardCechTotalWeightZero R n a q y)
    (hyz : ambientStandardCechTotalDifferential R (n + 1) a q y = c • z) :
    ∃ v : AmbientStandardCechTotalForms R (n + 1) a q,
      AmbientStandardCechTotalWeightZero R n a q v ∧
        ambientStandardCechTotalDifferential R (n + 1) a q v = z := by
  have hzH := ambientStandardCechTotalHorizontalDelta_eq_zero_of_closed R n a (q + 1) z hz hzc
  rw [ambientStandardCechTotalDifferential_of_weight_zero R n a q y hy] at hyz
  have hzhead : z.1 = 0 := ambientStandardCechZeroWeight_smul_eq_zero R n a (q + 1) c hc
    z.1 hz.1 (congrArg Prod.fst hyz).symm
  obtain ⟨v, hv, hvz⟩ := ambientStandardCechTotalHorizontalDelta_saturated R n a q
    z.2 hz.2 (congrArg Prod.snd hzH) c hc y hy (congrArg Prod.snd hyz)
  refine ⟨v, hv, ?_⟩
  rw [ambientStandardCechTotalDifferential_of_weight_zero R n a q v hv, hvz]
  exact Prod.ext hzhead.symm rfl

end Domain
end Projective.Hypersurface
