import PoleReduction.Projective.AmbientStandardCechTotalZeroProjection
import PoleReduction.Projective.AmbientStandardCechZeroCocycleWeights

/-!
# Integral reduction of actual ambient total cocycles to weight zero

The finite elimination uses the proved kernel exactness on actual intersection
forms. Every horizontal primitive is projected back into the kernel. This
preserves the signed total differential and gives a literal integral boundary.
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

/-- All positive-Cech-degree equations of an actual ambient total diagonal hold. -/
def AmbientStandardCechHorizontalClosed (a q : Nat)
    (x : AmbientStandardCechTotalForms R (n + 1) a q) : Prop :=
  (ambientStandardCechTotalDifferential R (n + 1) a q x).2 = 0

/-- An actual total head remembers its original cochain. -/
theorem ambientStandardCechTotalHead_injective (a q : Nat) :
    Function.Injective (ambientStandardCechTotalHead R (n + 1) a q) := by
  cases q with
  | zero => intro x y h; exact h
  | succ q => intro x y h; exact congrArg Prod.fst h

/-- The positive-degree cocycle equations propagate to the stored tail. -/
theorem ambientStandardCechHorizontalClosed_tail (a q : Nat)
    (x : AmbientStandardCechTotalForms R (n + 1) a (q + 1))
    (hx : AmbientStandardCechHorizontalClosed R n a (q + 1) x) :
    AmbientStandardCechHorizontalClosed R n (a + 1) q x.2 := by
  have h := congrArg Prod.snd hx
  change 0 + (ambientStandardCechTotalDifferential R (n + 1) (a + 1) q x.2).2 = 0 at h
  exact (zero_add _).symm.trans h

/-- An actual head left after a total boundary is horizontally closed. -/
theorem ambientStandardCechHorizontalClosed_head_of_boundary (a q : Nat)
    (x : AmbientStandardCechTotalForms R (n + 1) a q)
    (hx : AmbientStandardCechHorizontalClosed R n a q x)
    (eta : AmbientStandardCechForms R (n + 1) a q)
    (nu : AmbientStandardCechPrimitiveForms R (n + 1) a q)
    (heq : x = ambientStandardCechTotalHead R (n + 1) a q eta +
      ambientStandardCechPrimitiveDifferential R (n + 1) a q nu) :
    ambientStandardCechDelta R (n + 1) a q eta = 0 := by
  have ht : ambientStandardCechTotalDifferential R (n + 1) a q x =
      ambientStandardCechTotalDifferential R (n + 1) a q
        (ambientStandardCechTotalHead R (n + 1) a q eta) := by
    rw [heq, map_add, ambientStandardCechTotalDifferential_primitive, add_zero]
  change (ambientStandardCechTotalDifferential R (n + 1) a q x).2 = 0 at hx
  rw [ht, ambientStandardCechTotalDifferential_head] at hx
  exact ambientStandardCechTotalHead_injective R n (a + 1) q
    (hx.trans (map_zero _).symm)

/-- Kernel exactness with a chosen primitive still in the actual zero-projection kernel. -/
theorem ambientStandardCechZeroWeightKernel_exact_in_kernel (a q : Nat)
    (x : AmbientStandardCechForms R (n + 1) (a + 1) q)
    (hx : ambientStandardCechDelta R (n + 1) (a + 1) q x = 0)
    (hzero : ambientStandardCechFormWeightProjection R n (a + 1) q 0 x = 0) :
    ∃ y : AmbientStandardCechForms R (n + 1) a q,
      ambientStandardCechFormWeightProjection R n a q 0 y = 0 ∧
      ambientStandardCechDelta R (n + 1) a q y = x := by
  obtain ⟨y, hy⟩ := ambientStandardCechZeroWeightKernel_exact R n a q x hx hzero
  refine ⟨y - ambientStandardCechFormWeightProjection R n a q 0 y, ?_, ?_⟩
  · rw [map_sub, ambientStandardCechFormWeightProjection_idempotent, sub_self]
  · rw [map_sub, ambientStandardCechFormWeightProjection_delta, hy, hzero, sub_zero]

/-- Actual horizontal elimination stays in the zero-projection kernel. -/
theorem ambientStandardCechKernelElimination (a q : Nat)
    (x : AmbientStandardCechTotalForms R (n + 1) a q)
    (hx : ambientStandardCechTotalZeroProjection R n a q x = 0)
    (hclosed : AmbientStandardCechHorizontalClosed R n a q x) :
    ∃ eta : AmbientStandardCechForms R (n + 1) a q,
      ∃ nu : AmbientStandardCechPrimitiveForms R (n + 1) a q,
        ambientStandardCechFormWeightProjection R n a q 0 eta = 0 ∧
        ambientStandardCechDelta R (n + 1) a q eta = 0 ∧
        x = ambientStandardCechTotalHead R (n + 1) a q eta +
          ambientStandardCechPrimitiveDifferential R (n + 1) a q nu := by
  induction q generalizing a with
  | zero =>
      refine ⟨x, PUnit.unit, hx, hclosed, ?_⟩
      change x = x + 0
      exact (add_zero x).symm
  | succ q ih =>
      have hxhead : ambientStandardCechFormWeightProjection R n a (q + 1) 0 x.1 = 0 :=
        congrArg Prod.fst hx
      have hxtail : ambientStandardCechTotalZeroProjection R n (a + 1) q x.2 = 0 :=
        congrArg Prod.snd hx
      obtain ⟨etaTail, nuTail, hEtaTail, hDeltaTail, hTail⟩ :=
        ih (a + 1) x.2 hxtail (ambientStandardCechHorizontalClosed_tail R n a q x hclosed)
      obtain ⟨y, hy, hdy⟩ :=
        ambientStandardCechZeroWeightKernel_exact_in_kernel R n a q etaTail hDeltaTail hEtaTail
      let eta := x.1 - (-1 : R) ^ a • ambientStandardCechExteriorDerivative R (n + 1) a q y
      let nu := ambientStandardCechPrimitiveCons R (n + 1) a q y nuTail
      have heq : x = ambientStandardCechTotalHead R (n + 1) a (q + 1) eta +
          ambientStandardCechPrimitiveDifferential R (n + 1) a (q + 1) nu := by
        rw [ambientStandardCechTotalHead_succ, ambientStandardCechPrimitiveDifferential_cons]
        apply Prod.ext
        · change x.1 = (x.1 - (-1 : R) ^ a •
            ambientStandardCechExteriorDerivative R (n + 1) a q y) +
              (-1 : R) ^ a • ambientStandardCechExteriorDerivative R (n + 1) a q y
          exact (sub_add_cancel _ _).symm
        · change x.2 = 0 + (ambientStandardCechTotalHead R (n + 1) (a + 1) q
            (ambientStandardCechDelta R (n + 1) a q y) +
              ambientStandardCechPrimitiveDifferential R (n + 1) (a + 1) q nuTail)
          rw [zero_add, hdy]
          exact hTail
      refine ⟨eta, nu, ?_, ?_, heq⟩
      · change ambientStandardCechFormWeightProjection R n a (q + 1) 0
          (x.1 - (-1 : R) ^ a • ambientStandardCechExteriorDerivative R (n + 1) a q y) = 0
        rw [map_sub, map_smul, hxhead, ← ambientStandardCechFormWeightProjection_derivative,
          hy, map_zero, smul_zero, sub_self]
      · exact ambientStandardCechHorizontalClosed_head_of_boundary
          R n a (q + 1) x hclosed eta nu heq

/-- A closed ambient total cocycle in the nonzero-weight kernel is an integral total boundary. -/
theorem ambientStandardCechTotalZeroWeightKernel_exact (q : Nat)
    (x : AmbientStandardCechTotalForms R (n + 1) 0 (q + 1))
    (hx : ambientStandardCechTotalZeroProjection R n 0 (q + 1) x = 0)
    (hclosed : ambientStandardCechTotalDifferential R (n + 1) 0 (q + 1) x = 0) :
    ∃ y : AmbientStandardCechTotalForms R (n + 1) 0 q,
      ambientStandardCechTotalDifferential R (n + 1) 0 q y = x := by
  obtain ⟨eta, nu, heta, hdeta, heq⟩ := ambientStandardCechKernelElimination R n 0 (q + 1)
    x hx (congrArg Prod.snd hclosed)
  have he : eta = 0 := (ambientStandardCechZeroCocycle_eq_zeroWeight R n (q + 1) eta hdeta).trans
    heta
  rw [he, map_zero, zero_add] at heq
  exact ⟨nu, heq.symm⟩

/-- Every positive-degree actual ambient total cocycle differs integrally from weight zero
by an actual signed total boundary. -/
theorem ambientStandardCechTotal_sub_zeroWeight_exact (q : Nat)
    (z : AmbientStandardCechTotalForms R (n + 1) 0 (q + 1))
    (hz : ambientStandardCechTotalDifferential R (n + 1) 0 (q + 1) z = 0) :
    ∃ u : AmbientStandardCechTotalForms R (n + 1) 0 q,
      ambientStandardCechTotalDifferential R (n + 1) 0 q u =
        z - ambientStandardCechTotalZeroProjection R n 0 (q + 1) z := by
  apply ambientStandardCechTotalZeroWeightKernel_exact R n q
  · rw [map_sub, ambientStandardCechTotalZeroProjection_idempotent, sub_self]
  · rw [map_sub, ← ambientStandardCechTotalZeroProjection_differential, hz, map_zero, sub_self]

end Projective.Hypersurface
