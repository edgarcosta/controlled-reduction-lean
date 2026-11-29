import PoleReduction.Projective.IntegralStandardCechAugmentation
import PoleReduction.Projective.ComplementCechScalarEquivalence
import PoleReduction.Projective.StandardCechGlobalAugmentation
import Mathlib.RingTheory.Flat.Basic

/-!
# Actual global descent on the generic affine complement

Flat coefficient extension of the proved global augmentation identifies
generic Cech zero-cocycles with one scalar-extended global form. The map
is injective and commutes with the original global derivative. Its pure
tensors give exactly the global augmentation used in the recorded
logarithmic Cech construction.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R K : Type u) [CommRing R] [Field K] [Algebra R K] {n d : Nat}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)

/-- One scalar-extended actual global form restricted to the generic Cech row. -/
def standardCechTensorGlobalAugmentation (q : Nat) :
    K ⊗[R] Forms R (ComplementRing R (n + 1) f) q →ₗ[K]
      StandardCechForms R K (n + 1) f hf 0 q :=
  (integralStandardCechFormsBaseChangeEquiv R K (n + 1) f hf 0 q).toLinearMap.comp
    ((integralStandardCechGlobalAugmentation R (n + 1) f hf q).baseChange K)

/-- Pure tensors retain the actual augmentation in the original residue construction. -/
theorem standardCechTensorGlobalAugmentation_tmul (q : Nat) (c : K)
    (w : Forms R (ComplementRing R (n + 1) f) q) :
    standardCechTensorGlobalAugmentation R K f hf q (c ⊗ₜ[R] w) =
      c • standardCechGlobalAugmentation R K (n + 1) f hf q w := by
  rw [standardCechTensorGlobalAugmentation, LinearMap.comp_apply, LinearMap.baseChange_tmul,
    LinearEquiv.coe_coe, integralStandardCechFormsBaseChangeEquiv_tmul_cochain]
  rfl

/-- Global differentiation commutes with the actual generic augmentation. -/
theorem standardCechTensorGlobalAugmentation_derivative (hd : 0 < d) (q : Nat)
    (w : K ⊗[R] Forms R (ComplementRing R (n + 1) f) q) :
    standardCechTensorGlobalAugmentation R K f hf (q + 1)
        ((complementGlobalDerivative R f hf hd q).baseChange K w) =
      standardCechExteriorDerivative R K (n + 1) f hf 0 q
        (standardCechTensorGlobalAugmentation R K f hf q w) := by
  induction w using TensorProduct.inductionOn with
  | tmul c w =>
      rw [LinearMap.baseChange_tmul, standardCechTensorGlobalAugmentation_tmul,
        standardCechTensorGlobalAugmentation_tmul, map_smul,
        standardCechGlobalAugmentation_derivative]
  | add x y hx hy => simp only [map_add, hx, hy]

variable [Module.Flat R K]

/-- The generic global augmentation detects equality of actual scalar-extended global forms. -/
theorem standardCechTensorGlobalAugmentation_injective (hd : 0 < d) (q : Nat) :
    Function.Injective (standardCechTensorGlobalAugmentation R K f hf q) := by
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := K)
    (integralStandardCechGlobalAugmentation R (n + 1) f hf q)
    (integralStandardCechGlobalAugmentation_injective R f hf hd q)
  exact (integralStandardCechFormsBaseChangeEquiv R K (n + 1) f hf 0 q).injective.comp hinj

/-- Every actual generic Cech zero-cocycle glues to one scalar-extended global form. -/
theorem standardCechZeroCocycle_glues_tensor (hd : 0 < d) (q : Nat)
    (x : StandardCechForms R K (n + 1) f hf 0 q)
    (hx : standardCechDelta R K (n + 1) f hf 0 q x = 0) :
    ∃ w : K ⊗[R] Forms R (ComplementRing R (n + 1) f) q,
      standardCechTensorGlobalAugmentation R K f hf q w = x := by
  let xa := (integralStandardCechFormsBaseChangeEquiv R K (n + 1) f hf 0 q).symm x
  have hxa : (integralStandardCechDelta R (n + 1) f hf 0 q).baseChange K xa = 0 := by
    apply (integralStandardCechFormsBaseChangeEquiv R K (n + 1) f hf 1 q).injective
    rw [integralStandardCechFormsBaseChangeEquiv_delta, map_zero]
    exact (congrArg (standardCechDelta R K (n + 1) f hf 0 q)
      ((integralStandardCechFormsBaseChangeEquiv R K (n + 1) f hf 0 q).apply_symm_apply x)).trans hx
  have hex := Module.Flat.lTensor_exact K
    (integralStandardCechGlobalAugmentation_exact R f hf hd q)
  change Function.Exact
    ((integralStandardCechGlobalAugmentation R (n + 1) f hf q).baseChange K)
    ((integralStandardCechDelta R (n + 1) f hf 0 q).baseChange K) at hex
  obtain ⟨w, hw⟩ := (hex xa).mp hxa
  refine ⟨w, ?_⟩
  change integralStandardCechFormsBaseChangeEquiv R K (n + 1) f hf 0 q
    (((integralStandardCechGlobalAugmentation R (n + 1) f hf q).baseChange K) w) = x
  rw [hw]
  exact (integralStandardCechFormsBaseChangeEquiv R K (n + 1) f hf 0 q).apply_symm_apply x

end Projective.Hypersurface
