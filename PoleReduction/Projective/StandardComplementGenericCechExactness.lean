import PoleReduction.Projective.StandardComplementCechExactness
import PoleReduction.Projective.ComplementCechScalarEquivalence
import Mathlib.RingTheory.Flat.Basic

/-!
# Positive Cech exactness on the actual generic affine complement

The proved integral row exactness passes through flat coefficient
extension and the actual finite-product form equivalence. No condition
on local choices or compatibility of primitives is imposed.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R K : Type u) [CommRing R] [Field K] [Algebra R K]
  [Module.Flat R K] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

/-- Every positive Cech cocycle on the actual generic complement has a
primitive for the original alternating restriction differential. -/
theorem standardCechRow_exact (hd : 0 < d) (a q : Nat)
    (x : StandardCechForms R K n f hf (a + 1) q)
    (hx : standardCechDelta R K n f hf (a + 1) q x = 0) :
    ∃ y : StandardCechForms R K n f hf a q,
      standardCechDelta R K n f hf a q y = x := by
  let xa := (integralStandardCechFormsBaseChangeEquiv R K n f hf (a + 1) q).symm x
  have hxa : (integralStandardCechDelta R n f hf (a + 1) q).baseChange K xa = 0 := by
    apply (integralStandardCechFormsBaseChangeEquiv R K n f hf (a + 2) q).injective
    rw [integralStandardCechFormsBaseChangeEquiv_delta, map_zero]
    exact (congrArg (standardCechDelta R K n f hf (a + 1) q)
      ((integralStandardCechFormsBaseChangeEquiv R K n f hf (a + 1) q).apply_symm_apply x)).trans hx
  have hex := Module.Flat.lTensor_exact K
    (integralStandardCechRow_function_exact R n f hf hd a q)
  change Function.Exact ((integralStandardCechDelta R n f hf a q).baseChange K)
    ((integralStandardCechDelta R n f hf (a + 1) q).baseChange K) at hex
  obtain ⟨y, hy⟩ := (hex xa).mp hxa
  refine ⟨integralStandardCechFormsBaseChangeEquiv R K n f hf a q y, ?_⟩
  rw [← integralStandardCechFormsBaseChangeEquiv_delta, hy]
  exact (integralStandardCechFormsBaseChangeEquiv R K n f hf (a + 1) q).apply_symm_apply x

end Projective.Hypersurface
