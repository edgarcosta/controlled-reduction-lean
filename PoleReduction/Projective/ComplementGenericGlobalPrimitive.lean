import PoleReduction.Projective.StandardComplementGenericCechExactness
import PoleReduction.Projective.ComplementGenericCechGlobalDescent
import PoleReduction.Projective.StandardCechElimination

/-!
# An actual generic Cech boundary has one global primitive

Positive Cech degrees are eliminated using the proved affine row
exactness. The resulting compatible degree-zero primitive glues by
actual global descent. Faithfulness of the generic augmentation proves
the resulting equation in scalar-extended global forms.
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
  [Module.Flat R K] {n d : Nat}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)

/-- An actual generic total boundary of a global form has one global
scalar-extended primitive, with no row-exactness or descent hypothesis. -/
theorem standardCechGlobalBoundary_has_tensorPrimitive (hd : 0 < d) (q : Nat)
    (x : K ⊗[R] Forms R (ComplementRing R (n + 1) f) (q + 1))
    (tau : StandardCechTotalForms R K (n + 1) f hf 0 q)
    (htau : standardCechTotalDifferential R K (n + 1) f hf 0 q tau =
      standardCechTotalHead R K (n + 1) f hf 0 (q + 1)
        (standardCechTensorGlobalAugmentation R K f hf (q + 1) x)) :
    ∃ xi : K ⊗[R] Forms R (ComplementRing R (n + 1) f) q,
      (complementGlobalDerivative R f hf hd q).baseChange K xi = x := by
  obtain ⟨eta, hdelta, hderivative⟩ :=
    standardCechHeadBoundary_compatiblePrimitive_of_row_exact R K (n + 1) f hf
      (standardCechRow_exact R K (n + 1) f hf hd) q
      (standardCechTensorGlobalAugmentation R K f hf (q + 1) x) tau htau
  obtain ⟨xi, hxi⟩ := standardCechZeroCocycle_glues_tensor R K f hf hd q eta hdelta
  refine ⟨xi, ?_⟩
  apply standardCechTensorGlobalAugmentation_injective R K f hf hd (q + 1)
  rw [standardCechTensorGlobalAugmentation_derivative, hxi, hderivative]

end Projective.Hypersurface
