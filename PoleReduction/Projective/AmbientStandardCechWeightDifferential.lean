import PoleReduction.Projective.AmbientStandardCechZeroCocycleWeights
import PoleReduction.Projective.StandardLaurentWeightDifferential

/-!
# Actual ambient weight projection commutes with the de Rham differential

Faithfulness of the actual Laurent pullback transports the checked
coefficient-differential identity to every original intersection form
module and then pointwise to the original ambient Cech diagram.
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
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

/-- The lifted original form has exactly its specified actual Laurent weight. -/
theorem standardIntersectionFormWeightProjection_mem
    (I : StandardIntersectionIndex (n + 1)) (q : Nat) (alpha : Fin (n + 2) → Int)
    (w : Forms R (StandardIntersectionRing R (n + 1) I.val) q) :
    standardIntersectionFormWeightProjection R n I q alpha w ∈
      standardIntersectionFormWeight R (n + 1) I q alpha := by
  exact ⟨standardIntersectionFormToLaurent R (n + 1) I q w,
    (standardIntersectionFormWeightProjection_toLaurent R n I q alpha w).symm⟩

/-- The actual integral intersection weight endomorphism is a projection. -/
theorem standardIntersectionFormWeightProjection_idempotent
    (I : StandardIntersectionIndex (n + 1)) (q : Nat) (alpha : Fin (n + 2) → Int)
    (w : Forms R (StandardIntersectionRing R (n + 1) I.val) q) :
    standardIntersectionFormWeightProjection R n I q alpha
      (standardIntersectionFormWeightProjection R n I q alpha w) =
        standardIntersectionFormWeightProjection R n I q alpha w := by
  apply standardIntersectionFormToLaurent_injective R n I q
  simp only [standardIntersectionFormWeightProjection_toLaurent]
  apply (standardLaurentExteriorBasis R (n + 1) q).repr.injective
  apply Finsupp.ext
  intro s
  simp only [standardLaurentFormWeightProjection_repr, standardLaurentWeightProjection_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

/-- The actual exterior differential commutes with every original intersection weight projection. -/
theorem standardIntersectionFormWeightProjection_derivative
    (I : StandardIntersectionIndex (n + 1)) (q : Nat) (alpha : Fin (n + 2) → Int)
    (w : Forms R (StandardIntersectionRing R (n + 1) I.val) q) :
    exteriorDerivative R (StandardIntersectionRing R (n + 1) I.val)
        (standardIntersectionPolynomial R (n + 1) I) q
        (standardIntersectionFormWeightProjection R n I q alpha w) =
      standardIntersectionFormWeightProjection R n I (q + 1) alpha
        (exteriorDerivative R (StandardIntersectionRing R (n + 1) I.val)
          (standardIntersectionPolynomial R (n + 1) I) q w) := by
  apply standardIntersectionFormToLaurent_injective R n I (q + 1)
  rw [standardIntersectionFormToLaurent_derivative,
    standardIntersectionFormWeightProjection_toLaurent,
    standardIntersectionFormWeightProjection_toLaurent,
    standardIntersectionFormToLaurent_derivative,
    standardLaurentFormWeightProjection_derivative]

/-- Pointwise actual Cech weight extraction is idempotent. -/
theorem ambientStandardCechFormWeightProjection_idempotent (a q : Nat)
    (alpha : Fin (n + 2) → Int) (x : AmbientStandardCechForms R (n + 1) a q) :
    ambientStandardCechFormWeightProjection R n a q alpha
      (ambientStandardCechFormWeightProjection R n a q alpha x) =
        ambientStandardCechFormWeightProjection R n a q alpha x := by
  funext I
  exact standardIntersectionFormWeightProjection_idempotent R n I.val q alpha (x I)

/-- Every actual ambient Cech component retains its weight under exterior differentiation. -/
theorem ambientStandardCechFormWeightProjection_derivative (a q : Nat)
    (alpha : Fin (n + 2) → Int) (x : AmbientStandardCechForms R (n + 1) a q) :
    ambientStandardCechExteriorDerivative R (n + 1) a q
        (ambientStandardCechFormWeightProjection R n a q alpha x) =
      ambientStandardCechFormWeightProjection R n a (q + 1) alpha
        (ambientStandardCechExteriorDerivative R (n + 1) a q x) := by
  funext I
  exact standardIntersectionFormWeightProjection_derivative R n I.val q alpha (x I)

/-- The original zero-weight projection has zero exterior derivative in every Cech degree. -/
theorem ambientStandardCechFormWeightProjection_zero_closed (a q : Nat)
    (x : AmbientStandardCechForms R (n + 1) a q) :
    ambientStandardCechExteriorDerivative R (n + 1) a q
        (ambientStandardCechFormWeightProjection R n a q 0 x) = 0 := by
  funext I
  exact standardIntersectionFormWeight_zero_closed R n I.val q
    (standardIntersectionFormWeightProjection_mem R n I.val q 0 (x I))

end Projective.Hypersurface
