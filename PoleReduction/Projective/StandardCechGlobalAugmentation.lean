import PoleReduction.Projective.TensorStandardGlobalRestriction
import PoleReduction.Projective.StandardCechComplex
import PoleReduction.Projective.StandardCechPairSigns

/-!
# The initial Cech cocycle comes from an actual global bounded form

The cochain consists of actual integral global restrictions extended to the
coefficient field. Compatibility follows from the proved original global
restriction maps; closedness follows from the actual chart dimension.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048

open scoped TensorProduct

namespace Projective.Hypersurface

open DifferentialForms LogarithmicLocalizedForms LogarithmicPrincipalParts

universe u
variable (R K : Type u) [CommRing R] [Field K] [Algebra R K] (n : Nat)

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
  principalPartBaseChangeRelativeTower deRhamStandardIntersectionCoefficientSMul

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

/-- The actual global form placed in Cech degree zero over the coefficient field. -/
def standardCechGlobalAugmentation (q : Nat) (w : Forms R (ComplementRing R n f) q) :
    StandardCechForms R K n f hf 0 q :=
  fun I => standardGlobalFormRestrictionTensor R K n f hf I.val q w

/-- Global origin proves the initial Cech cocycle equation. -/
theorem standardCechDelta_globalAugmentation (hd : 0 < d) (q : Nat)
    (w : Forms R (ComplementRing R n f) q) :
    standardCechDelta R K n f hf 0 q (standardCechGlobalAugmentation R K n f hf q w) = 0 := by
  have pair_zero (i j : Fin (n + 1)) (hij : i < j) :
      standardCechDelta R K n f hf 0 q (standardCechGlobalAugmentation R K n f hf q w)
        (StandardCechIndex.pair i j hij) = 0 := by
    exact (standardCechDelta_zero_pair R K n f hf q
      (standardCechGlobalAugmentation R K n f hf q w) i j hij).trans
      (sub_eq_zero.mpr
        ((standardGlobalFormRestrictionTensor_natural R K n f hf hd
          (StandardCechIndex.singleton_subset_pair_right i j hij) q w).trans
          (standardGlobalFormRestrictionTensor_natural R K n f hf hd
            (StandardCechIndex.singleton_subset_pair_left i j hij) q w).symm))
  funext I
  obtain ⟨i, j, hne, hI⟩ := Finset.card_eq_two.mp I.property
  rcases lt_or_gt_of_ne hne with hij | hji
  · have h : I = StandardCechIndex.pair i j hij := by
      apply Subtype.ext
      apply Subtype.ext
      exact hI
    subst I
    exact pair_zero i j hij
  · have h : I = StandardCechIndex.pair j i hji := by
      apply Subtype.ext
      apply Subtype.ext
      change I.val.val = {j, i}
      exact hI.trans (Finset.pair_comm i j)
    subst I
    exact pair_zero j i hji

/-- Closedness of the initial top cochain is proved from its actual exterior degree. -/
theorem standardCechExteriorDerivative_globalAugmentation_top
    (w : Forms R (ComplementRing R n f) n) :
    standardCechExteriorDerivative R K n f hf 0 n
      (standardCechGlobalAugmentation R K n f hf n w) = 0 := by
  funext I
  exact standardGlobalFormRestrictionTensor_top_closed R K n f hf I.val w

end Projective.Hypersurface

namespace Projective.Hypersurface

open DifferentialForms LogarithmicLocalizedForms LogarithmicPrincipalParts

universe u
variable (R K : Type u) [CommRing R] [Field K] [Algebra R K] {n d : Nat}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] LocalParameterBaseChange.complementAlgebra
  LocalParameterBaseChange.complementScalarTower
  TensorPrincipalPartBaseChange.complementBaseScalarTower
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] principalPartBaseChangeFormTower
  principalPartBaseChangeCoefficientTower principalPartBaseChangeIntermediateTower
  principalPartBaseChangeRelativeTower deRhamStandardIntersectionCoefficientSMul

variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d) (hd : 0 < d)

/-- Global augmentation commutes with the original global de Rham differential. -/
theorem standardCechGlobalAugmentation_derivative (q : Nat)
    (w : Forms R (ComplementRing R (n + 1) f) q) :
    standardCechGlobalAugmentation R K (n + 1) f hf (q + 1)
        (complementGlobalDerivative R f hf hd q w) =
      standardCechExteriorDerivative R K (n + 1) f hf 0 q
        (standardCechGlobalAugmentation R K (n + 1) f hf q w) := by
  funext I
  exact standardGlobalFormRestrictionTensor_derivative R K f hf hd I.val q w

end Projective.Hypersurface
