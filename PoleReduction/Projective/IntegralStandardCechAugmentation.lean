import PoleReduction.Projective.IntegralStandardCechDescent

/-!
# Exact global augmentation of the actual integral complement Cech rows

The original global restriction is injective, its image is exactly the
degree-zero cocycles, and it commutes with the actual global de Rham
differential. These are statements about the existing global ring and
intersection modules.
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

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

/-- The actual global restriction as a map into the original integral Cech row. -/
def integralStandardCechGlobalAugmentation (q : Nat) :
    Forms R (ComplementRing R n f) q →ₗ[R] IntegralStandardCechForms R n f hf 0 q :=
  LinearMap.pi fun I => standardGlobalFormRestriction R n f hf I.val q

@[simp]
theorem integralStandardCechGlobalAugmentation_apply (q : Nat)
    (w : Forms R (ComplementRing R n f) q) (I : StandardCechIndex n 0) :
    integralStandardCechGlobalAugmentation R n f hf q w I =
      standardGlobalFormRestriction R n f hf I.val q w := rfl

/-- The original global restriction is an actual integral Cech zero-cocycle. -/
theorem integralStandardCechDelta_globalAugmentation (hd : 0 < d) (q : Nat)
    (w : Forms R (ComplementRing R n f) q) :
    integralStandardCechDelta R n f hf 0 q
      (integralStandardCechGlobalAugmentation R n f hf q w) = 0 := by
  have pair_zero (i j : Fin (n + 1)) (hij : i < j) :
      integralStandardCechDelta R n f hf 0 q
        (integralStandardCechGlobalAugmentation R n f hf q w)
          (StandardCechIndex.pair i j hij) = 0 := by
    rw [integralStandardCechDelta_zero_pair]
    exact sub_eq_zero.mpr
      ((standardGlobalFormRestriction_natural R n f hf hd
        (StandardCechIndex.singleton_subset_pair_right i j hij) q w).trans
        (standardGlobalFormRestriction_natural R n f hf hd
          (StandardCechIndex.singleton_subset_pair_left i j hij) q w).symm)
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

end Projective.Hypersurface

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R : Type u) [CommRing R] {n d : Nat}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul
variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)

/-- Existing global descent proves exactness of the actual augmentation pair. -/
theorem integralStandardCechGlobalAugmentation_exact (hd : 0 < d) (q : Nat) :
    Function.Exact (integralStandardCechGlobalAugmentation R (n + 1) f hf q)
      (integralStandardCechDelta R (n + 1) f hf 0 q) := by
  intro x
  constructor
  · intro hx
    obtain ⟨w, hw⟩ := integralStandardCechZeroCocycle_glues R f hf hd q x hx
    exact ⟨w, funext hw⟩
  · rintro ⟨w, rfl⟩
    exact integralStandardCechDelta_globalAugmentation R (n + 1) f hf hd q w

set_option maxHeartbeats 1000000 in
-- Compare the original chart restriction with its actual singleton isomorphism.
/-- The actual integral global augmentation is injective in every exterior degree. -/
theorem integralStandardCechGlobalAugmentation_injective (hd : 0 < d) (q : Nat) :
    Function.Injective (integralStandardCechGlobalAugmentation R (n + 1) f hf q) := by
  intro x y h
  apply complementGlobalToCompatible_injective R f hf hd q
  apply Subtype.ext
  funext i
  have hi := congrFun h (StandardCechIndex.singleton i)
  change standardGlobalFormRestriction R (n + 1) f hf
    (StandardCechIndex.singleton i).val q x =
      standardGlobalFormRestriction R (n + 1) f hf
        (StandardCechIndex.singleton i).val q y at hi
  rw [standardGlobalFormRestriction_eq_chart R (n + 1) f hf hd _ i
      (by simp [StandardCechIndex.singleton, FiniteOrderedCech.Index.singleton]),
    standardGlobalFormRestriction_eq_chart R (n + 1) f hf hd _ i
      (by simp [StandardCechIndex.singleton, FiniteOrderedCech.Index.singleton])] at hi
  exact (formsEquivOfAlgEquiv R _ _
    (standardSingletonComplementEquiv R (n + 1) f hf i) q).injective hi

/-- The actual integral augmentation commutes with the original global derivative. -/
theorem integralStandardCechGlobalAugmentation_derivative (hd : 0 < d) (q : Nat)
    (w : Forms R (ComplementRing R (n + 1) f) q) :
    integralStandardCechGlobalAugmentation R (n + 1) f hf (q + 1)
        (complementGlobalDerivative R f hf hd q w) =
      integralStandardCechExteriorDerivative R (n + 1) f hf 0 q
        (integralStandardCechGlobalAugmentation R (n + 1) f hf q w) := by
  exact funext fun I => standardGlobalFormRestriction_derivative R f hf hd I.val q w

end Projective.Hypersurface
