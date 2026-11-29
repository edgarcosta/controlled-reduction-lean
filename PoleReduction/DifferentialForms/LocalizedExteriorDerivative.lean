import PoleReduction.DifferentialForms.ExteriorCoefficientDerivative
import PoleReduction.DifferentialForms.ExteriorWedge

/-! # The exterior derivative on localized polynomial differential forms

The construction differentiates coefficients in the actual exterior basis and
wedges with the coordinate differentials. It works over a commutative base ring.
-/

noncomputable section
set_option maxSynthPendingDepth 8
open scoped BigOperators
open KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  {σ : Type*} [Fintype σ] [LinearOrder σ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]

omit [LinearOrder σ] in
/-- Coordinate expansion of the universal derivation on the localization. -/
theorem D_eq_sum_localizedPartial (a : A) :
    D R A a = ∑ i, localizedPartial R A f i a • localizedCoordinateBasis R A f i := by
  exact ((localizedCoordinateBasis R A f).sum_repr (D R A a)).symm

/-- Exterior differentiation of actual Kaehler exterior powers. -/
def exteriorDerivative (q : ℕ) : Forms R A q →ₗ[R] Forms R A (q + 1) :=
  ∑ i : σ, (wedgeLeftBase R A q (localizedCoordinateBasis R A f i)).comp
    (exteriorCoefficientDerivative R A (localizedCoordinateBasis R A f)
      (localizedPartial R A f i) q)

theorem exteriorDerivative_apply (q : ℕ) (w : Forms R A q) :
    exteriorDerivative R A f q w =
      ∑ i, wedgeLeft R A q (localizedCoordinateBasis R A f i)
        (exteriorCoefficientDerivative R A (localizedCoordinateBasis R A f)
          (localizedPartial R A f i) q w) := by
  simp only [exteriorDerivative, LinearMap.sum_apply, LinearMap.comp_apply,
    wedgeLeftBase_apply]

/-- A constant coordinate wedge has only its scalar coefficient differentiated. -/
theorem exteriorDerivative_smul_coordinateWedge (q : ℕ) (a : A) (v : Fin q → σ) :
    exteriorDerivative R A f q
        (a • exteriorPower.ιMulti A q (localizedCoordinateBasis R A f ∘ v)) =
      wedgeLeft R A q (D R A a)
        (exteriorPower.ιMulti A q (localizedCoordinateBasis R A f ∘ v)) := by
  rw [exteriorDerivative_apply, D_eq_sum_localizedPartial R A f a, map_sum]
  simp only [exteriorCoefficientDerivative_smul_coordinateWedge, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply]

/-- The coefficient Leibniz rule for every exterior degree. -/
theorem exteriorDerivative_smul (q : ℕ) (a : A) (w : Forms R A q) :
    exteriorDerivative R A f q (a • w) =
      wedgeLeft R A q (D R A a) w + a • exteriorDerivative R A f q w := by
  rw [exteriorDerivative_apply, exteriorDerivative_apply,
    D_eq_sum_localizedPartial R A f a, map_sum]
  simp only [exteriorCoefficientDerivative_smul, map_add, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_add_distrib, Finset.smul_sum]

omit [Fintype σ] [LinearOrder σ] in
theorem wedgeLeft_coordinateWedge (q : ℕ) (i : σ) (v : Fin q → σ) :
    wedgeLeft R A q (localizedCoordinateBasis R A f i)
        (exteriorPower.ιMulti A q (localizedCoordinateBasis R A f ∘ v)) =
      exteriorPower.ιMulti A (q + 1)
        (localizedCoordinateBasis R A f ∘ Fin.cons i v) := by
  rw [wedgeLeft_ιMulti]
  congr 1
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> rfl

/-- Exterior differentiation anticommutes with wedging a coordinate differential. -/
theorem exteriorDerivative_wedge_coordinate (q : ℕ) (i : σ) (w : Forms R A q) :
    exteriorDerivative R A f (q + 1)
        (wedgeLeft R A q (localizedCoordinateBasis R A f i) w) =
      -(wedgeLeft R A (q + 1) (localizedCoordinateBasis R A f i)
        (exteriorDerivative R A f q w)) := by
  classical
  let b := (localizedCoordinateBasis R A f).exteriorPower q
  conv_lhs => rw [← b.sum_repr w]
  conv_rhs => rw [← b.sum_repr w]
  simp only [map_sum, map_smul]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro s _
  dsimp only [b]
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    wedgeLeft_coordinateWedge, exteriorDerivative_smul_coordinateWedge,
    exteriorDerivative_smul_coordinateWedge, ← wedgeLeft_coordinateWedge,
    wedgeLeft_swap]

end Projective.DifferentialForms

namespace Projective.DifferentialForms

/-- Pairwise antisymmetric off-diagonal terms cancel over any additive group.
The separate diagonal hypothesis avoids any assumption that 2 is invertible. -/
theorem sum_sum_eq_zero_of_skew {ι M : Type*} [Fintype ι] [AddCommGroup M]
    (F : ι → ι → M) (hdiag : ∀ i, F i i = 0)
    (hskew : ∀ i j, F i j = -F j i) : ∑ i, ∑ j, F i j = 0 := by
  classical
  rw [← Fintype.sum_prod_type (fun x : ι × ι => F x.1 x.2)]
  apply Finset.sum_ninvolution Prod.swap
  · intro x
    exact add_eq_zero_iff_eq_neg.mpr (hskew x.1 x.2)
  · rintro ⟨i, j⟩ hne he
    have hij : j = i := congrArg Prod.fst he
    subst j
    exact hne (hdiag i)
  · intro x
    exact Finset.mem_univ _
  · exact Prod.swap_swap

end Projective.DifferentialForms
