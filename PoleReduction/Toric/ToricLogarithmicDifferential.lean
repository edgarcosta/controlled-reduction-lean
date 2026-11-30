import PoleReduction.Toric.ToricFixedPointEvaluation
import PoleReduction.Toric.LogarithmicPoleReduction
import PoleReduction.DifferentialForms.TopVolumeCoefficient

/-!
# The logarithmic differential at a toric fixed section

The coefficient of the actual exterior differential of a sum of signed
logarithmic coordinate slots is the sum of the logarithmic partial derivatives.
For coefficients regular on a principal chart containing the origin, that sum
can be evaluated on the principal chart and evaluates to zero. The torus
localization itself has no evaluation at the fixed section.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open scoped BigOperators
open KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

attribute [local instance 2000] Submodule.module

section Naturality

variable (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  {sigma : Type*} [Finite sigma] [LinearOrder sigma]
  [Algebra (MvPolynomial sigma R) A] [Algebra (MvPolynomial sigma R) B]
  [IsScalarTower R (MvPolynomial sigma R) A]
  [IsScalarTower R (MvPolynomial sigma R) B]
  [IsScalarTower (MvPolynomial sigma R) A B]
  (f g : MvPolynomial sigma R)
  [IsLocalization.Away f A] [IsLocalization.Away g B]

/-- Coordinate partial derivatives commute with restriction of localizations. -/
theorem localizedPartial_algebraMap (i : sigma) (a : A) :
    localizedPartial R B g i (algebraMap A B a) =
      algebraMap A B (localizedPartial R A f i a) := by
  let : Fintype sigma := Fintype.ofFinite sigma
  have hD : D R B (algebraMap A B a) =
      Finset.univ.sum (fun j => HSMul.hSMul
        (algebraMap A B (localizedPartial R A f j a)) (localizedCoordinateBasis R B g j)) := by
    rw [<- KaehlerDifferential.map_D R R A B,
      D_eq_sum_localizedPartial R A f a, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, localizedCoordinateBasis_apply R A f,
      KaehlerDifferential.map_D, <- IsScalarTower.algebraMap_apply]
    rw [<- localizedCoordinateBasis_apply R B g]
    simp only [IsScalarTower.algebraMap_smul]
  change (localizedCoordinateBasis R B g).coord i
    (D R B (algebraMap A B a)) = _
  rw [hD]
  simp only [map_sum, map_smul]
  simp [Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]

end Naturality

section LogarithmicNaturality

variable (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  {n : Nat}
  [Algebra (MvPolynomial (Fin (n + 1)) R) A]
  [Algebra (MvPolynomial (Fin (n + 1)) R) B]
  [IsScalarTower R (MvPolynomial (Fin (n + 1)) R) A]
  [IsScalarTower R (MvPolynomial (Fin (n + 1)) R) B]
  [IsScalarTower (MvPolynomial (Fin (n + 1)) R) A B]
  (f g : MvPolynomial (Fin (n + 1)) R)
  [IsLocalization.Away f A] [IsLocalization.Away g B]

/-- Logarithmic coordinate derivatives commute with restriction. -/
theorem logarithmicPartial_algebraMap (i : Fin (n + 1)) (a : A) :
    logarithmicPartial R B g i (algebraMap A B a) =
      algebraMap A B (logarithmicPartial R A f i a) := by
  simp only [logarithmicPartial_apply, localizedPartial_algebraMap R A B f g,
    map_mul, polynomialCoordinates, <- IsScalarTower.algebraMap_apply]

end LogarithmicNaturality

section Top

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] {n : Nat}
  [Algebra (MvPolynomial (Fin (n + 1)) R) A]
  [IsScalarTower R (MvPolynomial (Fin (n + 1)) R) A]
  (f : MvPolynomial (Fin (n + 1)) R) [IsLocalization.Away f A]
  (x : Fin (n + 1) -> Units A)
  (hx : forall i, (x i : A) = polynomialCoordinates R A i)

include hx in
/-- The derivative of the actual signed logarithmic slots has the expected coefficient. -/
theorem exteriorDerivative_sum_logarithmicSlotPrimitive (a : Fin (n + 1) -> A) :
    exteriorDerivative R A f n
        (Finset.univ.sum (fun i => logarithmicSlotPrimitive R A x i (a i))) =
      HSMul.hSMul (Finset.univ.sum (fun i => logarithmicPartial R A f i (a i)))
        (logarithmicVolumeForm R A x) := by
  rw [map_sum]
  simp_rw [exteriorDerivative_logarithmicSlotPrimitive R A f x hx]
  exact (Finset.sum_smul (s := Finset.univ)
    (f := fun i => logarithmicPartial R A f i (a i))
    (x := logarithmicVolumeForm R A x)).symm

include f in
/-- The actual logarithmic volume has unique scalar coefficients. -/
theorem logarithmicVolumeForm_smul_injective :
    Function.Injective (fun a : A => HSMul.hSMul a (logarithmicVolumeForm R A x)) := by
  intro a b h
  have hc : a * logarithmicVolumeCoefficient A x =
      b * logarithmicVolumeCoefficient A x :=
    volumeForm_smul_injective R A f (by
      simpa only [logarithmicVolumeForm, smul_smul] using h)
  have hu : IsUnit (logarithmicVolumeCoefficient A x) := by
    refine Exists.intro (Finset.univ.prod (fun i => Inv.inv (x i))) ?_
    change (Units.coeHom A) (Finset.univ.prod (fun i => Inv.inv (x i))) = _
    rw [map_prod]
    rfl
  exact hu.mul_right_cancel hc

end Top

end Projective.DifferentialForms

namespace Projective.ToricFixedPoint

open DifferentialForms

variable (R : Type*) [CommRing R] {n : Nat}
  (s : MvPolynomial (Fin (n + 1)) R)

/-- A logarithmic partial of a function regular at the origin evaluates to zero. -/
theorem atOrigin_logarithmicPartial (hs : IsUnit (constantCoeff s))
    (i : Fin (n + 1)) (a : Localization.Away s) :
    atOrigin s hs (logarithmicPartial R (Localization.Away s) s i a) = 0 := by
  simp [logarithmicPartial_apply, polynomialCoordinates, atOrigin,
    IsLocalization.Away.lift_eq]

/-- The actual logarithmic divergence on the principal chart vanishes at its fixed section. -/
theorem atOrigin_sum_logarithmicPartial (hs : IsUnit (constantCoeff s))
    (a : Fin (n + 1) -> Localization.Away s) :
    atOrigin s hs (Finset.univ.sum
      (fun i => logarithmicPartial R (Localization.Away s) s i (a i))) = 0 := by
  simp only [map_sum, atOrigin_logarithmicPartial R s hs, Finset.sum_const_zero]

section ExactBoundary

variable (B : Type*) [CommRing B] [Algebra R B]
  [Algebra (Localization.Away s) B] [IsScalarTower R (Localization.Away s) B]
  [Algebra (MvPolynomial (Fin (n + 1)) R) B]
  [IsScalarTower R (MvPolynomial (Fin (n + 1)) R) B]
  [IsScalarTower (MvPolynomial (Fin (n + 1)) R) (Localization.Away s) B]
  (g : MvPolynomial (Fin (n + 1)) R) [IsLocalization.Away g B]
  (x : Fin (n + 1) -> Units B)
  (hx : forall i, (x i : B) = polynomialCoordinates R B i)
  (hinj : Function.Injective (algebraMap (Localization.Away s) B))

include hx hinj in
/-- Equal logarithmic top classes have equal fixed-section coefficients when
an explicit regular logarithmic primitive witnesses their difference.
Evaluation takes place before the coordinates are inverted. -/
theorem atOrigin_eq_of_logarithmic_boundary
    (hs : IsUnit (constantCoeff s)) (a b : Localization.Away s)
    (h : Fin (n + 1) -> Localization.Away s)
    (he : exteriorDerivative R B g n
      (Finset.univ.sum (fun i => logarithmicSlotPrimitive R B x i
        (algebraMap (Localization.Away s) B (h i)))) =
      HSMul.hSMul (algebraMap (Localization.Away s) B (a - b))
        (logarithmicVolumeForm R B x)) :
    atOrigin s hs a = atOrigin s hs b := by
  rw [exteriorDerivative_sum_logarithmicSlotPrimitive R B g x hx] at he
  have hc := logarithmicVolumeForm_smul_injective R B g x he
  simp only [logarithmicPartial_algebraMap R (Localization.Away s) B s g,
    <- map_sum] at hc
  have hd := hinj hc
  have hv := congrArg (atOrigin s hs) hd
  rw [atOrigin_sum_logarithmicPartial R s hs, map_sub] at hv
  exact sub_eq_zero.mp hv.symm

end ExactBoundary

end Projective.ToricFixedPoint
